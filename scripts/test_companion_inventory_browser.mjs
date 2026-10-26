import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { copyFile, mkdir, mkdtemp, readdir, rm, writeFile } from "node:fs/promises";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { dirname, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { gunzipSync } from "node:zlib";

const root = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const require = createRequire(import.meta.url);
const { chromium } = require(process.env.PHYSICSLOGIC_PLAYWRIGHT_MODULE || "playwright");
let all = false, fixtureOnly = false, screenshots;
const supplied = [];
for (let i = 2; i < process.argv.length; i++) {
  const argument = process.argv[i];
  if (argument === "--all") all = true;
  else if (argument === "--fixture-only") fixtureOnly = true;
  else if (argument === "--screenshots") screenshots = process.argv[++i];
  else if (argument.startsWith("--")) throw new Error("Unknown option: " + argument);
  else supplied.push(resolve(argument));
}
if (screenshots) await mkdir(screenshots, { recursive: true });
const temporary = await mkdtemp(resolve(tmpdir(), "physicslogic-inventory-browser-"));
const fixture = resolve(temporary, "InventoryDiagnostic.html");
const plainFixture = resolve(temporary, "InventoryPlainDiagnostic.html");
const fixtureHTML = execFileSync(process.env.PHYSICSLOGIC_PYTHON || "python3", [
  "-B", resolve(root, "scripts/test_companion_inventory.py"), "--browser-fixture",
  "./",
], { cwd: root, encoding: "utf8", maxBuffer: 4 * 1024 * 1024 });
await writeFile(fixture, fixtureHTML);
await writeFile(plainFixture, execFileSync(process.env.PHYSICSLOGIC_PYTHON || "python3", [
  "-B", resolve(root, "scripts/test_companion_inventory.py"), "--browser-fixture-json", "./",
], { cwd: root, encoding: "utf8", maxBuffer: 4 * 1024 * 1024 }));
await Promise.all(["companion-inventory.js", "companion-inventory.css"].map(name =>
  copyFile(resolve(root, "docs", name), resolve(temporary, name))));
let paths = supplied;
if (!paths.length && !fixtureOnly) {
  paths = all ? (await Promise.all(["docs/papers", "docs/review"].map(async folder =>
    (await readdir(resolve(root, folder))).filter(name => name.endsWith(".html"))
      .sort().map(name => resolve(root, folder, name))))).flat() : [
    "docs/papers/Guth1981.html", "docs/papers/Bell1964.html",
    "docs/papers/HohenbergKohn1964.html", "docs/review/GuthRadiationHorizon.html",
    "docs/review/DensityVariational.html",
  ].map(path => resolve(root, path));
}
paths.unshift(fixture, plainFixture);
const browser = await chromium.launch({ headless: true });
const selector = name => `#human-review-inventory button[data-companion-declaration=${JSON.stringify(name)}]`;

function decodeDetails(contents, encoding) {
  if (encoding === "gzip-base64") {
    assert.equal(contents.length % 4, 0);
    assert.match(contents, /^[A-Za-z0-9+/]*={0,2}$/);
    return JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(gunzipSync(Buffer.from(contents, "base64"))));
  }
  assert.equal(encoding, "json");
  return JSON.parse(contents);
}

async function visibleInventory(page, path, interactive = false) {
  await page.goto(pathToFileURL(path).href);
  const section = page.locator("#human-review-inventory");
  assert.equal(await section.count(), 1);
  assert.equal(await section.isVisible(), true);
  assert.equal(await section.evaluate(node => !!node.closest("main") && !node.closest("details")), true);
  const review = path.startsWith(resolve(root, "docs/review") + "/");
  assert.equal(await section.evaluate((node, end) => {
    const main = node.parentElement;
    return main?.tagName === "MAIN" && (end ? main.lastElementChild : main.firstElementChild) === node;
  }, review), true, "Inventory must retain the expected article position: " + path);
  if (review) {
    assert.equal(await section.evaluate(node => [document.querySelector(".controls"), document.getElementById("detail")]
      .every(existing => existing && !!(existing.compareDocumentPosition(node) & Node.DOCUMENT_POSITION_FOLLOWING))),
    true, "Existing graph controls and inspector must precede the review inventory");
  }
  const transport = await page.locator("#companion-inventory-data").evaluate(node =>
    ({ contents: node.textContent, encoding: node.dataset.encoding || "json" }));
  // This independent Node decoder still runs when page JavaScript is disabled.
  const report = decodeDetails(transport.contents, transport.encoding);
  if (path === fixture) assert.equal(transport.encoding, "gzip-base64");
  if (path === plainFixture) assert.equal(transport.encoding, "json");
  if (interactive) {
    await page.waitForSelector('html[data-companion-inventory-ready="true"]', { timeout: 120000 });
    if (path === fixture || path === plainFixture) {
      assert.deepEqual(await page.evaluate(() => globalThis.PhysicsLogicCompanionInventory.data), report);
    }
    assert.notEqual(await section.getAttribute("aria-busy"), "true");
  }
  const names = await section.locator("button[data-companion-declaration]")
    .evaluateAll(nodes => nodes.map(node => node.dataset.companionDeclaration));
  const expected = [...report.nodes, ...report.externalNodes].map(node => node.name);
  assert.equal(new Set(names).size, names.length, "Duplicate visible inventory entry: " + path);
  assert.deepEqual([...names].sort(), [...expected].sort(), "Static inventory differs from complete payload: " + path);
  assert.equal(await section.locator("[hidden], details:not([open])").count(), 0,
    "The default main-text inventory must not hide declarations: " + path);
  const labels = await section.locator(".companion-inventory-entry").evaluateAll(entries =>
    Object.fromEntries(entries.map(entry => [entry.querySelector("[data-companion-declaration]").dataset.companionDeclaration,
      entry.querySelector(".companion-inventory-kind").textContent])));
  for (const node of report.nodes.filter(node => node.kind === "axiom"))
    assert.equal(labels[node.name], "axiom / trust boundary", "Axiom mislabeled as checked: " + node.name);
  for (const node of report.externalNodes.filter(node => node.kind === "axiom"))
    assert.equal(labels[node.name], "external axiom / trust boundary", "External axiom trust boundary hidden: " + node.name);
  const visibleText = await section.textContent();
  for (const phrase of ["Human semantic review is pending", "The complete inventory contains",
    "Choose any entry to open", "The inventory and its synchronization checks do not grant approval"])
    assert.ok(!visibleText.includes(phrase), "Generic process scaffolding must not displace the substance: " + phrase);
  assert.equal(report.humanSemanticApproval, false, "Display simplification must not fabricate machine review approval");
  assert.equal(await section.locator(".companion-inventory-count, .companion-inventory-status, .companion-inventory-scope, .companion-inventory-group h3 > span").count(), 0,
    "Inventory counts and process scaffolding must not surround the declarations");
  return report;
}

async function assertCodeFirst(page, node, explicit = false) {
  const details = page.locator("#companion-details-content");
  const firstCode = details.locator("pre").first();
  assert.equal(await details.evaluate(element => element.scrollTop), 0,
    "New declaration selections must start at the code, without retained panel scrolling");
  assert.equal(await firstCode.textContent(), node.sourceSnippet?.code ||
    (explicit ? node.explicitType || node.type : node.type), "Relevant Lean code must be first: " + node.name);
  assert.ok(await firstCode.evaluate(element => {
    const code = element.getBoundingClientRect();
    const content = element.closest("#companion-details-content").getBoundingClientRect();
    return Math.min(code.bottom, content.bottom, innerHeight) - Math.max(code.top, content.top, 0) >= 16;
  }), "The beginning of the code must be visible immediately without panel scrolling: " + node.name);
  assert.equal(await details.locator('a[href*=".lean"]').count(), 0,
    "The panel must display the relevant code instead of linking to a whole source file");
  if (node.sourceSnippet) {
    assert.equal(await details.locator("pre.companion-source-snippet").textContent(), node.sourceSnippet.code);
    assert.ok((await details.locator(".companion-source-location").textContent()).includes(node.sourceSnippet.path));
    assert.equal(await details.locator(".companion-source-context").count(), 0,
      "Long source-process explanation belongs in metadata, not ahead of substantive Lean details");
  } else {
    assert.equal(await details.locator("pre.companion-source-snippet").count(), 0,
      "Unavailable or generated sources must use an honest elaborated-code fallback");
  }
}

async function panelInteractions(page, report, path, index) {
  const panel = page.locator("#companion-details-panel");
  assert.equal(await panel.isVisible(), false, "Bottom panel starts closed");
  const errors = [];
  const onPageError = error => errors.push(error.message);
  page.on("pageerror", onPageError);
  try {
    const selected = [...new Map([report.nodes.find(node => node.body), report.nodes.find(node => node.isStructure),
      report.nodes.find(node => node.kind === "theorem"), report.nodes.find(node => node.kind === "axiom"),
      report.nodes.find(node => node.kind === "axiom" && node.name.includes("._native.native_decide.ax_")),
      report.externalNodes.find(node => node.kind === "axiom"), report.nodes.at(-1)]
      .filter(Boolean).map(node => [node.name, node])).values()];
    for (const [position, node] of selected.entries()) {
      const trigger = page.locator(selector(node.name));
      await trigger.focus();
      await page.keyboard.press(position % 2 ? "Space" : "Enter");
      await panel.waitFor({ state: "visible" });
      assert.equal(await trigger.getAttribute("aria-expanded"), "true");
      assert.ok((await page.locator("#companion-details-title").textContent()).includes(node.name));
      await assertCodeFirst(page, node);
      const details = page.locator("#companion-details-content");
      const text = await details.textContent();
      assert.ok(text.includes(node.type), "Exact declaration type missing: " + node.name);
      if (node.body) assert.ok(text.includes(node.body), "Exact definition body missing: " + node.name);
      if (node.body && report.definitionProofTermsElided) assert.ok(
        /proof terms omitted/i.test(await details.locator("h3").allTextContents().then(items => items.join(" "))),
        "A concise code heading must identify elided proof terms");
      if (node.kind === "axiom") {
        assert.ok(text.includes("no Lean proof body"), "Axiom must disclose the absent proof: " + node.name);
        assert.ok(!text.includes("proof implementation is Lean-checked"), "An axiom is not a checked proof: " + node.name);
        if (path === fixture) {
          const knownNative = node.name === "PhysicsLogic.InventoryDiagnostic.audit._native.native_decide.ax_1_1";
          assert.equal(text.includes("native_decide compiler trust"), knownNative,
            "Only the known generated native axiom receives a compiler-specific claim");
          if (!knownNative) assert.ok(!/compiler[- ](?:evaluated|generated)/i.test(text));
        }
      } else if (node.kind === "theorem") {
        assert.ok((await details.locator(".companion-primary-meta").textContent()).includes("checked statement"),
          "Ordinary checked theorems must retain their distinct proof status: " + node.name);
      }
      for (const phrase of ["Human review concerns the physical interpretation", "this panel does not record approval",
        "The proof implementation is Lean-checked", "This excerpt is copied from the pinned source declaration"])
        assert.ok(!text.includes(phrase), "Panel must lead with substance rather than generic process prose: " + phrase);
      const explicit = page.locator("#companion-details-explicit");
      await explicit.check();
      const expanded = await details.textContent();
      assert.ok(expanded.includes(node.explicitType || node.type), "Explicit type missing: " + node.name);
      if (node.explicitBody) assert.ok(expanded.includes(node.explicitBody), "Explicit definition missing: " + node.name);
      if (node.sourceSnippet) assert.equal(await details.locator("pre.companion-source-snippet").textContent(), node.sourceSnippet.code,
        "Explicit rendering must not modify the authored source excerpt");
      await explicit.uncheck();
      const dependency = details.locator("button[data-companion-target]:not([disabled])").first();
      if (await dependency.count()) {
        const target = await dependency.getAttribute("data-companion-target");
        await dependency.click();
        assert.equal(await page.locator("#companion-details-title").textContent(), target);
        const dependencyNode = [...report.nodes, ...report.externalNodes].find(candidate => candidate.name === target);
        await assertCodeFirst(page, dependencyNode);
      }
      if (position % 2) await page.locator("#companion-details-close").click();
      else await page.keyboard.press("Escape");
      assert.equal(await panel.isVisible(), false);
      assert.equal(await trigger.evaluate(node => document.activeElement === node), true, "Closing must restore inventory focus");
      assert.equal(await trigger.getAttribute("aria-expanded"), "false");
    }
    const longNode = report.nodes.reduce((chosen, candidate) =>
      (candidate.explicitBody || candidate.explicitType || "").length >
      (chosen.explicitBody || chosen.explicitType || "").length ? candidate : chosen);
    for (const width of [390, 320]) {
      await page.setViewportSize({ width, height: 844 });
      assert.equal(await panel.isVisible(), false);
      const closedWidth = await page.evaluate(() => document.documentElement.scrollWidth);
      const inventoryBounds = await page.locator("#human-review-inventory").boundingBox();
      assert.ok(inventoryBounds.x >= -1 && inventoryBounds.x + inventoryBounds.width <= width + 1,
        "Main-text inventory must fit the viewport at width " + width + ": " + path);
      await page.locator(selector(longNode.name)).click();
      await panel.waitFor({ state: "visible" });
      await assertCodeFirst(page, longNode, await page.locator("#companion-details-explicit").isChecked());
      await page.locator("#companion-details-explicit").check();
      const openWidth = await page.evaluate(() => document.documentElement.scrollWidth);
      assert.ok(openWidth <= closedWidth + 1,
        `Details increased page width from ${closedWidth} to ${openWidth} at viewport ${width}: ${path}`);
      const bounds = await panel.boundingBox();
      assert.ok(bounds.x >= -1 && bounds.x + bounds.width <= width + 1);
      assert.ok(bounds.height <= 844, "Bottom panel must fit the viewport");
      assert.ok(Math.abs(bounds.y + bounds.height - 844) <= 2, "Details panel must be docked to the bottom");
      if (closedWidth > width + 1) console.log(
        `Existing article overflow: ${path.split("/").at(-1)} (viewport ${width}, closed page ${closedWidth}); inventory and panel remain bounded.`);
      if (screenshots && index < 3 && width === 390) {
        await page.screenshot({ path: resolve(screenshots, `inventory-${index}-mobile.png`) });
      }
      await page.keyboard.press("Escape");
    }
    assert.equal(await page.evaluate(() => globalThis.inventoryAttack === true), false);
    if (path === fixture || path === plainFixture) assert.equal(await page.locator("#companion-details-content img").count(), 0);
    assert.deepEqual(errors, [], "Inventory interaction errors: " + path);
  } finally {
    page.off("pageerror", onPageError);
  }
}

try {
  // The inventory is an article component, not a JS-only menu. Verify it before
  // any script can create or filter elements.
  const plain = await browser.newContext({ javaScriptEnabled: false });
  const plainPage = await plain.newPage();
  for (const path of paths) await visibleInventory(plainPage, path);
  await plain.close();
  const interactive = await browser.newContext({ viewport: { width: 1440, height: 1100 } });
  const page = await interactive.newPage();
  for (const [index, path] of paths.entries()) {
    await page.setViewportSize({ width: 1440, height: 1100 });
    const report = await visibleInventory(page, path, true);
    await panelInteractions(page, report, path, index);
    console.log(`Companion inventory browser passed: ${path.split("/").at(-1)} (${report.nodes.length} declarations).`);
  }
  // Transport corruption must fail visibly without destroying the readable list.
  const expectedFixture = decodeDetails(
    fixtureHTML.match(/<script[^>]*id="companion-inventory-data"[^>]*>([\s\S]*?)<\/script>/)[1],
    "gzip-base64");
  for (const [label, damaged] of [["invalid-base64", "!!!!"],
    ["invalid-gzip", Buffer.from("this is not a gzip stream").toString("base64")]]) {
    const corrupted = resolve(temporary, label + ".html");
    await writeFile(corrupted, fixtureHTML.replace(
      /(<script[^>]*id="companion-inventory-data"[^>]*>)[\s\S]*?(<\/script>)/,
      (_, start, end) => start + damaged + end));
    await page.goto(pathToFileURL(corrupted).href);
    await page.locator("#human-review-inventory [role=alert]").waitFor({ state: "visible" });
    const names = await page.locator("#human-review-inventory button[data-companion-declaration]")
      .evaluateAll(nodes => nodes.map(node => node.dataset.companionDeclaration));
    assert.deepEqual(names.sort(), [...expectedFixture.nodes, ...expectedFixture.externalNodes]
      .map(node => node.name).sort(), "Corrupt details must preserve the complete static inventory");
    assert.equal(await page.locator("#companion-details-panel").isVisible(), false);
    assert.equal(await page.evaluate(() => globalThis.PhysicsLogicCompanionInventory), undefined);
    assert.equal(await page.locator('html[data-companion-inventory-ready="true"]').count(), 0);
  }
  await interactive.close();
  console.log(`Companion inventory browser checks passed on ${paths.length} pages: static completeness, keyboard opening, exact types/bodies, close/focus, hostile data, and mobile layout.`);
} finally {
  await browser.close();
  await rm(temporary, { recursive: true, force: true });
}
