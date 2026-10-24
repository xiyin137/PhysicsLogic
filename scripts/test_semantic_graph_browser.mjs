import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { readFile, readdir, mkdir, mkdtemp, writeFile, rm } from "node:fs/promises";
import { execFileSync } from "node:child_process";
import { tmpdir } from "node:os";
import { resolve, dirname } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { checkInspectionNotebook } from "./test_semantic_notebook.mjs";
import { checkLocalStatementContexts } from "./test_local_statement_context_browser.mjs";
import { checkAppliedPredicates } from "./test_applied_predicate_browser.mjs";
import { checkSCFEnergy } from "./test_scf_energy_browser.mjs";
import { checkChemicalForces } from "./test_chemical_force_browser.mjs";

const require = createRequire(import.meta.url);
const { chromium } = require(process.env.PHYSICSLOGIC_PLAYWRIGHT_MODULE || "playwright");
const root = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const REVIEW_PAGE_COUNT = 41;
const path = resolve(root, "docs/review/GuthRadiationHorizon.html");
const source = await readFile(path, "utf8");
const data = JSON.parse(source.split('<script type="application/json" id="graph-data">')[1].split("</script>")[0]);
const rootNode = data.nodes.find(node => node.name === data.roots[0].root);
const prefix = "PhysicsLogic.Papers.Guth1981.RadiationHorizon.";
const sharedRendererOnly = process.argv[2] === "--shared-renderer-only";
const screenshots = process.argv[sharedRendererOnly ? 3 : 2];
if (screenshots) await mkdir(screenshots, { recursive: true });
const browser = await chromium.launch({ headless: true });
const fixtureDirectories = [];
async function checkReviewPresentation(page, paths) {
  const measurements = [];
  for (const file of paths) {
    await page.goto(pathToFileURL(file).href);
    await page.waitForSelector('html[data-semantic-graph-ready="true"]');
    const report = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
    const selected = report.roots.find(item => item.root === report.primaryRoot);
    const node = report.nodes.find(item => item.name === selected.root);
    const reviews = report.nodes.map(item => item.review);
    assert.equal(await page.locator("#review-scope > p").textContent(), report.interpretationContext.scope);
    assert.match(await page.locator("header > .notice").textContent(), /Human semantic review is pending/);
    await page.locator("#review-scope > summary").focus();
    await page.keyboard.press("Enter");
    assert.equal(await page.locator("#review-scope > p").isVisible(), true);
    await page.keyboard.press("Enter");
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      for (const explicit of [false, true]) {
        await page.locator("#explicit").setChecked(explicit);
        const text = (value, key) => value[explicit ? "explicit" + key[0].toUpperCase() + key.slice(1) : key] || value[key] || "";
        assert.equal(await page.locator("#detail > .declaration-type").textContent(), text(node, "type"));
        assert.equal(await page.locator("#detail > .declaration-type").isVisible(), true);
        const breakdown = page.locator("#detail > .statement-breakdown");
        assert.equal(await breakdown.getAttribute("open"), null);
        const closed = await page.locator("#detail").boundingBox();
        const order = await page.evaluate(() => {
          const box = selector => document.querySelector(selector).getBoundingClientRect();
          return { viewControlsTop: box(".tabs").top + scrollY,
            viewControlsBottom: box(".tabs").bottom + scrollY,
            detailTop: box("#detail").top + scrollY };
        });
        assert.ok(order.viewControlsBottom < order.detailTop, "View selection must precede the long exact statement");
        assert.ok(order.viewControlsTop < 1400, "Review controls must not require traversing a long declaration");
        await breakdown.locator("summary").focus();
        await page.keyboard.press("Enter");
        assert.equal(await breakdown.locator("table").isVisible(), true);
        assert.equal(await breakdown.locator(".statement-conclusion").textContent(), text(node.statement, "conclusion"));
        assert.deepEqual(await breakdown.locator("tr").evaluateAll(rows => rows.slice(1).map(row =>
          [...row.children].map(cell => cell.textContent))), node.statement.binders.map(binder =>
          [binder.name, binder.binding + (binder.hypothesis ? " hypothesis" : " parameter"), text(binder, "type")]));
        const expanded = await page.locator("#detail").boundingBox();
        assert.ok(expanded.height > closed.height);
        assert.ok(await breakdown.locator("pre").evaluateAll(nodes => nodes.every(pre =>
          pre.checkVisibility() && pre.scrollHeight <= pre.clientHeight + 1 && pre.scrollWidth <= pre.clientWidth + 1)));
        assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
        measurements.push({ file: file.split("/").at(-1), width, explicit, ...order,
          closedDetailHeight: closed.height, expandedDetailHeight: expanded.height });
        await breakdown.locator("summary").focus();
        await page.keyboard.press("Enter");
        if (screenshots && !explicit && file.endsWith("NuclearExpansionControl.html")) {
          await page.evaluate(() => scrollTo(0, 0));
          await page.screenshot({ path: resolve(screenshots, "ksw-review-presentation-" + width + ".png") });
        }
      }
    }
    await page.setViewportSize({ width: 1440, height: 1100 });
    await page.locator("#explicit").uncheck();
    await page.locator("#specification-view").focus();
    await page.keyboard.press("Enter");
    const article = page.locator('.specification-declaration[data-declaration="' + selected.root + '"]');
    await article.locator(".statement-breakdown > summary").focus();
    await page.keyboard.press("Enter");
    assert.equal(await article.locator(".statement-binders").isVisible(), true);
    assert.equal(await article.locator(".statement-conclusion").textContent(), node.statement.conclusion);
    assert.equal(await page.locator('.specification-declaration[data-boundary="false"]').count(), selected.declarations.length);
    assert.equal(await page.locator('.specification-declaration[data-boundary="true"]').count(), selected.externalBoundaries.length);
    assert.deepEqual(await page.locator("#graph-data").evaluate(script => JSON.parse(script.textContent).nodes.map(item => item.review)), reviews);
    const noScript = await browser.newContext({ javaScriptEnabled: false });
    try {
      const fallback = await noScript.newPage();
      await fallback.goto(pathToFileURL(file).href);
      assert.equal(await fallback.locator("#detail > pre").textContent(), node.type);
      assert.equal(await fallback.locator("#detail > pre").isVisible(), true);
      await fallback.locator("#review-scope > summary").focus();
      await fallback.keyboard.press("Enter");
      assert.equal(await fallback.locator("#review-scope > p").textContent(), report.interpretationContext.scope);
      assert.equal(await fallback.locator("#review-scope > p").isVisible(), true);
    } finally { await noScript.close(); }
  }
  if (screenshots) await writeFile(resolve(screenshots, "review-presentation-layout.json"), JSON.stringify(measurements, null, 2));
  console.log("Review presentation passed: early view controls, unchanged exact statements and scope, keyboard-accessible complete binder breakdowns, retained dependency inventories, no review promotion, no-script fallback and 1440/390/320-pixel layouts.");
}
async function checkCompactFieldTables(page) {
  const dgz = "PhysicsLogic.Papers.DurrGoldsteinZanghi1992";
  const measurements = [];
  for (const [filename, name, limits] of [
    ["DGZFiniteTimeAgreement.html", dgz + ".EmpiricalAgreementData", [1800, 3600]],
    ["DGZFiniteTimeAgreement.html", dgz + ".TimeAgreementData", [600, 1200]],
    ["CalibratedMeasurementRecords.html", "PhysicsLogic.Framework.CoherentRecordMeasurement.Process", [500, 1100]],
  ]) {
    await page.goto(pathToFileURL(resolve(root, "docs/review", filename)).href);
    await page.waitForSelector('html[data-semantic-graph-ready="true"]');
    const report = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
    const expected = report.nodes.find(node => node.name === name);
    await page.locator("#inventory > summary").click();
    await page.locator("#search").fill(name);
    await page.locator('#inventory-list button[data-declaration="' + name + '"]').click();
    assert.equal(await page.locator("#detail .structure-fields th").count(), 2);
    for (const width of [1440, 768, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      await page.locator("#explicit").uncheck();
      const measured = await page.locator("#detail").evaluate(detail => {
        const fields = [...detail.querySelectorAll(".structure-field")];
        return {
          detailHeight: detail.getBoundingClientRect().height,
          contextHeight: detail.querySelector(".structure-context").getBoundingClientRect().height,
          fieldsHeight: fields.at(-1).getBoundingClientRect().bottom - fields[0].getBoundingClientRect().top,
          fields: fields.map(field => {
            const type = field.querySelector(".context-type"), link = field.querySelector(".field-link");
            return { name: link.dataset.declaration, localName: link.textContent,
              accessibleName: link.getAttribute("aria-label"), qualifiedName: field.querySelector(".projection-name").textContent,
              type: type.textContent, visible: type.checkVisibility() && !type.closest("details:not([open])"),
              fontSize: Number.parseFloat(getComputedStyle(type).fontSize),
              clipped: type.scrollHeight > type.clientHeight + 1 || type.scrollWidth > type.clientWidth + 1,
              restriction: field.querySelector(".context-restriction")?.textContent || "" };
          }),
        };
      });
      assert.deepEqual(measured.fields.map(field => field.name), expected.fields.map(field => field.name));
      for (const [index, field] of measured.fields.entries()) {
        const actual = expected.fields[index];
        assert.equal(field.localName, actual.context.name);
        assert.equal(field.qualifiedName, actual.name);
        assert.equal(field.accessibleName, "Inspect field " + actual.name);
        assert.equal(field.type, actual.context.type);
        assert.equal(field.restriction, actual.context.hypothesis ? "Proposition-valued field" : "");
        assert.equal(field.visible, true); assert.equal(field.clipped, false);
        assert.ok(field.fontSize >= 13, "Field types must not be made compact by shrinking their text");
      }
      assert.ok(measured.fieldsHeight < limits[width >= 760 ? 0 : 1], name + " field table is unnecessarily tall");
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      measurements.push({ filename, name, width, ...measured });
      if (screenshots && name.endsWith(".EmpiricalAgreementData") && [1440, 320].includes(width)) {
        await page.locator("#detail .structure-fields").screenshot({ path: resolve(screenshots,
          width === 1440 ? "compact-empirical-fields-desktop.png" : "compact-empirical-fields-mobile.png") });
      }
    }
    await page.setViewportSize({ width: 1440, height: 1100 });
    for (const [index, field] of expected.fields.entries()) {
      const projection = page.locator("#detail .field-projection").nth(index);
      await projection.locator("summary").click();
      assert.equal(await projection.locator("pre").textContent(), field.type);
      assert.equal(await projection.locator("pre").isVisible(), true);
      assert.equal(await projection.locator(".projection-name").textContent(), field.name);
      await projection.locator("summary").click();
    }
    const first = expected.fields[0];
    await page.locator('#detail .field-link[data-declaration="' + first.name + '"]').focus();
    await page.keyboard.press("Enter");
    assert.equal(await page.locator("#detail > .full-name").textContent(), first.name);
  }
  if (screenshots) await writeFile(resolve(screenshots, "compact-fields-layout-after.json"), JSON.stringify(measurements, null, 2));
  console.log("Compact field tables passed: exact visible constructor-scoped types, qualified identities, full projections, keyboard navigation, no clipped or shrunken field types, and bounded layout at 1440, 768, 390 and 320 pixels.");
}
async function checkCompleteSpecifications(page, paths) {
  let statements = 0;
  const downloadNames = new Set();
  for (const file of paths) {
    await page.goto(pathToFileURL(file).href);
    await page.waitForSelector('html[data-semantic-graph-ready="true"]');
    const report = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
    await page.locator("#comparison-panel > summary").click();
    const downloading = page.waitForEvent("download");
    await page.locator("#export-extraction").click();
    const download = await downloading;
    const pageName = file.split("/").at(-1).replace(/\.html$/i, "");
    assert.equal(download.suggestedFilename(), "physicslogic-" + pageName + "-" + report.sourceSnapshot.slice(0, 12) + ".json");
    assert.ok(!downloadNames.has(download.suggestedFilename()));
    downloadNames.add(download.suggestedFilename());
    assert.deepEqual(JSON.parse(await readFile(await download.path(), "utf8")).report, report);
    await page.locator("#comparison-panel > summary").click();
    await page.locator("#specification-view").click();
    for (const selected of report.roots) {
      await page.locator("#root-picker").selectOption(selected.root);
      assert.equal(await page.locator("#diagram").isVisible(), false);
      assert.equal(await page.locator("#detail").isVisible(), false);
      for (const explicit of [false, true]) {
        await page.locator("#explicit").setChecked(explicit);
        const rendered = await page.locator("#specification").evaluate(section => ({
          groups: [...section.querySelectorAll(".specification-group")].map(group => ({
            declarations: [...group.querySelectorAll("article")].map(node => node.dataset.declaration),
            recursive: group.dataset.recursive === "true",
          })),
          entries: [...section.querySelectorAll("article")].map(article => ({
            name: article.dataset.declaration, boundary: article.dataset.boundary === "true",
            kind: article.querySelector(".declaration-kind").textContent,
            declarationType: article.querySelector(".declaration-type").textContent,
            code: [...article.querySelectorAll(":scope > pre")].map(node => node.textContent),
            conclusion: article.querySelector(".statement-conclusion")?.textContent ?? null,
            breakdownClosed: article.querySelector(".statement-breakdown")?.open === false,
            binders: [...article.querySelectorAll("table.statement-binders tr")].slice(1).map(row =>
              [...row.children].map(cell => cell.textContent)),
            context: article.querySelector(".structure-context") ? {
              constructor: article.querySelector(".context-constructor").textContent,
              parameters: [...article.querySelectorAll(".structure-parameters tr[data-context-binder]")].map(row =>
                [row.children[0].textContent, row.children[1].textContent, row.querySelector(".context-type").textContent]),
              fields: [...article.querySelectorAll(".structure-field")].map(field => ({
                name: field.querySelector(".context-name").textContent,
                qualifiedName: field.querySelector(".projection-name").textContent,
                restriction: field.querySelector(".context-restriction")?.textContent || "",
                type: field.querySelector(".context-type").textContent,
                typeVisible: field.querySelector(".context-type").checkVisibility() && !field.querySelector(".context-type").closest("details:not([open])"),
                projection: field.querySelector(".field-projection pre").textContent,
              })),
              result: article.querySelector(".context-result").textContent,
              parts: [...article.querySelectorAll(".context-references")].map(part => ({
                part: part.dataset.contextPart,
                binders: [...part.querySelectorAll(".context-locals button")].map(button => Number(button.dataset.binder)),
                declarations: [...part.querySelectorAll(".context-declarations button")].map(button => ({
                  name: button.dataset.declaration, boundary: button.dataset.boundary === "true",
                })),
              })),
            } : null,
            parts: [...article.querySelectorAll(".statement-part")].map(part => ({
              part: part.dataset.part, expression: part.querySelector("pre").textContent,
              binders: [...part.querySelectorAll(".part-binders button")].map(button => Number(button.dataset.binder)),
              declarations: [...part.querySelectorAll(".part-declarations button")].map(button => ({
                name: button.dataset.declaration, boundary: button.dataset.boundary === "true",
              })),
            })),
            expansions: [...article.querySelectorAll(".applied-predicate")].map(part => ({
              part: part.dataset.part, scope: part.dataset.scope,
              original: part.querySelector(".predicate-original").textContent,
              definition: part.querySelector(".predicate-definition").dataset.declaration,
              expression: part.querySelector(".predicate-expansion").textContent,
              binders: [...part.querySelectorAll(".part-binders button")].map(button => Number(button.dataset.binder)),
              declarations: [...part.querySelectorAll(".part-declarations button")].map(button => ({
                name: button.dataset.declaration, boundary: button.dataset.boundary === "true",
              })),
            })),
            fields: [...article.querySelectorAll(".field-link")].map(node => node.dataset.declaration),
            fieldMetadata: [...article.querySelectorAll(".field-metadata")].map(node => node.textContent),
            parents: [...article.querySelectorAll(".parent-entry")].map(entry => ({
              position: Number(entry.dataset.position), embedded: entry.dataset.embedded === "true",
              structure: entry.querySelector('[data-role="structure"]').textContent,
              projection: entry.querySelector('[data-role="projection"]').textContent,
              kind: entry.querySelector(".parent-kind").textContent,
              type: entry.querySelector("pre").textContent,
            })),
            dependencies: [...article.querySelectorAll(".specification-dependencies a")].map(link => ({
              name: link.textContent, target: document.getElementById(link.hash.slice(1))?.dataset.declaration,
            })),
            reviews: [...article.querySelectorAll(".review-status")].map(node => node.textContent),
            meaningPath: {
              root: article.querySelector(".meaning-path").dataset.root,
              target: article.querySelector(".meaning-path").dataset.target,
              reachable: article.querySelector(".meaning-path").dataset.reachable,
              names: [...article.querySelectorAll(".meaning-path li")].map(item => item.dataset.declaration),
              boundaries: [...article.querySelectorAll(".meaning-path li")].map(item => item.dataset.boundary === "true"),
            },
            proofReferences: [...article.querySelectorAll("summary")].some(node => node.textContent.startsWith("Proof references")),
            clipped: [...article.querySelectorAll("pre")].some(node => node.scrollHeight > node.clientHeight + 1 || node.scrollWidth > node.clientWidth + 1),
          })),
        }));
        assert.deepEqual(rendered.groups, selected.meaningGroups);
        assert.deepEqual(rendered.entries.map(node => node.name),
          [...selected.meaningGroups.flatMap(group => group.declarations), ...selected.externalBoundaries]);
        const distances = new Map([[selected.root, 0]]);
        let changed = true;
        while (changed) {
          changed = false;
          for (const node of report.nodes) {
            if (!distances.has(node.name)) continue;
            for (const dependency of node.dependencies) {
              const distance = distances.get(node.name) + 1;
              if (!distances.has(dependency) || distance < distances.get(dependency)) {
                distances.set(dependency, distance); changed = true;
              }
            }
          }
        }
        for (const entry of rendered.entries) {
          const node = [...report.nodes, ...report.externalNodes].find(node => node.name === entry.name);
          const path = entry.meaningPath;
          assert.equal(path.root, selected.root); assert.equal(path.target, entry.name);
          assert.equal(path.reachable, "true");
          assert.equal(path.names[0], selected.root); assert.equal(path.names.at(-1), entry.name);
          assert.equal(path.names.length - 1, distances.get(entry.name));
          assert.equal(new Set(path.names).size, path.names.length);
          assert.deepEqual(path.boundaries, path.names.map(name => report.externalNodes.some(n => n.name === name)));
          for (let i = 1; i < path.names.length; i++)
            assert.ok(report.nodes.find(n => n.name === path.names[i - 1]).dependencies.includes(path.names[i]));
          const text = (value, key) => value[explicit ? "explicit" + key[0].toUpperCase() + key.slice(1) : key] || value[key] || "";
          assert.equal(entry.declarationType, text(node, "type"));
          const code = node.structureContext ? [] : [text(node, "type")];
          if (node.body !== undefined) code.push(text(node, "body"));
          code.push(...(node.recursorRules || []).map(rule => text(rule, "rhs")));
          assert.deepEqual(entry.code, code, entry.name);
          assert.equal(entry.conclusion, node.statement ? text(node.statement, "conclusion") : null);
          assert.equal(entry.breakdownClosed, Boolean(node.statement));
          assert.deepEqual(entry.binders, (node.statement?.binders || []).map(binder =>
            [binder.name, binder.binding + (binder.hypothesis ? " hypothesis" : " parameter"), text(binder, "type")]));
          const parts = node.statement ? [
            ...node.statement.binders.map((binder, index) => ({ part: String(index),
              expression: text(binder, "type"), references: binder.references })),
            { part: "conclusion", expression: text(node.statement, "conclusion"), references: node.statement.conclusionReferences },
          ] : [];
          assert.deepEqual(entry.parts, parts.map(part => ({
            part: part.part, expression: part.expression, binders: part.references.binders,
            declarations: part.references.declarations.map(name => ({ name,
              boundary: report.externalNodes.some(node => node.name === name) })),
          })), entry.name);
          const expansionContext = node.localStatementContext || node.statement;
          assert.deepEqual(entry.expansions, (node.appliedPredicates?.entries || []).map(part => ({
            part: part.part, scope: node.appliedPredicates.scope,
            original: part.part === "conclusion" ? text(expansionContext, "conclusion") :
              text(expansionContext[node.localStatementContext ? "entries" : "binders"][Number(part.part)], "type"),
            definition: part.definition, expression: text(part, "expression"), binders: part.references.binders,
            declarations: part.references.declarations.map(name => ({ name,
              boundary: report.externalNodes.some(node => node.name === name) })),
          })), entry.name);
          assert.deepEqual(entry.fields, (node.fields || []).map(field => field.name));
          assert.deepEqual(entry.fieldMetadata, (node.fields || []).map(field =>
            "Field " + (field.position + 1) + ": " + field.binding +
              (field.subobject ? "; embedded parent " + field.subobject : "")));
          if (node.structureContext) {
            const context = node.structureContext;
            assert.deepEqual(entry.context, {
              constructor: context.constructor,
              parameters: context.parameters.map(binder => [binder.name,
                binder.binding + (binder.hypothesis ? " hypothesis" : " parameter"), text(binder, "type")]),
              fields: node.fields.map(field => ({
                name: field.context.name, qualifiedName: field.name,
                restriction: field.context.hypothesis ? "Proposition-valued field" : "",
                type: text(field.context, "type"), typeVisible: true, projection: text(field, "type"),
              })),
              result: text(context, "result"),
              parts: [...context.parameters.map(b => b.references), ...node.fields.map(f => f.context.references), context.resultReferences]
                .map((references, index, parts) => ({
                  part: index === parts.length - 1 ? "result" : String(index), binders: references.binders,
                  declarations: references.declarations.map(name => ({ name, boundary: report.externalNodes.some(n => n.name === name) })),
                })),
            }, entry.name);
          } else assert.equal(entry.context, null);
          assert.deepEqual(entry.parents, (node.parents || []).map(parent => ({
            position: parent.position, embedded: parent.embedded,
            structure: parent.structure, projection: parent.projection,
            kind: "Parent " + (parent.position + 1) + ": " +
              (parent.embedded ? "embedded subobject" : "reconstructed from shared fields"),
            type: text(parent, "type"),
          })));
          assert.equal(entry.proofReferences, false);
          assert.equal(entry.clipped, false, entry.name);
          const kind = node.isClass ? "class" : node.isStructure ? "structure" : node.isInstance ? "instance" : node.kind;
          assert.equal(entry.kind, "Declaration kind: " + kind);
          if (entry.boundary) assert.deepEqual(entry.reviews, []);
          else {
            assert.deepEqual(entry.dependencies, node.dependencies.map(name => ({ name, target: name })));
            assert.deepEqual(entry.reviews, ["Human semantic review pending"]);
          }
        }
      }
      statements++;
    }
    await page.locator("#home").click();
    await page.locator("#explicit").uncheck();
    await page.setViewportSize({ width: 390, height: 844 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth), file + " complete specification overflows at 390px");
    const entry = page.locator('.specification-declaration[data-boundary="false"]').last();
    if (screenshots && file.endsWith("ResidualInference.html")) {
      await entry.screenshot({ path: resolve(screenshots, "complete-specification-mobile.png") });
      await page.setViewportSize({ width: 1440, height: 1100 });
      await entry.scrollIntoViewIfNeeded();
      await page.screenshot({ path: resolve(screenshots, "complete-specification-desktop.png") });
    }
    const name = await entry.getAttribute("data-declaration");
    await entry.locator(".specification-inspect").click();
    assert.equal(await page.locator("#meaning-view").getAttribute("aria-pressed"), "true");
    assert.equal(await page.locator("#specification").isVisible(), false);
    assert.equal(await page.locator("#detail > .full-name").textContent(), name);
    assert.equal(await page.evaluate(() => document.activeElement.id), "diagram");
    await page.setViewportSize({ width: 1440, height: 1100 });
  }
  console.log("Complete specification browser checks passed: " + statements + " selected statements, exact project and boundary inventories, shortest meaning-reference paths, dependency links, all types, bodies, fields, binders, recursor rules, instance labels, distinct page-and-snapshot exports, explicit printing, pending review and mobile layout.");
}

async function checkMeaningPathNavigation(page, screenshots) {
  await page.goto(pathToFileURL(resolve(root, "docs/review/RejectedMoves.html")).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const report = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const selected = report.roots.find(item => item.root === report.primaryRoot);
  const energy = "PhysicsLogicConsumer.RejectedMoves.energy";
  const statuses = report.nodes.map(node => node.review);
  await page.locator("#specification-view").click();
  const article = page.locator(`.specification-declaration[data-declaration="${energy}"]`);
  await article.locator(".meaning-path > summary").click();
  await article.locator(`.meaning-path-link[data-declaration="${energy}"]`).focus();
  await page.keyboard.press("Enter");
  assert.equal(await page.locator("#meaning-view").getAttribute("aria-pressed"), "true");
  assert.equal(await page.locator("#root-picker").inputValue(), selected.root);
  assert.equal(await page.locator("#detail > .full-name").textContent(), energy);
  for (const width of [1440, 390, 320]) {
    await page.setViewportSize({ width, height: 1100 });
    const disclosure = page.locator("#detail .meaning-path");
    if (!await disclosure.evaluate(node => node.open)) await disclosure.locator("summary").click();
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      await page.locator("#detail .meaning-path").evaluate(node => { node.open = true; });
      const links = await page.locator("#detail .meaning-path-link").evaluateAll(items => items.map(item => ({
        name: item.textContent, declaration: item.dataset.declaration,
        accessible: item.getAttribute("aria-label"), visible: item.checkVisibility(),
        clipped: item.scrollWidth > item.clientWidth + 1 || item.scrollHeight > item.clientHeight + 1,
        size: Number.parseFloat(getComputedStyle(item).fontSize),
      })));
      assert.equal(links[0].name, selected.root); assert.equal(links.at(-1).name, energy);
      assert.ok(links.length >= 3);
      for (const link of links) {
        assert.equal(link.name, link.declaration);
        assert.equal(link.accessible, "Inspect meaning-path declaration " + link.name);
        assert.equal(link.visible, true); assert.equal(link.clipped, false); assert.ok(link.size >= 13);
      }
      assert.match(await page.locator("#detail .meaning-path").textContent(), /not a logical implication/);
      assert.match(await page.locator("#detail .meaning-path").textContent(), /Other paths and dependencies still matter/);
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    await page.locator("#explicit").uncheck();
    await page.locator("#detail .meaning-path").evaluate(node => { node.open = true; });
    if (screenshots && width !== 390) await page.locator("#detail .meaning-path").screenshot({
      path: resolve(screenshots, width === 1440 ? "meaning-path-desktop.png" : "meaning-path-mobile.png"),
    });
  }
  const names = await page.locator("#detail .meaning-path-link").evaluateAll(items => items.map(item => item.dataset.declaration));
  for (const name of names.slice(0, -1)) {
    await page.locator("#detail .meaning-path").evaluate(node => { node.open = true; });
    await page.locator(`#detail .meaning-path-link[data-declaration="${name}"]`).focus();
    await page.keyboard.press("Enter");
    assert.equal(await page.locator("#detail > .full-name").textContent(), name);
    assert.equal(await page.locator("#root-picker").inputValue(), selected.root);
    await page.locator("#back").click();
    assert.equal(await page.locator("#detail > .full-name").textContent(), energy);
  }
  if (!await page.locator("#inventory").evaluate(node => node.open)) await page.locator("#inventory > summary").click();
  const proofOnly = selected.proofDeclarations.find(name => !selected.declarations.includes(name));
  assert.ok(proofOnly);
  for (const name of [proofOnly, "Real.exp"]) {
    await page.locator("#search").fill(name);
    await page.locator(`#inventory-list button[data-declaration="${name}"]`).click();
    await page.locator("#detail .meaning-path > summary").click();
    const disclosure = page.locator("#detail .meaning-path");
    if (name === proofOnly) {
      assert.equal(await disclosure.getAttribute("data-reachable"), "false");
      assert.equal(await disclosure.locator("li").count(), 0);
      assert.match(await disclosure.textContent(), /no meaning-reference path is asserted/);
    } else {
      assert.equal(await disclosure.getAttribute("data-reachable"), "true");
      assert.equal(await disclosure.locator("li").last().getAttribute("data-boundary"), "true");
      assert.match(await disclosure.locator("li").last().textContent(), /External boundary: type only/);
    }
  }
  assert.deepEqual(await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent).nodes.map(item => item.review)), statuses);
  assert.match(await page.locator("#notebook-count").textContent(), /^0 entries/);
  await page.setViewportSize({ width: 1440, height: 1100 });
  console.log("Meaning-path navigation passed: actual energy/acceptance dependencies, complete-view and keyboard navigation, context-preserving history, external boundary, proof-only exclusion, unchanged reviews, both printing modes and desktop/mobile layouts.");
}

async function checkExtractionComparison(page, layout, fixturePath) {
  const variants = JSON.parse(execFileSync(process.env.PHYSICSLOGIC_PYTHON || "python3",
    ["-B", resolve(root, "scripts/test_meaning_inspection.py"), "--comparison-fixtures"],
    { cwd: root, encoding: "utf8", timeout: 120000, maxBuffer: 16 * 1024 * 1024 }));
  const checks = await page.evaluate(({ before, after, opened }) => {
    const api = globalThis.PhysicsLogicComparison;
    const old = api.decode(api.encode(before)), current = api.decode(api.encode(after));
    const change = api.compare(old, current, "diamondClaim");
    const readableChange = api.compare(old, api.decode(api.encode(opened)), "diamondClaim");
    const proof = structuredClone(before);
    const theorem = proof.nodes.find(node => node.name === "Stray.claim");
    theorem.proofReferences = []; theorem.sourceLine = 99999;
    theorem.review = { status: "reviewed", record: { reviewer: "Not an actual review" } };
    const proofChange = api.compare(old, api.index(proof), "Stray.claim");
    proof.sourceFiles["PhysicsLogic/InspectionFixture.lean"] = "a".repeat(64);
    const sourceChange = api.compare(old, api.index(proof), "Stray.claim");
    const boundary = structuredClone(before);
    boundary.roots = boundary.roots.filter(item => item.root === "diamondClaim");
    const bound = boundary.nodes.find(node => node.name === "Stray.bound");
    boundary.nodes = boundary.nodes.filter(node => node.name !== bound.name);
    boundary.externalNodes.push(Object.fromEntries(["name", "module", "kind", "type", "explicitType"].map(key => [key, bound[key]])));
    boundary.roots[0].declarations = boundary.roots[0].declarations.filter(name => name !== bound.name);
    boundary.roots[0].externalBoundaries.push(bound.name);
    const boundaryChange = api.compare(old, api.index(boundary), "diamondClaim");
    const legacy = structuredClone(before);
    legacy.schemaVersion = 4;
    legacy.nodes.forEach(node => {
      for (const key of ["structureContext", "constructorTelescope", "constructorInductive", "constructorParameters", "constructorFields", "localStatementContext", "appliedPredicates"]) delete node[key];
      node.fields.forEach(field => { delete field.context; });
    });
    const legacyChange = api.compare(api.decode(api.encode(legacy)), old, "contextualClaim");
    const legacy5 = structuredClone(before); legacy5.schemaVersion = 5;
    legacy5.nodes.forEach(node => { delete node.localStatementContext; delete node.appliedPredicates; });
    const legacy5Change = api.compare(api.decode(api.encode(legacy5)), old, "Stray.localData");
    const localChange = api.compare(old, current, "Stray.localData");
    const rejected = [];
    for (const mutation of ["schema", "duplicate-node", "unresolved-edge", "missing-field", "field-order", "parent-edge", "closure", "external-body"]) {
      const broken = structuredClone(before);
      const diamond = broken.nodes.find(node => node.name === "Stray.Diamond");
      if (mutation === "schema") broken.schemaVersion = 3;
      if (mutation === "duplicate-node") broken.nodes.push(structuredClone(diamond));
      if (mutation === "unresolved-edge") diamond.dependencies.push("Absent");
      if (mutation === "missing-field") delete diamond.fields;
      if (mutation === "field-order") diamond.fields.reverse();
      if (mutation === "parent-edge") diamond.dependencies = diamond.dependencies.filter(name => name !== "Stray.Diamond.toRightBranch");
      if (mutation === "closure") broken.roots.find(node => node.root === "diamondClaim").declarations.pop();
      if (mutation === "external-body") broken.externalNodes[0].body = "Not an unexpanded boundary";
      try { api.decode(JSON.stringify({ format: "physicslogic-review-extraction", version: 1, report: broken })); }
      catch { rejected.push(mutation); }
    }
    for (const [name, invalid] of [
      ["duplicate-json-key", api.encode(before).replace('"version":1', '"version":1,"version":1')],
      ["html", "<html><script>throw new Error('must not execute')</script></html>"],
      ["oversize", " ".repeat(api.limit + 1)],
    ]) {
      try { api.decode(invalid); } catch { rejected.push(name); }
    }
    for (const mutation of ["missing-context", "missing-field-context", "context-binding", "forward-context-reference",
      "missing-context-declaration", "wrong-context-constructor", "legacy-with-context"]) {
      const broken = structuredClone(before), node = broken.nodes.find(n => n.name === "Stray.DependentInputs");
      if (mutation === "missing-context") delete node.structureContext;
      if (mutation === "missing-field-context") delete node.fields[1].context;
      if (mutation === "context-binding") node.fields[0].context.binding = "explicit";
      if (mutation === "forward-context-reference") node.fields[1].context.references.binders = [4];
      if (mutation === "missing-context-declaration") node.fields[3].context.references.declarations = node.fields[3].context.references.declarations.filter(name => name !== "Eq");
      if (mutation === "wrong-context-constructor") node.structureContext.constructor = "Stray.DependentInputs";
      if (mutation === "legacy-with-context") broken.schemaVersion = 4;
      try { api.decode(JSON.stringify({ format: "physicslogic-review-extraction", version: 1, report: broken })); }
      catch { rejected.push(mutation); }
    }
    for (const mutation of ["missing-local", "unchecked-local", "missing-local-value", "self-local-reference",
      "forward-local-reference", "missing-local-reference", "defined-parameter", "legacy5-with-local"]) {
      const broken = structuredClone(before), node = broken.nodes.find(n => n.name === "Stray.localData");
      const local = node.localStatementContext;
      if (mutation === "missing-local") delete node.localStatementContext;
      if (mutation === "unchecked-local") local.reconstructionChecked = false;
      if (mutation === "missing-local-value") delete local.entries[1].value;
      if (mutation === "self-local-reference") local.entries[1].valueReferences.binders = [1];
      if (mutation === "forward-local-reference") local.entries[1].references.binders = [4];
      if (mutation === "missing-local-reference") delete local.entries[1].valueReferences;
      if (mutation === "defined-parameter") local.entries[0].value = "0";
      if (mutation === "legacy5-with-local") broken.schemaVersion = 5;
      try { api.decode(JSON.stringify({ format: "physicslogic-review-extraction", version: 1, report: broken })); }
      catch { rejected.push(mutation); }
    }
    return { change, readableChange, proofChange, sourceChange, boundaryChange, legacyChange, legacy5Change, localChange, rejected,
      lawDifferences: api.differences(api.specification(old.nodes.get("Stray.Law")), api.specification(current.nodes.get("Stray.Law"))) };
  }, variants);
  assert.ok(checks.change.added.includes("Stray.replacementBound"));
  assert.ok(checks.change.added.includes("Stray.Diamond.extraDatum"));
  assert.ok(checks.change.removed.includes("Stray.bound"));
  assert.ok(checks.change.changed.includes("Stray.Law"));
  assert.ok(checks.change.changed.includes("Stray.LeftBranch.leftRestriction"));
  assert.ok(checks.lawDifferences.some(part => part.path.join(".") === "explicitBody"));
  assert.deepEqual(checks.readableChange.changed, []);
  assert.deepEqual(checks.readableChange.added, []);
  assert.deepEqual(checks.readableChange.removed, []);
  assert.ok(checks.readableChange.readableOnly.includes("Stray.Law"));
  assert.deepEqual(checks.proofChange.changed, []);
  assert.deepEqual(checks.proofChange.readableOnly, []);
  assert.deepEqual(checks.proofChange.changedSources, []);
  assert.deepEqual(checks.sourceChange.changed, []);
  assert.deepEqual(checks.sourceChange.changedSources, ["PhysicsLogic/InspectionFixture.lean"]);
  assert.deepEqual(checks.boundaryChange.changed, ["Stray.bound"]);
  assert.deepEqual(checks.boundaryChange.readableOnly, []);
  assert.deepEqual(checks.boundaryChange.added, []);
  assert.deepEqual(checks.boundaryChange.removed, []);
  assert.equal(checks.rejected.length, 26);
  assert.ok(checks.legacy5Change.schemaChanged);
  assert.deepEqual(checks.legacy5Change.readableOnly, []);
  assert.ok(checks.localChange.changed.includes("Stray.localData"));
  assert.equal(checks.legacyChange.schemaChanged, true);
  assert.deepEqual(checks.legacyChange.readableOnly, []);
  assert.ok(checks.legacyChange.changed.includes("Stray.DependentInputs"));
  assert.deepEqual(checks.legacyChange.added, []);
  assert.deepEqual(checks.legacyChange.removed, []);

  await page.goto(pathToFileURL(fixturePath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  await page.locator("#comparison-panel > summary").click();
  const downloadEvent = page.waitForEvent("download");
  await page.locator("#export-extraction").click();
  const download = await downloadEvent;
  const exported = await readFile(await download.path(), "utf8");
  assert.deepEqual(JSON.parse(exported).report, layout);
  const upload = async contents => {
    await page.locator("#baseline-file").setInputFiles({ name: "earlier-extraction.json", mimeType: "application/json", buffer: Buffer.from(contents) });
    await page.waitForFunction(() => document.getElementById("comparison-status").textContent !== "No earlier extraction selected.");
  };
  await upload(exported);
  assert.match(await page.locator("#comparison-status").textContent(), /0 changed specifications, 0 readable-form-only, 0 added to scope, 0 removed/);
  const rawPrinting = JSON.stringify({ format: "physicslogic-review-extraction", version: 1, report: variants.before });
  await upload(rawPrinting);
  assert.match(await page.locator("#comparison-status").textContent(), /0 changed specifications, [1-9]\d* readable-form-only/);
  assert.equal(await page.locator('.comparison-change[data-change="changed"]').count(), 0);
  const readableLaw = page.locator('.comparison-change[data-change="readable-form-only"][data-declaration="Stray.Law"]');
  await readableLaw.locator("summary").click();
  assert.deepEqual(await readableLaw.locator('section[data-path="body"] pre').allTextContents(),
    [variants.before.nodes.find(node => node.name === "Stray.Law").body,
      layout.nodes.find(node => node.name === "Stray.Law").body]);
  assert.equal(await readableLaw.locator('section[data-path="explicitBody"]').count(), 0);
  assert.match(await page.locator("#comparison-results").textContent(), /not a fresh Lean check/);
  await page.setViewportSize({ width: 1440, height: 1100 });
  if (screenshots) await readableLaw.screenshot({ path: resolve(screenshots, "readable-only-comparison-desktop.png") });
  await page.setViewportSize({ width: 320, height: 844 });
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
  if (screenshots) await readableLaw.screenshot({ path: resolve(screenshots, "readable-only-comparison-mobile.png") });
  const readableSourceChange = structuredClone(variants.before);
  readableSourceChange.sourceFiles["PhysicsLogic/InspectionFixture.lean"] = "f".repeat(64);
  await upload(JSON.stringify({ format: "physicslogic-review-extraction", version: 1, report: readableSourceChange }));
  assert.match(await page.locator("#comparison-status").textContent(), /0 changed specifications, [1-9]\d* readable-form-only/);
  assert.equal(await page.locator(".comparison-sources").count(), 1);
  assert.match(await page.locator(".comparison-sources").textContent(), /Source changes can invalidate reviews/);
  assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
  const legacy = structuredClone(layout); legacy.schemaVersion = 4;
  legacy.nodes.forEach(node => {
    for (const key of ["structureContext", "constructorTelescope", "constructorInductive", "constructorParameters", "constructorFields", "localStatementContext", "appliedPredicates"]) delete node[key];
    node.fields.forEach(field => { delete field.context; });
  });
  await upload(JSON.stringify({ format: "physicslogic-review-extraction", version: 1, report: legacy }));
  assert.match(await page.locator(".comparison-schema").textContent(), /schema changed from 4 to 7/);
  assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
  const encodedVariant = JSON.stringify({ format: "physicslogic-review-extraction", version: 1, report: variants.after });
  await upload(encodedVariant);
  const law = page.locator('.comparison-change[data-declaration="Stray.Law"]');
  await law.locator("summary").click();
  const beforeLaw = variants.after.nodes.find(node => node.name === "Stray.Law");
  const nowLaw = layout.nodes.find(node => node.name === "Stray.Law");
  assert.deepEqual(await law.locator('section[data-path="explicitBody"] pre').allTextContents(),
    [beforeLaw.explicitBody, nowLaw.explicitBody]);
  assert.ok(await page.locator('.comparison-change[data-change="added"][data-declaration="Stray.bound"]').count());
  assert.ok(await page.locator('.comparison-change[data-change="removed"][data-declaration="Stray.replacementBound"]').count());
  await page.setViewportSize({ width: 390, height: 844 });
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
  if (screenshots) await law.screenshot({ path: resolve(screenshots, "semantic-comparison-mobile.png") });
  await page.setViewportSize({ width: 1440, height: 1100 });
  if (screenshots) await law.screenshot({ path: resolve(screenshots, "semantic-comparison-desktop.png") });
  await law.getByRole("button", { name: "Inspect current declaration" }).click();
  assert.equal(await page.locator("#detail > .full-name").textContent(), "Stray.Law");
  const malicious = structuredClone(layout);
  malicious.nodes.find(node => node.name === "Stray.Law").body = '</script><img src="https://invalid.example/test" onerror="alert(1)">';
  malicious.nodes.forEach(node => { node.review = { status: "reviewed", record: { reviewer: "Untrusted" } }; });
  await upload(JSON.stringify({ format: "physicslogic-review-extraction", version: 1, report: malicious }));
  await page.locator('.comparison-change[data-declaration="Stray.Law"] > summary').click();
  assert.equal(await page.locator("#comparison-panel img").count(), 0);
  assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
  await upload(exported.replace('"version":1', '"version":1,"version":1'));
  assert.match(await page.locator("#comparison-status").textContent(), /Comparison rejected/);
  assert.equal(await page.locator("#comparison-status").getAttribute("role"), "alert");
  assert.equal(await page.locator(".comparison-change").count(), 0);
  await page.locator("#clear-comparison").click();
  assert.equal(await page.locator("#comparison-status").textContent(), "No earlier extraction selected.");
  assert.equal(await page.locator("#clear-comparison").isDisabled(), true);
  console.log("Extraction comparison browser checks passed: real compiled field, predicate and local-value changes, separately classified readable forms with unchanged explicit specifications, retained source warnings and pending review, added/removed scope, boundary-role change, exact before/after values, twenty-six rejected malformed inputs, schema-4/5 import with explicit schema-change notice, offline export/import, inert text, no imported review approval, clear and mobile layout.");
  await checkInspectionNotebook(page, fixturePath, variants, screenshots);
}
async function checkArgumentScopes(page, paths) {
  let pairs = 0;
  for (const file of paths) {
    await page.goto(pathToFileURL(file).href);
    await page.waitForSelector('html[data-semantic-graph-ready="true"]');
    const report = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
    const before = JSON.stringify(report.nodes.map(node => node.review));
    const names = await page.locator("#root-picker option").allTextContents();
    assert.ok(names.every(name => /^(Main review statement|Additional statement): /.test(name)));
    assert.ok(names.every(name => !/^(Diagnostic|Physics argument): /.test(name)));
    await page.locator("#argument-comparison > summary").click();
    assert.match(await page.locator("#argument-comparison").textContent(), /may be instantiated differently/);
    assert.match(await page.locator("#argument-comparison").textContent(), /not a set of independent assumptions/);
    for (const [position, first] of report.roots.entries()) {
      const second = report.roots[(position + 1) % report.roots.length];
      await page.locator("#root-picker").selectOption(first.root);
      await page.locator("#argument-comparison-target").selectOption(second.root);
      for (const explicit of [false, true]) {
        await page.locator("#explicit").setChecked(explicit);
        for (const selected of [first, second]) {
          const expected = report.nodes.find(node => node.name === selected.root);
          assert.equal(await page.locator(`.argument-comparison-statement[data-root="${selected.root}"] > pre`).textContent(),
            explicit ? expected.explicitType : expected.type);
        }
      }
      await page.locator("#explicit").uncheck();
      for (const [role, field] of [["project", "declarations"], ["boundary", "externalBoundaries"]]) {
        const a = new Set(first[field]), b = new Set(second[field]);
        const expected = { shared: [...a].filter(name => b.has(name)).sort(),
          leftOnly: [...a].filter(name => !b.has(name)).sort(), rightOnly: [...b].filter(name => !a.has(name)).sort() };
        for (const [part, values] of Object.entries(expected)) {
          const group = page.locator(`.argument-partition[data-role="${role}"][data-part="${part}"]`);
          assert.deepEqual(await group.locator("button").evaluateAll(buttons => buttons.map(button => button.dataset.declaration)), values);
          assert.ok((await group.locator("summary").textContent()).endsWith("(" + values.length + ")"));
        }
      }
      if (first.root !== report.primaryRoot)
        assert.match(await page.locator("#argument-kind").textContent(), /selection order does not classify/);
      pairs++;
    }
    const first = report.roots[0], second = report.roots[1];
    await page.locator("#root-picker").selectOption(first.root);
    await page.locator("#argument-comparison-target").selectOption(first.root);
    assert.equal(await page.locator('.argument-partition[data-part="leftOnly"] button, .argument-partition[data-part="rightOnly"] button').count(), 0);
    await page.locator("#argument-comparison-target").selectOption(second.root);
    const onlyRight = second.declarations.find(name => !first.declarations.includes(name));
    if (onlyRight) {
      await page.locator('.argument-partition[data-role="project"][data-part="rightOnly"] > summary').click();
      await page.locator(`.argument-partition[data-role="project"][data-part="rightOnly"] button[data-declaration="${onlyRight}"]`).click();
      assert.equal(await page.locator("#root-picker").inputValue(), second.root);
      assert.equal(await page.locator("#detail > .full-name").textContent(), onlyRight);
      await page.locator("#back").click();
      assert.equal(await page.locator("#root-picker").inputValue(), first.root);
    }
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (file.endsWith("/ThermalProbeCompleteness.html") && screenshots) {
      await page.setViewportSize({ width: 1440, height: 1100 });
      await page.locator("#argument-comparison").screenshot({ path: resolve(screenshots, "argument-scopes-thermal-desktop.png") });
      await page.setViewportSize({ width: 390, height: 1100 });
      await page.locator("#argument-comparison").screenshot({ path: resolve(screenshots, "argument-scopes-thermal-mobile.png") });
    }
    await page.locator("#argument-comparison-target").selectOption("");
    assert.equal(await page.locator("#argument-comparison-results").textContent(), "");
    assert.equal(await page.locator("#argument-comparison-status").textContent(), "No comparison argument selected.");
    assert.equal(await page.locator("#graph-data").evaluate(node => JSON.stringify(JSON.parse(node.textContent).nodes.map(item => item.review))), before);
  }
  console.log(`Argument-scope browser checks passed: ${pairs} statement pairs, exact shared and exclusive project/boundary inventories, both printed statement forms, self-comparison, contextual navigation and back, neutral labels, no review changes, desktop/mobile layout.`);
}
async function checkStatementReferenceLinks(page, paths) {
  let statements = 0;
  for (const file of paths) {
    await page.goto(pathToFileURL(file).href);
    await page.waitForSelector('html[data-semantic-graph-ready="true"]');
    const report = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
    await page.locator("#inference-view").click();
    for (const root of report.roots) {
      await page.locator("#root-picker").selectOption(root.root);
      const node = report.nodes.find(node => node.name === root.root);
      const scoped = node.localStatementContext;
      const hypotheses = scoped ? scoped.entries.flatMap((entry, index) =>
        !entry.defined && entry.propositionValued ? [String(index)] : []) :
        node.statement.binders.flatMap((binder, index) => binder.hypothesis ? [String(index)] : []);
      const buttonClass = scoped ? "inspect-local-entry" : "inspect-statement-part";
      const targetKey = scoped ? "localEntryTarget" : "part", focusKey = scoped ? "localEntry" : "part";
      assert.deepEqual(await page.locator("#diagram .hypothesis ." + buttonClass).evaluateAll((buttons, key) =>
        buttons.map(button => button.dataset[key]), targetKey), hypotheses);
      for (const part of [...hypotheses, "conclusion"]) {
        const targetAttribute = scoped ? "data-local-entry-target" : "data-part";
        await page.locator(`#diagram .${buttonClass}[${targetAttribute}="${part}"]`).click();
        assert.equal(await page.evaluate(key => document.activeElement.dataset[key], focusKey), part);
        const entry = page.locator(scoped ? `#detail [data-local-entry="${part}"]` : `#detail .statement-part[data-part="${part}"]`);
        assert.equal(await entry.isVisible(), true);
        if (scoped) {
          for (const disclosure of await entry.locator(".local-references").all()) {
            if (!await disclosure.evaluate(node => node.open)) await disclosure.locator("summary").click();
          }
        }
        const local = entry.locator(".part-binders button");
        for (let index = 0; index < await local.count(); index++) {
          const target = await local.nth(index).getAttribute("data-binder");
          await local.nth(index).click();
          assert.equal(await page.evaluate(key => document.activeElement.dataset[key], focusKey), target);
        }
      }
      statements++;
    }
  }
  const module = "PhysicsLogic.Papers.PenziasWilson1965.ForegroundErrors";
  const residualPath = paths.find(file => file.endsWith("/ResidualInference.html"));
  assert.ok(residualPath, "The readout navigation check requires the residual argument page.");
  await page.goto(pathToFileURL(residualPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  await page.locator("#inference-view").click();
  await page.locator("#root-picker").selectOption(module + ".component_box_fits_residual_record_iff");
  await page.locator('#diagram .inspect-statement-part[data-part="3"]').click();
  assert.equal(await page.locator('#detail .statement-part[data-part="3"] h4').textContent(),
    "Binder 4 (hypothesis): totalNonnegative");
  await page.locator('#detail .statement-part[data-part="3"] button[data-binder="0"]').click();
  await page.locator('#detail .statement-part[data-part="0"] button[data-declaration="' + module + '.Readout"]').click();
  assert.equal(await page.locator("#detail > .full-name").textContent(), module + ".Readout");
  assert.equal(await page.locator("#detail .field-link").count(), 7);
  assert.equal(await page.locator("#meaning-view").getAttribute("aria-pressed"), "true");
  await page.locator("#back").click();
  await page.locator("#inference-view").click();
  await page.locator('#diagram .inspect-statement-part[data-part="conclusion"]').click();
  await page.locator('#detail .statement-part[data-part="conclusion"] button[data-declaration="' + module + '.Readout.ComponentErrorsBounded"]').click();
  assert.equal(await page.locator("#detail > .full-name").textContent(), module + ".Readout.ComponentErrorsBounded");
  await page.locator("#back").click();
  await page.locator("#inference-view").click();
  await page.locator('#diagram .inspect-statement-part[data-part="3"]').click();
  const boundary = page.locator('#detail .statement-part[data-part="3"] .part-declarations button[data-boundary="true"]').first();
  const boundaryName = await boundary.getAttribute("data-declaration");
  await boundary.click();
  assert.equal(await page.locator("#detail > .full-name").textContent(), boundaryName);
  assert.match(await page.locator("#detail").textContent(), /External boundary/);
  assert.equal(await page.locator("#detail .review-status").count(), 0);
  await page.locator("#back").click();
  await page.locator("#inference-view").click();
  for (const explicit of [false, true]) {
    await page.locator("#explicit").setChecked(explicit);
    await page.setViewportSize({ width: 390, height: 844 });
    await page.locator('#diagram .inspect-statement-part[data-part="3"]').click();
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (screenshots && !explicit) {
      const part = page.locator('#detail .statement-part[data-part="3"]');
      await part.screenshot({ path: resolve(screenshots, "statement-part-mobile.png") });
      await page.setViewportSize({ width: 1440, height: 1100 });
      await part.screenshot({ path: resolve(screenshots, "statement-part-desktop.png") });
    }
  }
  console.log("Statement reference browser checks passed: " + statements + " selected statements, premise and conclusion links, earlier-binder navigation, seven readout fields, predicate and external-boundary drill-down, exact part references in both printing modes and mobile layout.");
}
async function checkPaperSpecificPages(page, errors) {
  await page.goto(pathToFileURL(path).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  await page.waitForSelector('#diagram path[marker-end]', { state: "attached" });
  assert.equal(await page.locator("#detail > .full-name").textContent(), rootNode.name);
  assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
  assert.ok(await page.locator('#diagram path[marker-end]').count() > 0);
  assert.ok((await page.locator("#scope").textContent()).startsWith(data.roots[0].declarations.length + " project declarations"));
  if (screenshots) await page.screenshot({ path: resolve(screenshots, "semantic-graph-desktop.png") });
  await page.locator('#diagram button[data-declaration="' + prefix + 'Reachable"]').click();
  assert.equal(await page.locator("#detail > .full-name").textContent(), prefix + "Reachable");
  assert.match(await page.locator("#detail").textContent(), /SignalFrom/);
  await page.locator("#back").click();
  assert.equal(await page.locator("#detail > .full-name").textContent(), rootNode.name);
  await page.locator("#inference-view").click();
  assert.equal(await page.locator("#diagram .hypothesis").count(), 2);
  assert.equal(await page.locator("#detail table tr").count(), 6);
  assert.match(await page.locator("#diagram .hypothesis").first().textContent(), /normalizationPositive/);
  assert.match(await page.locator("#diagram .conclusion").textContent(), /Reachable/);
  await page.locator("#explicit").check();
  assert.equal(await page.locator("#detail > pre").first().textContent(), rootNode.explicitType);
  const proofSection = page.locator("#detail details").filter({ hasText: "Proof references (" });
  await proofSection.locator("summary").click();
  assert.ok(await proofSection.locator("[data-declaration]").count() > 0);
  await page.locator("#inventory > summary").click();
  await page.locator("#search").fill("Real.sqrt");
  await page.locator('#inventory-list button[data-declaration="Real.sqrt"]').click();
  assert.match(await page.locator("#detail .notice").textContent(), /External boundary/);
  assert.equal(await page.locator("#detail .review-status").count(), 0);
  await page.locator("#home").click();
  await page.locator("#explicit").uncheck();
  await page.setViewportSize({ width: 390, height: 844 });
  await page.evaluate(() => new Promise(resolve => requestAnimationFrame(resolve)));
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
  assert.equal(await page.locator("#diagram .hypothesis").count(), 2);
  if (screenshots) await page.screenshot({ path: resolve(screenshots, "semantic-graph-mobile.png") });
  await page.locator("#meaning-view").click();
  assert.equal(await page.locator("#meaning-view").getAttribute("aria-pressed"), "true");
  assert.equal(await page.locator("#root-picker option").count(), 16);
  assert.equal(await page.locator("#exercise-list > section").count(), 8);
  await page.locator("#exercises > summary").click();
  const boundary = page.locator('#exercise-list > section[data-exercise="zero-emission"]');
  assert.equal(await boundary.locator("details").getAttribute("open"), null);
  const alternative = "RadiationSemanticChallenges.BoundaryEmissionAllowed";
  await boundary.locator('[data-declaration="' + alternative + '"]').click();
  assert.equal(await page.evaluate(() => document.activeElement.id), "diagram");
  assert.ok(Math.abs(await page.locator("#diagram").evaluate(node => node.getBoundingClientRect().top)) < 2);
  assert.equal(await page.locator("#detail > .full-name").textContent(), alternative);
  assert.equal(await page.locator("#detail > pre").nth(1).textContent(), data.nodes.find(node => node.name === alternative).body);
  assert.equal(await page.locator("#argument-kind").isVisible(), true);
  assert.equal(await page.locator("#argument-kind a").getAttribute("href"), "#exercises");
  assert.ok((await page.locator('#detail > a').getAttribute("href")).endsWith("tests/semantic_review/RadiationSemanticChallenges.lean"));
  await page.locator("#back").click();
  assert.equal(await page.locator("#detail > .full-name").textContent(), rootNode.name);
  assert.equal(await page.locator("#argument-kind").isVisible(), false);
  for (const exercise of data.reviewExercises) {
    const section = page.locator('#exercise-list > section[data-exercise="' + exercise.id + '"]');
    await section.locator("details > summary").click();
    for (const [index, name] of exercise.roots.entries()) {
      const node = data.nodes.find(node => node.name === name);
      assert.equal(await section.locator("details > pre").nth(index).textContent(), node.type);
      await section.locator('[data-root="' + name + '"]').click();
      assert.equal(await page.locator("#detail > .full-name").textContent(), name);
      assert.equal(await page.locator("#root-picker").inputValue(), name);
      assert.equal(await section.locator("details").getAttribute("open"), "");
      assert.match(await page.locator("#argument-kind").textContent(), /selection order does not classify/);
      await page.locator("#explicit").check();
      assert.equal(await section.locator("details > pre").nth(index).textContent(), node.explicitType);
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      await page.locator("#explicit").uncheck();
    }
  }
  await page.locator("#home").click();
  assert.equal(await page.locator("#root-picker").inputValue(), data.primaryRoot);
  assert.equal(await page.locator("#argument-kind").isVisible(), false);
  if (screenshots) {
    await page.setViewportSize({ width: 1440, height: 1100 });
    await page.locator("#exercises").screenshot({ path: resolve(screenshots, "semantic-review-exercises-desktop.png") });
    await page.setViewportSize({ width: 390, height: 844 });
    await page.locator("#exercises").screenshot({ path: resolve(screenshots, "semantic-review-exercises-mobile.png") });
  }
  assert.deepEqual(errors, []);
  await page.locator("#root-picker").selectOption(prefix +
    "entropy_rescaling_places_the_selected_closed_region_in_one_common_past");
  await page.locator("#inference-view").click();
  assert.deepEqual(await page.locator("#diagram .hypothesis > strong").allTextContents(),
    ["normalizationPositive", "receptionPositive", "radiusPositive", "entropyPositive", "inside"]);
  assert.match(await page.locator("#diagram .conclusion").textContent(), /CommonPastFor/);
  assert.match(await page.locator("#diagram .conclusion").textContent(), /originalRadius \/ entropyScale/);
  await page.locator("#meaning-view").click();
  for (const name of ["CommonPastFor", "SignalBetween", "CausalOn"]) {
    await page.locator("#search").fill(prefix + name);
    await page.locator('#inventory-list button[data-declaration="' + prefix + name + '"]').click();
    const expected = data.nodes.find(node => node.name === prefix + name);
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      for (const explicit of [false, true]) {
        await page.locator("#explicit").setChecked(explicit);
        assert.equal(await page.locator("#detail > pre").nth(1).textContent(),
          explicit ? expected.explicitBody : expected.body);
        assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
        assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      }
      await page.locator("#explicit").uncheck();
      if (screenshots && name === "CommonPastFor" && [1440, 390].includes(width)) {
        await page.locator("#detail").screenshot({ path: resolve(screenshots,
          width === 1440 ? "common-past-definition-desktop.png" : "common-past-definition-mobile.png") });
      }
    }
  }
  assert.deepEqual(errors, []);
  for (const name of [prefix + "the_radiation_hubble_length_equals_its_particle_horizon",
    prefix + "the_incoming_null_ray_has_distinct_local_and_proper_distance_rates",
    prefix + "an_explicit_incoming_null_ray_is_causal_and_arrives",
    "RadiationSemanticChallenges.an_initially_receding_light_ray_outside_the_hubble_sphere_still_arrives"]) {
    const expected = data.nodes.find(node => node.name === name);
    await page.locator("#root-picker").selectOption(name);
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      for (const explicit of [false, true]) {
        await page.locator("#explicit").setChecked(explicit);
        assert.equal(await page.locator("#detail > pre").first().textContent(),
          explicit ? expected.explicitType : expected.type);
        assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
        assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      }
      await page.locator("#explicit").uncheck();
      if (name.endsWith("the_incoming_null_ray_has_distinct_local_and_proper_distance_rates")) {
        assert.deepEqual(expected.statement.binders.filter(b => b.hypothesis).map(b => b.name),
          ["normalizationPositive", "timePositive", "later"]);
        assert.match(expected.type, /HasDerivAt/);
        assert.match(expected.type, /deriv/);
        if (screenshots && width === 1440) await page.locator("#detail").screenshot({
          path: resolve(screenshots, "radiation-local-and-proper-rates-desktop.png") });
      }
      if (name.endsWith("an_initially_receding_light_ray_outside_the_hubble_sphere_still_arrives")) {
        assert.deepEqual(expected.localStatementContext.entries.map(entry => entry.name), ["position", "distance"]);
        assert.match(expected.type, /HasDerivAt distance 2 1/);
        assert.match(expected.type, /Reachable 1 1 6/);
        if (screenshots && width === 390) await page.locator("#detail").screenshot({
          path: resolve(screenshots, "radiation-receding-ray-mobile.png") });
      }
    }
  }
  assert.match(await page.locator("footer").textContent(), /not observational claims/);
  console.log("Radiation browser checks passed: sixteen exact statements, eight exercises, actual curves, shared nonempty common past, strict width and worldline boundaries, entropy-rescaled region, derived Hubble length, unit local light speed versus proper-distance recession, explicit initially receding but arriving ray, local trajectory and distance values, pending review and desktop/mobile layouts.");

  const forecastPath = resolve(root, "docs/review/UniformForecast.html");
  const forecastSource = await readFile(forecastPath, "utf8");
  const forecast = JSON.parse(forecastSource.split('<script type="application/json" id="graph-data">')[1].split("</script>")[0]);
  await page.setViewportSize({ width: 1440, height: 1100 });
  await page.goto(pathToFileURL(forecastPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  assert.equal(await page.locator("#root-picker option").count(), 8);
  assert.equal(await page.locator("#exercise-list > section").count(), 5);
  assert.equal(await page.locator("#detail > .full-name").textContent(), forecast.primaryRoot);
  assert.match(await page.locator("header").textContent(), /not Lorenz's bounded nonperiodic flow/);
  assert.equal(await page.locator("header > a").getAttribute("href"), "../papers/Lorenz1963.html");
  const uniform = "PhysicsLogic.Paradigm.Dynamics.FiniteInformation.UniformForecastAt";
  await page.locator("#exercises > summary").click();
  await page.locator('#exercise-list > section[data-exercise="empty-information"] [data-declaration="' + uniform + '"]').click();
  assert.equal(await page.locator("#detail > .full-name").textContent(), uniform);
  assert.equal(await page.locator("#detail > pre").nth(1).textContent(), forecast.nodes.find(node => node.name === uniform).body);
  assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
  assert.ok((await page.locator('#detail > a').getAttribute("href")).endsWith("PhysicsLogic/Paradigm/Dynamics.lean"));
  await page.locator("#back").click();
  assert.equal(await page.locator("#detail > .full-name").textContent(), forecast.primaryRoot);
  if (screenshots) await page.screenshot({ path: resolve(screenshots, "uniform-forecast-desktop.png") });
  await page.locator("#inference-view").click();
  await page.locator("#inventory > summary").click();
  const obstruction = "PhysicsLogic.Framework.UniformPointForecast.separated_compatible_outcomes_exclude_uniform_forecasting";
  await page.locator("#search").fill(obstruction);
  await page.locator('#inventory-list button[data-declaration="' + obstruction + '"]').click();
  assert.equal(await page.locator("#diagram .hypothesis").count(), 3);
  assert.match(await page.locator("#diagram").textContent(), /firstPossible/);
  assert.match(await page.locator("#diagram").textContent(), /secondPossible/);
  assert.match(await page.locator("#diagram").textContent(), /separated/);
  await page.locator("#explicit").check();
  assert.equal(await page.locator("#detail > pre").first().textContent(), forecast.nodes.find(node => node.name === obstruction).explicitType);
  await page.locator("#explicit").uncheck();
  await page.locator("#home").click();
  await page.setViewportSize({ width: 390, height: 844 });
  for (const exercise of forecast.reviewExercises) {
    const section = page.locator('#exercise-list > section[data-exercise="' + exercise.id + '"]');
    await section.locator("details > summary").click();
    for (const [index, name] of exercise.roots.entries()) {
      const node = forecast.nodes.find(item => item.name === name);
      assert.equal(await section.locator("details > pre").nth(index).textContent(), node.type);
      await section.locator('[data-root="' + name + '"]').click();
      assert.equal(await page.locator("#detail > .full-name").textContent(), name);
      const source = name.startsWith("PhysicsLogic.Paradigm.Dynamics.")
        ? "PhysicsLogic/Paradigm/Dynamics.lean" : "tests/consumer/PhysicsLogicConsumer/ClassicalDynamics.lean";
      assert.ok((await page.locator('#detail > a').getAttribute("href")).endsWith(source));
      assert.match(await page.locator("#argument-kind").textContent(), /selection order does not classify/);
      for (const explicit of [false, true]) {
        await page.locator("#explicit").setChecked(explicit);
        assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
      }
      await page.locator("#explicit").uncheck();
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      if (screenshots && name.endsWith("unique_threshold_evolution_does_not_supply_continuous_dependence"))
        await page.locator("#detail").screenshot({ path: resolve(screenshots, "determinism-discontinuity-mobile.png") });
      if (name.endsWith("total_deterministic_evolution_iff_unique_successors")) {
        assert.match(node.type, /↔/);
        await page.setViewportSize({ width: 1440, height: 1100 });
        if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "determinism-readback-desktop.png") });
        await page.setViewportSize({ width: 390, height: 844 });
      }
    }
  }
  if (screenshots) await page.screenshot({ path: resolve(screenshots, "uniform-forecast-mobile.png") });
  assert.deepEqual(errors, []);
  console.log("Uniform forecast browser checks passed: actual dynamics and information definitions, three joint obstruction hypotheses, eight selected results, five exercises, exact unique-successor readback, discontinuity versus fixed-time continuity and long-time sensitivity, diagnostic scope, pending review, source ownership and mobile layout.");

  const densityPath = resolve(root, "docs/review/DensityVariational.html");
  const densitySource = await readFile(densityPath, "utf8");
  const density = JSON.parse(densitySource.split('<script type="application/json" id="graph-data">')[1].split("</script>")[0]);
  await page.setViewportSize({ width: 1440, height: 1100 });
  await page.goto(pathToFileURL(densityPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  assert.equal(await page.locator("#root-picker option").count(), 16);
  assert.equal(await page.locator("#exercise-list > section").count(), 8);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not a counterexample for strictly positive continuum densities/);
  assert.equal(await page.getByRole("link", { name: "Definition-only Lean contracts" }).getAttribute("href"),
    "../../tests/semantic_review/CheckDensityDefinitions.lean");
  await page.locator("#inventory > summary").click();
  const densityModel = "PhysicsLogic.Framework.GroundDensityModel";
  await page.locator("#search").fill(densityModel);
  await page.locator('#inventory-list button[data-declaration="' + densityModel + '"]').click();
  assert.equal(await page.locator("#detail .field-link").count(), 11);
  const field = page.locator('#detail .field-link[data-declaration="' + densityModel + '.admissibleDensityAt"]');
  await field.click();
  assert.equal(await page.locator("#detail > .full-name").textContent(), densityModel + ".admissibleDensityAt");
  await page.locator("#back").click();
  assert.equal(await page.locator("#detail .field-link").count(), 11);
  await page.locator("#home").click();
  await page.locator("#exercises > summary").click();
  for (const exercise of density.reviewExercises) {
    const section = page.locator('#exercise-list > section[data-exercise="' + exercise.id + '"]');
    await section.locator("details > summary").click();
    for (const [index, name] of exercise.roots.entries()) {
      const node = density.nodes.find(item => item.name === name);
      assert.equal(await section.locator("details > pre").nth(index).textContent(), node.type);
      await section.locator('[data-root="' + name + '"]').click();
      assert.equal(await page.locator("#detail > .full-name").textContent(), name);
      assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
      assert.match(await page.locator("#argument-kind").textContent(), /selection order does not classify/);
      const expectedSource = name.startsWith("PhysicsLogic.Framework.")
        ? "PhysicsLogic/Framework/DensityFunctional.lean"
        : "tests/consumer/PhysicsLogicConsumer/CondensedMatter/DensityVariational.lean";
      assert.ok((await page.locator('#detail > a').getAttribute("href")).endsWith(expectedSource));
      if (exercise.id === "primitive-readback") {
        await page.locator("#inference-view").click();
        assert.equal(await page.locator("#diagram .hypothesis").count(), 0);
        assert.equal(await page.locator("#detail table tr").count(), 3);
        assert.match(await page.locator("#diagram .conclusion").textContent(), /↔/);
        if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "density-readback-desktop.png") });
      }
      if (exercise.id === "global-phase-uniqueness") {
        await page.setViewportSize({ width: 1440, height: 1100 });
        await page.locator("#inference-view").click();
        assert.equal(await page.locator("#diagram .hypothesis").count(), index === 0 ? 1 : 0);
        assert.match(await page.locator("#diagram .conclusion").textContent(), /GlobalPhaseEquivalent/);
        if (index === 0) assert.match(await page.locator("#diagram .conclusion").textContent(), /↔/);
        else assert.match(await page.locator("#diagram .conclusion").textContent(), /uniformWave ≠ globallyNegatedWave/);
        if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, `density-phase-${index}-desktop.png`) });
      }
      if (name.endsWith("self_density_completeness_iff_inhabited_selected_domain")) {
        assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
        assert.match(node.type, /∃ density/);
        assert.match(node.type, /model.particleNumber = particleNumber/);
        assert.doesNotMatch(node.type, /groundStateAt|TotalEnergy|VariationalCalculation/);
        await page.setViewportSize({ width: 1440, height: 1100 });
        if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "density-self-coverage-desktop.png") });
      }
      if (name.endsWith("a_strictly_positive_density_realizes_the_functional_error")) {
        assert.match(node.type, /coupling \/ 36/);
        assert.match(node.type, /NormalizedAt/);
        assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      }
      if (name.endsWith("candidate_functional_completeness_iff_zero_penalty")) {
        assert.match(node.type, /↔\s+coupling = 0/);
        assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      }
      if (name.endsWith("an_exact_ground_minimum_and_self_coverage_do_not_certify_the_functional")) {
        assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["positive"]);
        for (const fragment of ["NonvacuousGroundDensityVariationalAt", "CompleteAt", "IncompleteAt"])
          assert.ok(node.type.includes(fragment));
      }
      if (name.endsWith("the_selected_route_rejects_a_nonzero_functional_penalty")) {
        assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["nonzero"]);
        assert.match(node.type, /¬context.EstablishedGroundDensityVariationalAt/);
      }
      await page.locator("#explicit").check();
      assert.equal(await section.locator("details > pre").nth(index).textContent(), node.explicitType);
      await page.locator("#explicit").uncheck();
      await page.setViewportSize({ width: 390, height: 844 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      assert.ok(await page.locator("#detail > .muted").evaluateAll(nodes =>
        nodes.every(node => node.scrollWidth <= node.clientWidth)));
      if (exercise.id === "global-phase-uniqueness" && index === 1 && screenshots)
        await page.locator("#detail").screenshot({ path: resolve(screenshots, "density-global-phase-mobile.png") });
      if (name.endsWith("an_exact_ground_minimum_and_self_coverage_do_not_certify_the_functional")) {
        await page.setViewportSize({ width: 320, height: 844 });
        assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
        if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "density-functional-error-mobile.png") });
      }
    }
  }
  if (screenshots) {
    await page.locator("#detail > .muted").first().scrollIntoViewIfNeeded();
    await page.screenshot({ path: resolve(screenshots, "density-potential-mobile.png") });
  }
  assert.deepEqual(errors, []);
  console.log("Density review browser checks passed: all eleven model fields, parametric read-back, sixteen selected results, global-phase orbit and distinct-vector control, local potential controls, reference-relative completeness versus self-coverage, actual positive-density functional error despite the same minimum, exact selected-model protection, source scope, pending review and mobile layout.");
  const residualPath = resolve(root, "docs/review/ResidualInference.html");
  const residualSource = await readFile(residualPath, "utf8");
  const residual = JSON.parse(residualSource.split('<script type="application/json" id="graph-data">')[1].split("</script>")[0]);
  await page.setViewportSize({ width: 1440, height: 1100 });
  await page.goto(pathToFileURL(residualPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  assert.equal(await page.locator("#root-picker option").count(), 13);
  assert.equal(await page.locator("#exercise-list > section").count(), 6);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not a sampling distribution or a confidence level/);
  assert.match(await page.locator("header").textContent(), /additional bound on other contributions is a diagnostic assumption/);
  assert.match(await page.locator("header").textContent(), /not new observations or revised historical error bars/);
  await page.locator("#inference-view").click();
  assert.equal(await page.locator("#diagram .hypothesis").count(), 2);
  assert.equal(await page.locator("#detail table tr").count(), 5);
  await page.locator("#inventory > summary").click();
  const recordContext = "PhysicsLogic.Philosophy.Measurement.RecordAccessContext";
  await page.locator("#search").fill(recordContext);
  await page.locator('#inventory-list button[data-declaration="' + recordContext + '"]').click();
  assert.equal(await page.locator("#detail .field-link").count(), 3);
  await page.locator("#home").click();
  await page.locator("#exercises > summary").click();
  for (const exercise of residual.reviewExercises) {
    const section = page.locator('#exercise-list > section[data-exercise="' + exercise.id + '"]');
    await section.locator("details > summary").click();
    for (const [index, name] of exercise.roots.entries()) {
      const node = residual.nodes.find(item => item.name === name);
      assert.equal(await section.locator("details > pre").nth(index).textContent(), node.type);
      await section.locator('[data-root="' + name + '"]').click();
      assert.equal(await page.locator("#detail > .full-name").textContent(), name);
      assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
      assert.match(await page.locator("#argument-kind").textContent(), /selection order does not classify/);
      const sourcePath = node.module === "ResidualInferenceChallenges"
        ? "tests/semantic_review/ResidualInferenceChallenges.lean" : "PhysicsLogic/Papers/PenziasWilson1965.lean";
      assert.ok((await page.locator("#detail > a").getAttribute("href")).endsWith(sourcePath));
      if (exercise.id === "interval-specification") {
        assert.equal(await page.locator("#diagram .hypothesis").count(), 0);
        assert.equal(await page.locator("#detail table tr").count(), 4);
        assert.match(await page.locator("#diagram .conclusion").textContent(), /↔/);
      }
      if (exercise.id === "origin-bound" && index === 0) {
        assert.equal(await page.locator("#diagram .hypothesis").count(), 3);
        assert.equal(await page.locator("#detail table tr").count(), 7);
        await page.setViewportSize({ width: 1440, height: 1100 });
        if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "residual-origin-desktop.png") });
      }
      if (exercise.id === "component-compatibility" && index === 0) {
        assert.equal(await page.locator("#diagram .hypothesis").count(), 3);
        assert.equal(await page.locator("#detail table tr").count(), 7);
        assert.match(await page.locator("#diagram .conclusion").textContent(), /\|readout.centralSubtraction - center\|/);
        await page.setViewportSize({ width: 1440, height: 1100 });
        if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "component-budget-desktop.png") });
      }
      if (exercise.id === "component-compatibility" && index === 1) {
        assert.equal(await page.locator("#diagram .hypothesis").count(), 0);
        assert.equal(await page.locator("#detail table tr").count(), 2);
        assert.match(await page.locator("#diagram .conclusion").textContent(), /21 \/ 20/);
        await page.setViewportSize({ width: 390, height: 844 });
        if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "component-budget-mobile.png") });
      }
      if (exercise.id === "component-compatibility" && index === 2) {
        assert.equal(await page.locator("#diagram .hypothesis").count(), 1);
        assert.equal(await page.locator("#detail table tr").count(), 3);
      }
      if (exercise.id === "spectral-exclusion" && index === 0) {
        assert.equal(await page.locator("#diagram .hypothesis").count(), 3);
        assert.equal(await page.locator("#detail table tr").count(), 6);
        assert.match(await page.locator("#diagram .conclusion").textContent(), /AccountsForWholeResidual/);
        await page.setViewportSize({ width: 1440, height: 1100 });
        if (screenshots) await page.locator("#diagram").screenshot({ path: resolve(screenshots, "spectral-exclusion-desktop.png") });
      }
      if (exercise.id === "spectral-exclusion" && index === 2) {
        assert.equal(await page.locator("#diagram .hypothesis").count(), 0);
        assert.match(await page.locator("#detail > pre").first().textContent(), /partialSpectrum.highFrequencyKelvin </);
        await page.setViewportSize({ width: 390, height: 844 });
        if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "spectral-partial-mobile.png") });
      }
      await page.locator("#explicit").check();
      assert.equal(await section.locator("details > pre").nth(index).textContent(), node.explicitType);
      await page.locator("#explicit").uncheck();
      await page.setViewportSize({ width: 390, height: 844 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      assert.ok(await page.locator("#detail > .muted").evaluateAll(nodes =>
        nodes.every(node => node.scrollWidth <= node.clientWidth)));
    }
  }
  if (screenshots) {
    await page.locator("#detail > .muted").first().scrollIntoViewIfNeeded();
    await page.screenshot({ path: resolve(screenshots, "residual-origin-mobile.png") });
  }
  assert.deepEqual(errors, []);
  console.log("Residual inference browser checks passed: actual record fields, explicit interval characterization, positive versus exact values, component-to-record compatibility, sharp recentering budget, three joint origin premises, strict uncertainty boundary, source scope and mobile layout.");
  const quotientPath = resolve(root, "docs/review/HKGroundStateQuotient.html");
  await page.setViewportSize({ width: 1440, height: 1100 });
  await page.goto(pathToFileURL(quotientPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const quotient = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  assert.equal(await page.locator("#root-picker option").count(), 8);
  assert.equal(await page.locator("#exercise-list > section").count(), 4);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not a construction of continuum Coulomb wavefunctions/);
  await page.locator("#inference-view").click();
  assert.equal(await page.locator("#diagram .hypothesis").count(), 8);
  if (screenshots) await page.locator("#diagram").screenshot({ path: resolve(screenshots, "hk-quotient-premises-desktop.png") });
  for (const selected of quotient.roots) {
    const node = quotient.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    assert.equal(await page.locator("#diagram .hypothesis").count(), node.statement.binders.filter(item => item.hypothesis).length);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    await page.setViewportSize({ width: 390, height: 844 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (selected.root.endsWith("site_probabilities_do_not_determine_the_physical_class") && screenshots)
      await page.locator("#detail").screenshot({ path: resolve(screenshots, "hk-quotient-phase-control-mobile.png") });
  }
  await page.setViewportSize({ width: 1440, height: 1100 });
  await page.locator("#root-picker").selectOption(quotient.primaryRoot);
  await page.locator("#meaning-view").click();
  await page.locator("#inventory > summary").click();
  const adapter = "PhysicsLogic.Papers.HohenbergKohn1964.GroundStateQuotient.onClasses";
  await page.locator("#search").fill(adapter);
  await page.locator('#inventory-list button[data-declaration="' + adapter + '"]').click();
  assert.match(await page.locator("#detail").textContent(), /Quotient.lift/);
  assert.match(await page.locator("#detail").textContent(), /testedOnActualPhysicalSystems/);
  if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "hk-quotient-adapter-desktop.png") });
  console.log("HK quotient browser checks passed: eight joint source hypotheses, eight selected statements, explicit relation, complete adapter body, phase controls, pending review and mobile layout.");
  const comparisonPath = resolve(root, "docs/review/HKExactDetermination.html");
  await page.goto(pathToFileURL(comparisonPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const comparison = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const core = "PhysicsLogic.Papers.HohenbergKohn1964.GroundStateComparison";
  const full = "PhysicsLogic.Papers.HohenbergKohn1964.DensityFunctionalFramework";
  assert.equal(await page.locator("#root-picker option").count(), 4);
  assert.equal(await page.locator("#exercise-list > section").count(), 2);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not the whole HK paper or a continuum Hamiltonian construction/);
  await page.locator("#inference-view").click();
  assert.equal(await page.locator("#diagram .hypothesis").count(), 9);
  if (screenshots) await page.locator("#diagram").screenshot({ path: resolve(screenshots, "hk-comparison-premises-desktop.png") });
  for (const selected of comparison.roots) {
    const node = comparison.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    if (selected.root.startsWith(core + ".")) assert.ok(!selected.declarations.includes(full));
    else assert.ok(selected.declarations.includes(full));
    await page.locator("#explicit").uncheck();
    await page.setViewportSize({ width: 390, height: 844 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
  }
  await page.locator("#root-picker").selectOption(comparison.primaryRoot);
  await page.locator("#meaning-view").click();
  await page.locator("#inventory > summary").click();
  await page.locator("#search").fill(core);
  await page.locator('#inventory-list button[data-declaration="' + core + '"]').click();
  assert.equal(await page.locator("#detail .field-link").count(), 10);
  assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)), [
    "densityOf", "particleNumber", "groundEnergy", "kineticEnergy", "coulombRepulsionEnergy",
    "potentialEnergy", "potentialDifferenceIntegral", "groundStateFor", "nondegenerateGroundStateFor",
    "potentialsDifferOnlyByConstant",
  ].map(name => core + "." + name));
  assert.doesNotMatch(await page.locator("#detail").textContent(), /gradientSeriesAt|partialSummationValue|predictsAtomicShellOscillations/);
  if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "hk-comparison-fields-mobile.png") });
  await page.setViewportSize({ width: 1440, height: 1100 });
  console.log("HK exact comparison browser checks passed: ten complete physical fields, nine joint hypotheses, four selected statements, unchanged full-model bridge, exact types, pending review and mobile layout.");
  const bellPath = resolve(root, "docs/review/BellCommonProbability.html");
  await page.goto(pathToFileURL(bellPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const bell = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const probability = "PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw";
  assert.equal(await page.locator("#root-picker option").count(), 42);
  assert.equal(await page.locator("#exercise-list > section").count(), 9);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not CHSH/);
  assert.match(await page.locator("p").filter({ hasText: "Original source:" }).textContent(), /not models attributed to Bell/);
  await page.locator("#inference-view").click();
  if (screenshots) await page.locator("#diagram").screenshot({ path: resolve(screenshots, "bell-common-law-inference-desktop.png") });
  for (const selected of bell.roots) {
    const node = bell.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    await page.setViewportSize({ width: 390, height: 844 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (screenshots && selected.root.endsWith("no_single_null_set_works_for_all_settings"))
      await page.locator("#detail").screenshot({ path: resolve(screenshots, "bell-null-set-order-mobile.png") });
  }
  await page.locator("#root-picker").selectOption(probability + ".common_law_exists_iff_explicit_local_spin_readouts");
  await page.locator("#meaning-view").click();
  await page.locator("#inventory > summary").click();
  await page.locator("#search").fill(probability);
  await page.locator('#inventory-list button[data-declaration="' + probability + '"]').click();
  assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)),
    ["distribution", "responses"].map(name => probability + "." + name));
  await page.setViewportSize({ width: 1440, height: 1100 });
  const mainMeaning = bell.roots.find(item => item.root === bell.primaryRoot).declarations;
  assert.ok(!mainMeaning.includes("PhysicsLogic.Papers.Bell1964.CorrelationOrder"));
  const encodingBridge = bell.roots.find(item => item.root.endsWith("singleSpinOutcomeValue_preserves_generic_encoding"));
  assert.ok(encodingBridge.declarations.includes("PhysicsLogic.Papers.Bell1964.CorrelationOrder"));
  assert.deepEqual(bell.roots.filter(selected => selected.declarations.includes("PhysicsLogic.Papers.Bell1964.CorrelationOrder"))
    .map(selected => selected.root), [
      ...["deterministic_correlation_supplement_iff_source_conditions", "no_distant_setting_influence_iff_local_response_dependence",
        "deterministic_supplement_without_distant_influence_is_local", "reproducing_completion_requires_distant_influence",
        "reproducing_completion_requires_instantaneous_influence", "reproducing_completion_is_not_lorentz_invariant",
        "singleSpinOutcomeValue_preserves_generic_encoding"].map(name => "PhysicsLogic.Papers.Bell1964.BellFramework." + name),
      probability + ".integral_average_laws",
      "PhysicsLogic.Papers.Bell1964.SemanticContext.common_probability_law_certifies_exact_source_route",
      "PhysicsLogic.Papers.Bell1964.SemanticContext.common_probability_law_certifies_physical_source_route",
      "BellProbabilityChallenges.interval_integral_realizes_the_original_average_argument",
    ]);
  console.log("Bell probability browser checks passed: common measure and local responses, 42 exact statements, nine exercises, direct spin values with a checked generic-encoding bridge, explicitly scoped broader source adapters, null-set and setting-dependent-law controls, actual singlet, pending review and mobile layout.");
  const orderedPath = resolve(root, "docs/review/OrderedMagneticLimits.html");
  await page.goto(pathToFileURL(orderedPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const ordered = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const family = "PhysicsLogic.Paradigm.OrderedLimits.ObservableLimitFamily";
  const fullMagneticModel = "PhysicsLogic.Papers.MerminWagner1966.Model";
  assert.equal(await page.locator("#root-picker option").count(), 21);
  assert.equal(await page.locator("#exercise-list > section").count(), 12);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not a short-range Heisenberg model/);
  assert.ok(!ordered.roots.find(item => item.root === ordered.primaryRoot).declarations.includes(fullMagneticModel));
  assert.ok(ordered.roots.find(item => item.root.endsWith("source_selected_magnetic_limit_does_not_certify_reversed_order"))
    .declarations.includes(fullMagneticModel));
  for (const selected of ordered.roots) {
    const node = ordered.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    await page.setViewportSize({ width: 390, height: 844 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (selected.root.endsWith("volume_then_field_limit_iff_explicit_cutoffs")) {
      assert.match(await page.locator("#detail > pre").first().textContent(), /epsilon/);
      assert.match(await page.locator("#detail > pre").first().textContent(), /delta/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "ordered-cutoffs-mobile.png") });
    }
    if (selected.root.endsWith("source_gibbs_energy_coordinates_reconstruct_the_hamiltonian") ||
        selected.root.endsWith("source_gibbs_thermal_average_is_the_fixed_coordinate_trace")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["gibbs"]);
      assert.match(node.type, /energyBasisAt channel field/);
      assert.ok(selected.declarations.includes("PhysicsLogic.Papers.MerminWagner1966.SourceGibbsThermalStateAt"));
    }
    if (selected.root.endsWith("complete_gibbs_states_do_not_force_different_fields_to_commute")) {
      assert.equal(node.statement.binders.length, 0);
      assert.match(node.type, /hamiltonian 7 \* hamiltonian \(-7\) ≠/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "mermin-noncommuting-gibbs-desktop.png") });
    }
    if (selected.root.endsWith("ignoring_eigenvectors_changes_the_thermal_expectation")) {
      assert.deepEqual(node.localStatementContext.entries.map(e => e.name), ["observable"]);
      assert.match(node.localStatementContext.entries[0].value, /!!\[1, 0; 0, -1\]/);
      assert.match(node.type, /7 \/ 25/);
      assert.match(node.type, /≠/);
      await page.setViewportSize({ width: 320, height: 844 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "mermin-eigenvector-expectation-mobile.png") });
    }
    if (selected.root.endsWith("the_hamiltonian_has_zero_source_spectral_seminorm")) {
      assert.match(node.type, /SourceBogoliubovSpectralInnerProductAt/);
      assert.match(node.type, /hamiltonian 7 0 1 ≠ 0/);
    }
    if (selected.root.endsWith("source_spin_ladders_are_mutual_adjoints")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["algebra", "member"]);
      assert.match(node.type, /conjTranspose/);
      assert.ok(selected.declarations.includes("PhysicsLogic.Papers.MerminWagner1966.SourceFiniteSpinAlgebraAt"));
    }
    if (selected.root.endsWith("source_gibbs_average_of_hermitian_observable_is_real")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["gibbs", "hermitian"]);
      assert.match(node.type, /IsHermitian/);
    }
    if (selected.root.endsWith("nonunitary_spin_algebra_is_rejected_despite_a_valid_gibbs_state")) {
      assert.equal(node.statement.binders.length, 0);
      assert.match(node.type, /SourceGibbsThermalStateAt/);
      assert.match(node.type, /¬SourceFiniteSpinAlgebraAt/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "mermin-nonunitary-spin-desktop.png") });
    }
    if (selected.root.endsWith("the_skew_x_component_has_a_nonreal_normalized_state_expectation")) {
      assert.deepEqual(node.localStatementContext.entries.map(e => e.name), ["state"]);
      assert.match(node.localStatementContext.entries[0].value, /4 \* Complex.I \/ 5/);
      assert.match(node.type, /9 \* Complex.I \/ 25/);
      assert.match(node.type, /normSq/);
      await page.setViewportSize({ width: 320, height: 844 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "mermin-nonreal-spin-mobile.png") });
    }
  }
  await page.setViewportSize({ width: 1440, height: 1100 });
  await page.locator("#root-picker").selectOption(ordered.primaryRoot);
  await page.locator("#meaning-view").click();
  await page.locator("#inventory > summary").click();
  await page.locator("#search").fill(family);
  await page.locator('#inventory-list button[data-declaration="' + family + '"]').click();
  assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)),
    ["valueAt", "firstApproach", "secondApproach"].map(name => family + "." + name));
  if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "ordered-family-desktop.png") });
  await page.locator("#root-picker").selectOption("PhysicsLogic.Papers.MerminWagner1966.source_spin_ladders_are_mutual_adjoints");
  const spinContract = "PhysicsLogic.Papers.MerminWagner1966.SourceFiniteSpinAlgebraAt";
  await page.locator("#search").fill(spinContract);
  await page.locator('#inventory-list button[data-declaration="' + spinContract + '"]').click();
  assert.match(await page.locator("#detail").textContent(), /IsHermitian/);
  if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "mermin-spin-contract-desktop.png") });
  console.log("Ordered limit browser checks passed: three complete family fields, twenty-one statements, twelve exercises, both explicit cutoff orders, normalized response and uniformity/endpoint/nontriviality controls, full source adapter, field-dependent complete energy bases, Hamiltonian and thermal-trace reconstruction, noncommuting Gibbs states, transformed expectation and spectral seminorm, Cartesian Hermiticity, mutual ladder adjoints and real Gibbs averages, admitted spin-half and rejected nonunitary controls, normalized nonreal expectation, pending review and mobile layout.");
  const measurementPath = resolve(root, "docs/review/CalibratedMeasurementRecords.html");
  await page.goto(pathToFileURL(measurementPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const measurement = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const processName = "PhysicsLogic.Framework.CoherentRecordMeasurement.Process";
  assert.equal(await page.locator("#root-picker option").count(), 10);
  assert.equal(await page.locator("#exercise-list > section").count(), 4);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not arbitrary-state cloning/);
  for (const selected of measurement.roots) {
    const node = measurement.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    await page.setViewportSize({ width: 390, height: 844 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (selected.root.endsWith("correlation_record_determination_iff_single_support")) {
      assert.match(await page.locator("#detail > pre").first().textContent(), /alternative/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "measurement-record-readback-mobile.png") });
    }
  }
  await page.setViewportSize({ width: 1440, height: 1100 });
  await page.locator("#root-picker").selectOption(measurement.primaryRoot);
  await page.locator("#meaning-view").click();
  await page.locator("#inventory > summary").click();
  await page.locator("#search").fill(processName);
  await page.locator('#inventory-list button[data-declaration="' + processName + '"]').click();
  assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)),
    ["inputAmplitude", "measurement", "communication"].map(name => processName + "." + name));
  if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "measurement-process-desktop.png") });
  for (const name of ["measurement", "communication"]) {
    await page.locator('#detail .field-link[data-declaration="' + processName + '.' + name + '"]').click();
    await page.locator("#explicit").check();
    assert.match(await page.locator("#detail > pre").first().textContent(), /LinearMap/);
    await page.locator("#back").click();
  }
  console.log("Measurement browser checks passed: ten exact statements, four exercises, both complex-linear field types, calibrated normalized complex input, nonlinear selection diagnostic, record-fiber equivalences, pending review and mobile layout.");
  const representationPath = resolve(root, "docs/review/RepresentationAndPhysicalValues.html");
  await page.goto(pathToFileURL(representationPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const representation = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const representationContext = "PhysicsLogic.Philosophy.MathematicsAndNature.QuantityRepresentationContext";
  const operationalContext = "PhysicsLogic.Philosophy.OperationalValue.OperationalValueContext";
  const recordAccessContext = "PhysicsLogic.Philosophy.Measurement.RecordAccessContext";
  assert.equal(await page.locator("#root-picker option").count(), 40);
  assert.equal(await page.locator("#exercise-list > section").count(), 18);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /neither the model's truth in nature/);
  for (const selected of representation.roots) {
    const node = representation.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    await page.setViewportSize({ width: 390, height: 844 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (selected.root.endsWith("representation_faithful_iff_decoder_correct")) {
      assert.match(await page.locator("#detail > pre").first().textContent(), /temperature \+ bias/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "representation-decoder-mobile.png") });
    }
    if (selected.root.endsWith("established_value_iff_explicit_assignment_and_physical_value")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      assert.match(node.type, /physicallyHasValueAt/);
      assert.match(node.type, /↔/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "representation-established-readback-mobile.png") });
    }
    if (selected.root.endsWith("operational_value_iff_explicit_record_assignment_and_physical_value")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      for (const fragment of ["measurementAccess.procedureMeasures", "measurementPerformance.procedureMeasures",
        "procedureRecordsMathematicalStateAt", "representsValueAt", "physicallyHasValueAt"]) {
        assert.ok(node.type.includes(fragment));
      }
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "operational-full-readback-mobile.png") });
    }
    if (selected.root.endsWith("one_correct_recorded_value_does_not_certify_global_soundness")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      assert.match(node.type, /OperationallyEstablishedValueAt/);
      assert.match(node.type, /¬.*FaithfullyRepresentsAt/s);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "operational-correct-but-not-faithful-desktop.png") });
    }
    if (selected.root.endsWith("records_refine_iff_coarse_record_decoder")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      assert.match(node.type, /∃ decode/);
      assert.match(node.type, /admissible/);
      assert.doesNotMatch(node.type, /valueAt/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "record-refinement-decoder-mobile.png") });
    }
    if (selected.root.endsWith("identical_value_inferences_do_not_make_records_equivalent")) {
      assert.match(node.type, /∀ \(property/);
      assert.match(node.type, /↔/);
      assert.match(node.type, /¬.*RecordsRefineAt/s);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "record-refinement-value-scope-desktop.png") });
    }
    if (selected.root.endsWith("pointer_access_is_strictly_finer_than_match_only_access")) {
      assert.match(node.type, /RecordsRefineAt false true/);
      assert.match(node.type, /¬.*RecordsRefineAt true false/s);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "record-refinement-pointer-mobile.png") });
    }
    if (selected.root.endsWith("record_constraint_iff_exact_interval")) {
      assert.deepEqual(node.statement.binders.map(b => b.name), ["reading", "property"]);
      assert.match(node.type, /max 0 \(reading - 1\)/);
      assert.match(node.type, /-1 ≤ reading/);
      assert.match(node.type, /∀ \(temperature/);
      assert.ok(selected.declarations.includes("PhysicsLogicConsumer.MeasurementRecords.biasedThermometers"));
      assert.ok(!selected.declarations.includes("PhysicsLogicConsumer.MeasurementRecords.ReferenceCorrection.representation"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "exact-temperature-interval-desktop.png") });
    }
    if (selected.root.endsWith("exact_temperature_iff_lowest_possible_reading")) {
      assert.match(node.type, /reading = -1 ∧ value = 0/);
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
    }
    if (selected.root.endsWith("uniform_absolute_error_iff_displacement_plus_bias")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["awayFromBoundary"]);
      assert.match(node.type, /\|estimate - reading\| \+ 1 ≤ error/);
      await page.setViewportSize({ width: 320, height: 844 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "exact-temperature-error-mobile.png") });
    }
    if (selected.root.endsWith("uniform_error_iff_both_exact_endpoints")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      assert.match(node.type, /\|max 0 \(reading - 1\) - estimate\| ≤ error/);
      assert.match(node.type, /\|reading \+ 1 - estimate\| ≤ error/);
    }
    if (selected.root.endsWith("no_estimate_has_a_uniform_error_below_the_bias_bound")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["awayFromBoundary", "tooSmall"]);
      assert.match(node.type, /¬∃ estimate/);
    }
    if (selected.root.endsWith("record_processing_cannot_strengthen_realized_constraints")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["admitted", "processed"]);
      assert.match(node.type, /encode \(context.recordAt observer actual\)/);
    }
    if (selected.root.endsWith("injective_pointer_relabeling_preserves_every_value_constraint")) {
      assert.match(node.type, /Sum.map id Fin.val/);
      assert.match(node.type, /↔/);
      assert.ok(selected.declarations.includes(recordAccessContext + ".mapRecords"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "reencoded-pointer-desktop.png") });
    }
    if (selected.root.endsWith("squaring_a_positive_display_preserves_its_value_constraints")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["aboveBoundary"]);
      assert.match(node.type, /1 < reading/);
      assert.match(node.type, /reading \^ 2/);
      assert.doesNotMatch(node.type, /Injective/);
    }
    if (selected.root.endsWith("discarding_thermometry_destroys_gravity_identification")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      assert.match(node.type, /¬∃ value/);
      assert.match(node.type, /mapRecords.*omitTemperature/s);
      await page.setViewportSize({ width: 320, height: 844 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "lost-thermometry-mobile.png") });
    }
    if (selected.root.endsWith("processing_a_record_does_not_make_an_impossible_original_reading_real")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      assert.match(node.type, /¬.*RecordConstrainsValueAt/s);
      assert.match(node.type, /-2/);
    }
    if (selected.root.endsWith("record_processing_preserves_all_value_constraints_iff")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["admitted"]);
      assert.match(node.type, /∀ \(property/);
      assert.match(node.type, /context.valueAt original = context.valueAt alternative/);
      assert.doesNotMatch(node.type, /Function.Injective/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "value-processing-criterion-desktop.png") });
    }
    if (selected.root.endsWith("merging_pointer_outcomes_preserves_the_selected_yes_no_question")) {
      const entries = node.localStatementContext.entries;
      assert.deepEqual(entries.filter(e => e.defined).map(e => e.name), ["context", "encode"]);
      assert.match(entries.find(e => e.name === "context").value, /decide \(configuration.1 = 1\)/);
      assert.ok(node.proofReferences.includes(recordAccessContext + ".record_processing_preserves_all_value_constraints_iff"));
    }
    if (selected.root.endsWith("the_same_merged_pointer_record_does_not_identify_the_full_outcome")) {
      assert.match(node.type, /admissible \(0, 0\)/);
      assert.match(node.type, /admissible \(2, 2\)/);
      assert.match(node.type, /¬∃ value/);
    }
    if (selected.root.endsWith("reversal_differences_preserve_every_gravity_value_constraint")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["valid"]);
      assert.ok(node.proofReferences.includes(recordAccessContext + ".record_processing_preserves_all_value_constraints_iff"));
    }
    if (selected.root.endsWith("reversal_differences_merge_distinct_physical_records_with_the_same_gravity")) {
      const entries = node.localStatementContext.entries;
      assert.deepEqual(entries.map(e => e.name), ["alternative", "encode"]);
      assert.match(entries[0].value, /intrinsicOffset := -5/);
      assert.match(entries[0].value, /calibrationCenter := -2/);
      assert.match(entries[1].value, /upwardTemperature - readout.downwardTemperature/);
      assert.match(node.type, /¬ReversalCalibration.measurementContext.RecordFiberAt/);
      assert.match(node.type, /warmerSource.gravity = alternative.gravity/);
      await page.setViewportSize({ width: 320, height: 844 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "value-processing-reversal-differences-mobile.png") });
    }
  }
  await page.setViewportSize({ width: 1440, height: 1100 });
  await page.locator("#root-picker").selectOption(representation.primaryRoot);
  await page.locator("#meaning-view").click();
  await page.locator("#inventory > summary").click();
  await page.locator("#search").fill(representationContext);
  await page.locator('#inventory-list button[data-declaration="' + representationContext + '"]').click();
  assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)),
    ["physicallyHasValueAt", "mathematicalStateAdmissibleAt", "mathematicalQuantityAdmissibleAt",
      "representsStateAt", "representsQuantityAt", "assignsValueAt", "representsValueAt"].map(name => representationContext + "." + name));
  if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "representation-fields-desktop.png") });
  assert.deepEqual(await page.locator("#detail .structure-parameters tr[data-context-binder] td:first-child").allTextContents(),
    ["System", "PhysicalState", "MathematicalState", "PhysicalQuantity", "MathematicalQuantity", "PhysicalValue", "MathematicalValue", "Regime"]);
  assert.equal(await page.locator("#detail .structure-field .context-type").first().textContent(),
    "PhysicalQuantity → PhysicalState → System → PhysicalValue → Regime → Prop");
  assert.equal(await page.locator("#detail .full-structure-type").getAttribute("open"), null);
  await page.locator("#detail .full-structure-type > summary").click();
  assert.equal(await page.locator("#detail .declaration-type").isVisible(), true);
  await page.locator("#detail .full-structure-type > summary").click();
  if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "context-representation-desktop.png") });
  for (const name of ["AssignmentSoundAt", "EstablishedRepresentedValueAt"]) {
    const selected = representation.roots.find(root => root.declarations.includes(representationContext + "." + name));
    await page.locator("#root-picker").selectOption(selected.root);
    await page.locator("#search").fill(representationContext + "." + name);
    await page.locator(`#inventory-list button[data-declaration="${representationContext}.${name}"]`).click();
    const node = representation.nodes.find(n => n.name === representationContext + "." + name);
    assert.equal(await page.locator("#detail > pre").nth(1).textContent(), node.body);
    assert.match(node.body, /AssignedRepresentedValueAt/);
    assert.match(node.body, /physicallyHasValueAt/);
    if (screenshots && name === "AssignmentSoundAt") {
      await page.locator("#detail").screenshot({ path: resolve(screenshots, "representation-shared-soundness-desktop.png") });
    }
  }
  const operationalRoot = representation.roots.find(item => item.root.endsWith(
    "operational_value_iff_explicit_record_assignment_and_physical_value"));
  await page.locator("#root-picker").selectOption(operationalRoot.root);
  for (const [context, fields] of [
    [operationalContext, ["quantityRepresentation", "measurementAccess", "measurementPerformance", "procedureRecordsMathematicalStateAt"]],
    ["PhysicsLogic.Philosophy.Observability.OperationalAccessContext", ["procedureMeasures", "apparatusImplements", "accessibleTo"]],
    ["PhysicsLogic.Philosophy.Observability.MeasurementPerformanceContext", ["procedureMeasures", "procedurePerformedBy"]],
  ]) {
    await page.locator("#search").fill(context);
    await page.locator(`#inventory-list button[data-declaration="${context}"]`).click();
    assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(n => n.dataset.declaration)),
      fields.map(name => context + "." + name));
  }
  const operationalName = operationalContext + ".OperationallyEstablishedValueAt";
  await page.locator("#search").fill(operationalName);
  await page.locator(`#inventory-list button[data-declaration="${operationalName}"]`).click();
  const operationalBody = representation.nodes.find(n => n.name === operationalName).body;
  assert.equal(await page.locator("#detail > pre").nth(1).textContent(), operationalBody);
  assert.match(operationalBody, /RecordedMeasurementAssignmentAt/);
  assert.match(operationalBody, /physicallyHasValueAt/);
  assert.doesNotMatch(operationalBody, /EstablishedRepresentedValueAt/);
  if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "operational-definition-desktop.png") });
  const valueScope = representation.roots.find(item => item.root.endsWith(
    "identical_value_inferences_do_not_make_records_equivalent"));
  await page.locator("#root-picker").selectOption(valueScope.root);
  await page.locator("#search").fill(recordAccessContext);
  await page.locator(`#inventory-list button[data-declaration="${recordAccessContext}"]`).click();
  assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(n => n.dataset.declaration)),
    ["admissible", "recordAt", "valueAt"].map(name => recordAccessContext + "." + name));
  const determinationRoot = representation.roots.find(item => item.declarations.includes(
    recordAccessContext + ".RecordDeterminesValueAt"));
  await page.locator("#root-picker").selectOption(determinationRoot.root);
  await page.locator("#search").fill(recordAccessContext + ".RecordDeterminesValueAt");
  await page.locator(`#inventory-list button[data-declaration="${recordAccessContext}.RecordDeterminesValueAt"]`).click();
  const determinationBody = representation.nodes.find(n => n.name === recordAccessContext + ".RecordDeterminesValueAt").body;
  assert.equal(await page.locator("#detail > pre").nth(1).textContent(), determinationBody);
  assert.match(determinationBody, /RecordConstrainsValueAt/);
  assert.doesNotMatch(determinationBody, /RecordFiberAt/);
  console.log("Representation browser checks passed: forty exact statements, eighteen exercises, complete relation fields, equivalent factored definitions, physical truth versus universal soundness, exact compatible-temperature interval and lower endpoint, optimal uniform-error criterion for every estimate, record refinement as fiber inclusion and readout recovery, same-quantity inference versus full record information, quantum pointer versus match-only access, lossless pointer relabeling, scoped noninjective encoding, lost thermometry, exact value-preservation criterion, merged pointer question and reversal differences, explicit realizability, pending review and mobile layout.");
  const typicalityPath = resolve(root, "docs/review/TypicalityAndJointClaims.html");
  await page.goto(pathToFileURL(typicalityPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const typicality = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const typicalityContext = "PhysicsLogic.Philosophy.ProbabilityRoles.TypicalitySelectionContext";
  assert.equal(await page.locator("#root-picker option").count(), 10);
  assert.equal(await page.locator("#exercise-list > section").count(), 5);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not a model of the Bohmian universe/);
  assert.equal(typicality.nodes.find(node => node.name === typicality.primaryRoot).statement.binders.filter(binder => binder.hypothesis).length, 0);
  for (const selected of typicality.roots) {
    const node = typicality.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    await page.setViewportSize({ width: 390, height: 844 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (selected.root.endsWith("sound_nonempty_selection_has_simultaneous_properties")) {
      assert.deepEqual(node.statement.binders.filter(binder => binder.hypothesis).map(binder => binder.name), ["bridge", "inhabited"]);
      assert.match(node.statement.conclusion, /∃[\s\S]*∀/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "typicality-common-state-mobile.png") });
    }
    if (selected.root.endsWith("individually_likely_tests_need_not_have_a_common_passing_state")) {
      assert.match(node.type, /99 \/ 100/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "typicality-separate-tests-desktop.png") });
    }
    if (selected.root.endsWith("a_restricted_family_has_a_sound_but_rare_common_passing_set")) {
      assert.match(node.type, /1 \/ 100/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "typicality-restricted-family-mobile.png") });
    }
  }
  await page.setViewportSize({ width: 1440, height: 1100 });
  await page.locator("#root-picker").selectOption(typicality.primaryRoot);
  await page.locator("#meaning-view").click();
  await page.locator("#inventory > summary").click();
  await page.locator("#search").fill(typicalityContext);
  await page.locator('#inventory-list button[data-declaration="' + typicalityContext + '"]').click();
  assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)),
    ["typical", "hasProperty", "propertyTypicalFor"].map(name => typicalityContext + "." + name));
  if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "typicality-fields-desktop.png") });
  console.log("Typicality browser checks passed: three relation fields, ten exact statements, five exercises, simultaneous witness order, canonical weights, separate 99/100 tests with empty intersection, sound but rare joint selection, nonuniversal agreement, finite frequency distinction, pending review and mobile layout.");
  const dgzTimePath = resolve(root, "docs/review/DGZFiniteTimeAgreement.html");
  await page.goto(pathToFileURL(dgzTimePath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const dgzTime = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const dgzNamespace = "PhysicsLogic.Papers.DurrGoldsteinZanghi1992";
  const dgzTimeContext = dgzNamespace + ".TimeAgreementData";
  const dgzEmpiricalContext = dgzNamespace + ".EmpiricalAgreementData";
  assert.equal(await page.locator("#root-picker option").count(), 13);
  assert.equal(await page.locator("#exercise-list > section").count(), 8);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not a Bohmian flow/);
  assert.match(await page.locator("footer").textContent(), /quantitative most-times bound is our union\/Markov reconstruction/);
  for (const selected of dgzTime.roots) {
    const node = dgzTime.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    await page.setViewportSize({ width: 390, height: 844 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (selected.root === dgzTime.primaryRoot) {
      assert.deepEqual(node.statement.binders.filter(binder => binder.hypothesis).map(binder => binder.name), ["setup", "inputs"]);
      assert.ok(!selected.declarations.includes(dgzNamespace + ".QuantumEquilibriumFramework"));
    }
    if (selected.root.endsWith("most_times_bound_iff_explicit_empirical_fraction")) {
      assert.match(node.type, /∫/);
      assert.match(node.type, /indicator/);
      assert.equal(node.statement.binders.filter(binder => binder.hypothesis).length, 0);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "dgz-time-fraction-mobile.png") });
    }
    if (selected.root.endsWith("joint_failure_bound_iff_explicit_empirical_union")) {
      assert.match(node.type, /∃[\s\S]*∃/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "dgz-time-union-desktop.png") });
    }
    if (selected.root.endsWith("a_strict_joint_budget_exhibits_passers_without_certifying_every_configuration")) {
      assert.match(node.type, /2 \/ 3/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "dgz-time-common-passer-mobile.png") });
    }
    if (selected.root.endsWith("the_bad_time_tail_includes_its_exact_threshold")) {
      assert.match(node.type, /≤[\s\S]*=\s*1[\s\S]*<[\s\S]*=\s*0/);
    }
    if (selected.root.endsWith("one_initial_born_measure_controls_joint_and_most_selected_times")) {
      assert.ok(selected.declarations.includes(dgzNamespace + ".QuantumEquilibriumFramework"));
      assert.ok(selected.declarations.includes(dgzNamespace + ".QuantumEquilibriumFramework.actualBornLawAt"));
    }
  }
  await page.locator("#root-picker").selectOption(dgzTime.primaryRoot);
  await page.locator("#meaning-view").click();
  await page.locator("#inventory > summary").click();
  for (const [context, names, width] of [
    [dgzTimeContext, ["timeCount", "timeAt", "testsAt", "initialLaw"], 390],
    [dgzEmpiricalContext, ["sampleCount", "testCount", "sample", "test", "environmentOf", "admissibleEnvironment",
      "initialLaw", "environmentLaw", "conditionedLaw", "referenceLaw", "tolerance", "failureBudget", "totalBudget"], 1440],
  ]) {
    await page.setViewportSize({ width, height: 1100 });
    await page.locator("#search").fill(context);
    await page.locator('#inventory-list button[data-declaration="' + context + '"]').click();
    assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)), names.map(name => context + "." + name));
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots,
      context === dgzTimeContext ? "dgz-time-fields-mobile.png" : "dgz-empirical-fields-desktop.png") });
  }
  console.log("DGZ finite-time browser checks passed: thirteen exact statements, eight exercises, empirical sums and integrals, common law, strict joint budget, closed-tail threshold, full Born specialization, seventeen context fields, pending review and mobile layout.");
  const wittenPath = resolve(root, "docs/review/WittenSpectralIndex.html");
  await page.goto(pathToFileURL(wittenPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const witten = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const wittenNamespace = "PhysicsLogic.Papers.WittenIndex1982";
  const chargeEnergy = "PhysicsLogic.Framework.SupersymmetricOperator.ChargeEnergyData";
  const spectralVacuum = wittenNamespace + ".SpectralOperatorData.a_nonzero_convergent_supertrace_supplies_an_actual_normalizable_vacuum";
  assert.equal(await page.locator("#root-picker option").count(), 126);
  assert.equal(await page.locator("#exercise-list > section").count(), 17);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /complete ordinary periodic SU\(N\) argument/);
  assert.match(await page.locator("header").textContent(), /No full SYM construction, infinite-volume vacuum vector/);
  assert.match(await page.locator("footer").textContent(), /not Yang-Mills spectra/);
  for (const selected of witten.roots) {
    const node = witten.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    await page.setViewportSize({ width: 390, height: 844 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (selected.root === witten.primaryRoot) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["scope", "reduction", "gaugeData", "calculationData", "cartanFrame", "classification", "physicalTraceIdentification",
          "setup", "invariant", "connected", "represented", "groundEnergyIdentification", "convergence"]);
      assert.ok(!selected.declarations.includes(wittenNamespace + ".IndexSystem"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.screenshot({ path: resolve(screenshots, "witten-periodic-vacua-desktop.png") });
    }
    if (selected.root === spectralVacuum) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["represented", "defined", "nonzero"]);
      assert.ok(!selected.declarations.includes(wittenNamespace + ".IndexSystem"));
    }
    if (selected.root.endsWith("nonvacuous_charge_vacuum_iff_positive_symmetric_normalized_kernel")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      assert.match(node.type, /‖state‖ = 1/);
      assert.match(node.type, /IsSymmetric/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "witten-vacuum-readback-mobile.png") });
    }
    if (selected.root.endsWith("represents_spectrum_iff_explicit_basis_and_operators")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      assert.match(node.type, /data\.basis/);
      assert.match(node.type, /data\.operators\.charge/);
    }
    if (selected.root.endsWith("a_normalized_thermal_parity_expectation_is_not_the_regulated_index")) {
      assert.match(node.type, /1 \/ 2/);
      assert.match(node.type, /2 \/ 3/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "witten-thermal-parity-mobile.png") });
    }
    if (selected.root.endsWith("four_charge_source_index_establishes_a_full_supersymmetric_vacuum")) {
      assert.ok(selected.declarations.includes(wittenNamespace + ".IndexSystem"));
      assert.ok(selected.declarations.includes(wittenNamespace + ".NOneRestChargeFamily"));
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["joint", "bound", "represented", "cover", "source", "traceRepresentation", "defined", "infimum", "nonzero"]);
    }
  }
  await page.locator("#root-picker").selectOption(spectralVacuum);
  await page.locator("#meaning-view").click();
  await page.locator("#inventory > summary").click();
  for (const [context, names, width] of [
    [wittenNamespace + ".PairedSpectralData", ["bosonicZeros", "fermionicZeros", "pairEnergy"], 390],
    [wittenNamespace + ".SpectralOperatorData", ["domain", "basis", "state", "operators"], 1440],
    [chargeEnergy, ["normalization", "charge"], 390],
  ]) {
    await page.setViewportSize({ width, height: 1100 });
    await page.locator("#search").fill(context);
    await page.locator('#inventory-list button[data-declaration="' + context + '"]').click();
    assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)), names.map(name => context + "." + name));
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (screenshots && context.endsWith("SpectralOperatorData"))
      await page.locator("#detail").screenshot({ path: resolve(screenshots, "witten-spectral-basis-fields-desktop.png") });
  }
  console.log("Witten index browser checks passed: 126 exact statements, seventeen exercises, thirteen explicit inputs to the complete periodic route, retained spectral-vacuum and four-charge tests, basis and operator fields, convergence domain, unnormalized trace, zero-index alternatives, unattained infimum and pending review.");
  const bethePath = resolve(root, "docs/review/BetheTripletRange.html");
  await page.goto(pathToFileURL(bethePath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const bethe = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const betheNamespace = "PhysicsLogic.Papers.Bethe1949";
  const betheLengths = "PhysicsLogic.Papers.BlattJackson1949.ThresholdExtraction.Lengths";
  assert.equal(await page.locator("#root-picker option").count(), 17);
  assert.equal(await page.locator("#exercise-list > section").count(), 8);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not nuclear potentials/);
  assert.match(await page.locator("footer").textContent(), /not silently corrected/);
  for (const selected of bethe.roots) {
    const node = bethe.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    await page.setViewportSize({ width: 390, height: 844 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (selected.root === bethe.primaryRoot) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["branch", "negative", "bindingPositive", "controlled"]);
      assert.ok(!selected.declarations.includes(betheNamespace + ".EffectiveRangeFramework"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "bethe-range-residual-desktop.png") });
    }
    if (selected.root.endsWith("squared_data_do_not_determine_a_triplet_on_the_channel_sign_branch")) {
      assert.match(node.type, /¬∃/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "bethe-intensity-ambiguity-mobile.png") });
    }
    if (selected.root.endsWith("processed_intensity_records_retain_the_original_physical_description")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      for (const fragment of ["PhysicalSignBranch", "parahydrogenIntensity", "Lengths.triplet"]) {
        assert.ok(node.type.includes(fragment));
      }
      assert.ok(selected.declarations.includes(recordAccessContext + ".mapRecords"));
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "bethe-processed-record-readback-mobile.png") });
    }
    if (selected.root.endsWith("intensity_constraints_were_already_supported_by_signed_records")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["branch", "constrained"]);
      assert.match(node.type, /RecordConstrainsValueAt/);
    }
    if (selected.root.endsWith("the_negative_sign_makes_signed_and_squared_constraints_equivalent")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["negative"]);
      assert.match(node.type, /coherentAmplitude alternative ≤ 0/);
      assert.match(node.type, /records.admissible alternative/);
      assert.match(node.type, /↔/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "bethe-sign-restricted-information-desktop.png") });
    }
    if (selected.root.endsWith("a_local_fixed_mass_binding_law_requires_negative_radius_slope")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["positive", "origin", "derivative", "binding"]);
      assert.match(node.type, /-baseline \/ 2/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "bethe-fixed-mass-slope-mobile.png") });
    }
    if (selected.root.endsWith("equation_nineteen_and_signed_intensity_bound_the_triplet_range_error")) {
      assert.ok(selected.declarations.includes(betheNamespace + ".EffectiveRangeFramework"));
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["branch", "negative", "lengthIdentification", "radial", "relation", "replacement"]);
    }
  }
  await page.locator("#root-picker").selectOption(bethe.primaryRoot);
  await page.locator("#meaning-view").click();
  await page.locator("#inventory > summary").click();
  await page.locator("#search").fill(betheLengths);
  await page.locator('#inventory-list button[data-declaration="' + betheLengths + '"]').click();
  assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(n => n.dataset.declaration)),
    [betheLengths + ".triplet", betheLengths + ".singlet"]);
  console.log("Bethe triplet-range browser checks passed: seventeen exact statements, eight exercises, shared deterministic record processing, original-formula readback, sign-restricted information equivalence, signed versus squared records, explicit coherent branch, actual residual bound, paper radial specialization, fixed mass and hbar, preserved printed sign, complete fields and pending review.");
  const observerPath = resolve(root, "docs/review/PhysicalObserverRoles.html");
  await page.goto(pathToFileURL(observerPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const observers = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const observerNamespace = "PhysicsLogic.Philosophy.Observer";
  const everettObserver = "PhysicsLogic.Papers.Everett1957.RelativeStateFramework";
  const rovelliObserver = "PhysicsLogic.Papers.Rovelli1996.RelationalFramework";
  assert.equal(await page.locator("#root-picker option").count(), 22);
  assert.equal(await page.locator("#exercise-list > section").count(), 8);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not physical models of machines/);
  assert.match(await page.locator("footer").textContent(), /neither declares observers unconscious/);
  for (const selected of observers.roots) {
    const node = observers.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    await page.setViewportSize({ width: 390, height: 844 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (selected.root.endsWith("physical_observer_predicates_ignore_consciousness_reclassification")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "observer-consciousness-independence-mobile.png") });
    }
    if (selected.root.endsWith("correlated_memory_record_realizes_operational_observer_role")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["externalSetup", "measurementSetup", "calculation", "interpretation", "realization"]);
      assert.ok(selected.declarations.includes(everettObserver));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "everett-observer-premises-desktop.png") });
    }
    if (selected.root.endsWith("operational_observer_exposes_a_supported_pointer_record")) {
      assert.match(node.type, /RecordDeterminesValueAt/);
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["role"]);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "everett-supported-pointer-mobile.png") });
    }
    if (selected.root.endsWith("zero_output_measurement_cannot_realize_an_operational_observer")) {
      assert.match(node.type, /recordMeasurementMapAt/);
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
    }
    if (selected.root.endsWith("zero_input_preserves_calibration_but_cannot_realize_a_record")) {
      assert.match(node.type, /objectAmplitudesAt/);
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["calibration"]);
    }
    if (selected.root === rovelliObserver + ".physical_correlation_realizes_operational_observer_role") {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["measurementSetup", "calculation", "interpretation", "observerSetup",
          "recordCalibration", "stateCoordinates", "firstSupported"]);
      assert.ok(selected.declarations.includes(rovelliObserver));
      assert.match(node.type, /measuredRecordCoefficientsAt.*secondObserver/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "rovelli-observer-premises-desktop.png") });
    }
    if (selected.root === rovelliObserver + ".operational_observer_exposes_a_supported_pointer_in_the_selected_description") {
      assert.match(node.type, /RecordDeterminesValueAt/);
      assert.match(node.type, /measuredRecordCoefficientsAt/);
      assert.match(node.type, /secondObserver/);
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["role"]);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "rovelli-supported-description-mobile.png") });
    }
    if (selected.root === rovelliObserver + ".unselected_state_coordinates_do_not_change_the_operational_role") {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["sameSelected"]);
      assert.match(node.type, /measuredRecordCoefficientsAt := coordinates/);
      assert.match(node.type, /↔/);
    }
  }
  const everettFields = observers.nodes.find(n => n.name === everettObserver).fields;
  assert.ok(!everettFields.some(field => field.name === everettObserver + ".consciousSystem"));
  for (const [context, fields, selected] of [
    ["PhysicalObserverRoleContext", ["physicalSystemAt", "observerSystemAt"], observers.primaryRoot],
    ["ObserverRoleContext", ["physicalSystemAt", "observerSystemAt", "consciousSystemAt"],
      observerNamespace + ".physical_observer_predicates_ignore_consciousness_reclassification"],
    ["OperationalObserverContext", ["physicalSystemAt", "interactsWithAt", "informationProducedByAt", "informationAvailableToAboutAt"],
      everettObserver + ".correlated_memory_record_realizes_operational_observer_role"],
  ]) {
    await page.locator("#root-picker").selectOption(selected);
    await page.locator("#meaning-view").click();
    if (!await page.locator("#inventory").evaluate(n => n.open)) await page.locator("#inventory > summary").click();
    const name = observerNamespace + "." + context;
    await page.locator("#search").fill(name);
    await page.locator('#inventory-list button[data-declaration="' + name + '"]').click();
    assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(n => n.dataset.declaration)),
      fields.map(field => name + "." + field));
    await page.setViewportSize({ width: 390, height: 844 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (screenshots && context === "OperationalObserverContext")
      await page.locator("#detail").screenshot({ path: resolve(screenshots, "observer-operational-fields-mobile.png") });
  }
  assert.ok(!observers.nodes.some(node => node.name === rovelliObserver + ".comparisonProcess"));
  assert.match(await page.locator("footer").textContent(), /not a normalized physical preparation/);
  console.log("Observer browser checks passed: twenty-two exact statements, eight exercises, occupied roles, independent consciousness classification, calibrated supported pointer fibers, Everett and Rovelli realization premises, Rovelli selected-reference coefficient agreement and unselected-description independence, zero-output and calibrated-zero-input exclusions, shared-framework bridges, complete fields and pending review.");
  const cosmicPath = resolve(root, "docs/review/CosmicInferenceQuantifiers.html");
  await page.goto(pathToFileURL(cosmicPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const cosmic = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const cosmicParadigm = "PhysicsLogic.Paradigm.CosmologicalInference";
  assert.equal(await page.locator("#root-picker option").count(), 11);
  assert.equal(await page.locator("#exercise-list > section").count(), 5);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not a full-sky optimality theorem/);
  for (const selected of cosmic.roots) {
    const node = cosmic.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root.endsWith("shared_realization_excludes_uniform_exact_decoder")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["firstPossible", "secondPossible", "accessible", "different"]);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "cosmic-overlap-quantifiers-mobile.png") });
    }
    if (selected.root.endsWith("positive_unbiased_sampling_variance_does_not_exclude_exact_decoding")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "cosmic-exact-decoder-mobile.png") });
    }
    if (selected.root.endsWith("positive_gaussian_laws_exclude_a_common_almost_sure_exact_decoder")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["firstPositive", "secondPositive", "different"]);
      assert.match(node.type, /∀ᵐ/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "cosmic-gaussian-null-sets-desktop.png") });
    }
  }
  await page.locator("#root-picker").selectOption(cosmicParadigm + ".shared_realization_excludes_uniform_exact_decoder");
  await page.locator("#meaning-view").click();
  if (!await page.locator("#inventory").evaluate(node => node.open)) await page.locator("#inventory > summary").click();
  const cosmicContext = cosmicParadigm + ".EnsembleSamplingContext";
  await page.locator("#search").fill(cosmicContext);
  await page.locator('#inventory-list button[data-declaration="' + cosmicContext + '"]').click();
  assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)),
    ["possibleUnder", "observableIn", "estimateFrom", "ensembleTarget"].map(field => cosmicContext + "." + field));
  console.log("Cosmic inference browser checks passed: eleven exact statements, five exercises, estimator versus decoder quantifiers, unbiased positive-variance counterexample, scalar Gaussian almost-sure obstruction and zero-power boundary, explicit moment input, complete fields and pending review.");
  const layerPath = resolve(root, "docs/review/ImpermeableLayerLimit.html");
  await page.goto(pathToFileURL(layerPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const layerReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const boundaryData = "PhysicsLogic.Framework.BoundaryLayerFieldReduction.Data";
  assert.equal(await page.locator("#root-picker option").count(), 13);
  assert.equal(await page.locator("#exercise-list > section").count(), 6);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not a fixed-initial-data inviscid-limit theorem/);
  assert.match(await page.locator("footer").textContent(), /explicitly fails the steady balance/);
  for (const selected of layerReport.roots) {
    const node = layerReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root.endsWith("outer_velocity_is_recovered_uniformly_away_from_wall")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["away"]);
      assert.match(node.type, /Ici/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "impermeable-layer-uniform-away-mobile.png") });
    }
    if (selected.root === layerReport.primaryRoot) {
      assert.equal(node.statement.binders.length, 0);
      assert.match(node.type, /Ioi/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "impermeable-layer-fixed-boundary-desktop.png") });
    }
    if (selected.root.endsWith("deleting_time_acceleration_breaks_the_inner_balance")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["positive"]);
      assert.match(node.type, /steadyTangentialResidual/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "impermeable-layer-unsteady-balance-mobile.png") });
    }
  }
  await page.locator("#root-picker").selectOption(layerReport.primaryRoot);
  await page.locator("#meaning-view").click();
  if (!await page.locator("#inventory").evaluate(node => node.open)) await page.locator("#inventory > summary").click();
  await page.locator("#search").fill(boundaryData);
  await page.locator('#inventory-list button[data-declaration="' + boundaryData + '"]').click();
  assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)),
    ["density", "viscosity", "tangential", "normal", "pressure", "outerPressure", "outerTangential"].map(field => boundaryData + "." + field));
  console.log("Impermeable-layer browser checks passed: thirteen exact statements, six exercises, fixed wall and actual far-field data, genuine derivatives, nonzero interior diffusion, unsteady versus steady balance, pointwise and uniform-away limits, moving interior obstruction, wall-shear contrast, complete fields and pending review.");
  const onsagerPath = resolve(root, "docs/review/OnsagerFixedTemperatureVariation.html");
  await page.goto(pathToFileURL(onsagerPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const onsagerReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const onsagerData = "PhysicsLogic.Papers.Onsager1931.DissipationFunctional.Data";
  const onsagerSpatial = "PhysicsLogic.Papers.Onsager1931.HeatDissipationReadout";
  assert.equal(await page.locator("#root-picker option").count(), 16);
  assert.equal(await page.locator("#exercise-list > section").count(), 6);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not a derivation of microscopic reversibility/);
  assert.match(await page.locator("footer").textContent(), /not source measurements or complete continuum realizations/);
  for (const selected of onsagerReport.roots) {
    const node = onsagerReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === onsagerReport.primaryRoot) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["reciprocal", "strict", "active", "constitutive"]);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "onsager-variation-maximum-desktop.png") });
    }
    if (selected.root.endsWith("the_constitutive_relation_uses_onsagers_normalized_temperature_force")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["positive", "regular"]);
      assert.match(node.type, /↔/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "onsager-normalized-temperature-force-mobile.png") });
    }
    if (selected.root.endsWith("prescribed_normal_flux_gives_least_dissipation_among_stationary_trials")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["balance", "physicalStationary", "physicalBoundary", "maximum", "trialStationary", "trialBoundary"]);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "onsager-trial-boundary-restrictions-mobile.png") });
    }
  }
  for (const [selectedRoot, declaration, fields] of [
    [onsagerReport.primaryRoot, onsagerData, ["resistancePairing", "entropySupply"]],
    [onsagerSpatial + ".the_constitutive_relation_uses_onsagers_normalized_temperature_force",
      onsagerSpatial, ["functionalData", "volumeMeasure", "boundaryMeasure", "temperatureValueAt",
        "conductivityValueAt", "resistanceValueAt", "flowValueAt", "outwardNormalAt"]],
  ]) {
    await page.locator("#root-picker").selectOption(selectedRoot);
    await page.locator("#meaning-view").click();
    if (!await page.locator("#inventory").evaluate(node => node.open)) await page.locator("#inventory > summary").click();
    await page.locator("#search").fill(declaration);
    await page.locator('#inventory-list button[data-declaration="' + declaration + '"]').click();
    assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)),
      fields.map(field => declaration + "." + field));
  }
  console.log("Onsager variation browser checks passed: sixteen exact statements, six exercises, normalized temperature force, inverse transport-resistance bridge, actual spatial and functional fields, explicit reciprocity and positivity inputs, constitutive versus off-solution identity, trial boundary restrictions, physical counterexamples and pending review.");
  const coarsePath = resolve(root, "docs/review/CoarseGrainingAndClosure.html");
  await page.goto(pathToFileURL(coarsePath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const coarseReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const coarseData = "PhysicsLogic.Framework.StatisticalCoarseGraining.Data";
  const coarseConsumer = "PhysicsLogicConsumer.CoarseGraining";
  const coarseDecimation = coarseConsumer + ".MarkovDecimation";
  const coarseLimit = coarseDecimation + ".LimitingRegime";
  assert.equal(await page.locator("#root-picker option").count(), 31);
  assert.equal(await page.locator("#exercise-list > section").count(), 10);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not Kadanoff's critical lattice/);
  assert.match(await page.locator("footer").textContent(), /not conditional probability prediction/);
  for (const selected of coarseReport.roots) {
    const node = coarseReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === coarseReport.primaryRoot) {
      assert.ok(selected.declarations.includes(coarseConsumer + ".pairwiseLawFamily"));
      assert.ok(!selected.declarations.includes("PhysicsLogic.Framework.CoarseGrainedScalingContext"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "coarse-graining-closure-desktop.png") });
    }
    if (selected.root.endsWith("non_null_fiber_values_obstruct_almost_sure_observable_reconstruction")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["leftNonNull", "rightNonNull", "sameRetainedState", "differentValues"]);
      assert.match(node.type, /=ᵐ/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "coarse-graining-almost-sure-mobile.png") });
    }
    if (selected.root.endsWith("the_actual_spin_transition_is_stochastic")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["lower", "upper"]);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "coarse-graining-probability-domain-mobile.png") });
    }
    if (selected.root.endsWith("the_conditional_model_restores_all_three_spin_predictions")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["lower", "upper", "supported"]);
      assert.ok(selected.declarations.includes(coarseDecimation + ".conditionalMiddleProbability"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "conditional-decimation-reconstruction-desktop.png") });
    }
    if (selected.root.endsWith("conditional_prediction_does_not_recover_the_actual_eliminated_spin")) {
      assert.match(node.type, /decode/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "conditional-decimation-recovery-mobile.png") });
    }
    if (selected.root.endsWith("zero_mass_endpoints_do_not_define_a_normalized_conditional_law")) {
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "conditional-decimation-null-event-mobile.png") });
    }
    if (selected.root === coarseLimit + ".strict_bonds_are_normalized_Ising_transition_weights") {
      const entries = node.localStatementContext.entries;
      assert.deepEqual(entries.map(entry => entry.name), ["bond", "strict", "energy"]);
      assert.deepEqual(entries.map(entry => entry.defined), [false, false, true]);
      assert.deepEqual(entries[2].valueReferences.binders, [0]);
      assert.match(entries[2].value, /Real\.log/);
    }
    if (selected.root === coarseLimit + ".a_fixed_bond_margin_supplies_a_uniform_decimation_cutoff") {
      const hypotheses = node.statement.binders.filter(b => b.hypothesis);
      assert.equal(hypotheses.length, 3);
      assert.deepEqual(hypotheses.slice(0, 2).map(b => b.name), ["nonnegative", "belowOne"]);
      assert.equal(hypotheses[2].type, "epsilon > 0");
      assert.ok(node.type.includes("|bond| ≤ radius"));
      assert.ok(node.type.includes("cutoff ≤ steps"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "decimation-uniform-cutoff-desktop.png") });
    }
    if (selected.root === coarseLimit + ".no_uniform_cutoff_exists_over_all_strict_bonds") {
      assert.ok(node.type.includes("|bond| < 1"));
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "decimation-no-uniform-cutoff-mobile.png") });
    }
    if (selected.root === coarseLimit + ".decimation_and_alignment_have_distinct_calculated_limits") {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      assert.ok(selected.declarations.includes(coarseLimit + ".limitFamily"));
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "decimation-limit-orders-mobile.png") });
    }
    if (selected.root === coarseLimit + ".the_library_excludes_interchanging_decimation_and_alignment") {
      assert.ok(selected.proofDeclarations.includes("PhysicsLogic.Paradigm.OrderedLimits.ObservableLimitFamily.actual_noncommutation_excludes_commutation"));
    }
  }
  for (const [selectedRoot, declaration, fields] of [
    [coarseReport.primaryRoot, coarseData, ["microscopicLaw", "retain"]],
    [coarseReport.primaryRoot, "PhysicsLogic.Framework.FiniteCanonicalData", ["beta", "energy"]],
    [coarseReport.primaryRoot, coarseConsumer + ".PairwiseModel", ["constant", "field", "coupling"]],
    [coarseDecimation + ".the_library_composes_two_actual_Ising_decimations",
      "PhysicsLogic.Framework.ObservableScaleTransport.Data", ["domain", "argument", "prefactor"]],
    [coarseLimit + ".the_library_excludes_interchanging_decimation_and_alignment",
      "PhysicsLogic.Paradigm.OrderedLimits.ObservableLimitFamily", ["valueAt", "firstApproach", "secondApproach"]],
  ]) {
    await page.locator("#root-picker").selectOption(selectedRoot);
    if (!await page.locator("#inventory").evaluate(node => node.open)) await page.locator("#inventory > summary").click();
    await page.locator("#search").fill(declaration);
    await page.locator('#inventory-list button[data-declaration="' + declaration + '"]').click();
    assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)),
      fields.map(field => declaration + "." + field));
  }
  console.log("Coarse-graining browser checks passed: thirty-one exact statements, ten exercises, actual Gibbs marginal and pairwise-law nonclosure, atomic almost-sure versus null-state pointwise obstruction, rescaled observables, stochastic-domain and Boltzmann kernel qualifications, transformed decimation domains, conditional joint-law reconstruction versus deterministic recovery, positive-mass conditioning and null-event control, strict-bond energy assignment, pointwise versus common-cutoff convergence, actual noncommuting decimation/alignment limits, complete fields and pending review.");
  const hubblePath = resolve(root, "docs/review/HubbleDistanceCalibration.html");
  await page.goto(pathToFileURL(hubblePath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const hubbleReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const hubbleNamespace = "PhysicsLogic.Papers.Hubble1929";
  const hubbleCalibration = hubbleNamespace + ".DistanceScaleCalibration";
  const nebularConsumer = "PhysicsLogicConsumer.NebularCalibration";
  const calibrationEvidence = nebularConsumer + ".EvidenceComparison";
  assert.deepEqual(hubbleReport.displayOpenNamespaces,
    [nebularConsumer, calibrationEvidence, "PhysicsLogic.Philosophy.Evidence"]);
  const nameContext = page.locator("#detail > .name-context");
  await nameContext.locator("summary").click();
  assert.deepEqual(await nameContext.locator("code").allTextContents(),
    ["namespace " + hubbleCalibration, ...hubbleReport.displayOpenNamespaces.map(name => "open " + name)]);
  assert.equal(await nameContext.locator("p > code").count(), 4);
  assert.match(await nameContext.textContent(), /ambiguity and local-variable checks/);
  for (const width of [1440, 390, 320]) {
    await page.setViewportSize({ width, height: 1100 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    const rows = await nameContext.locator("p:has(code)").evaluateAll(nodes => nodes.map(node => {
      const box = node.getBoundingClientRect(); return { top: box.top, bottom: box.bottom };
    }));
    for (let i = 1; i < rows.length; i++) assert.ok(rows[i].top > rows[i - 1].bottom);
  }
  if (screenshots) await nameContext.screenshot({ path: resolve(screenshots, "hubble-name-context-mobile.png") });
  assert.equal(await page.locator("#root-picker option").count(), 34);
  assert.equal(await page.locator("#exercise-list > section").count(), 9);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not a refit of the historical catalog/);
  assert.match(await page.locator("footer").textContent(), /not quoted probable errors/);
  for (const selected of hubbleReport.roots) {
    const node = hubbleReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === hubbleReport.primaryRoot) {
      assert.ok(!selected.declarations.includes(hubbleNamespace + ".NebularRelationFramework"));
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["fit", "positive", "different"]);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "hubble-calibration-scale-desktop.png") });
    }
    if (selected.root.endsWith("a_subdistance_anchor_error_bounds_the_calibrated_coefficient")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["coefficientNonnegative", "distancePositive", "resolved", "anchor"]);
      assert.match(node.type, /error < data.distance object/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "hubble-calibration-anchor-mobile.png") });
    }
    if (selected.root.endsWith("an_unresolved_anchor_allows_unbounded_coefficients_with_the_same_loss")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "hubble-calibration-unbounded-mobile.png") });
    }
    if (selected.root.endsWith("de_sitter_scope_realizes_tentative_epistemic_status")) {
      assert.ok(selected.declarations.includes(hubbleNamespace + ".NebularRelationFramework"));
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["scope"]);
    }
    if (selected.root.endsWith("an_antipodal_pair_with_bounded_residuals_bounds_the_coefficient")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["rightAscension", "declination", "distanceSum", "firstResidual", "secondResidual"]);
      assert.match(node.type, /errorFirst \+ errorSecond/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "hubble-joint-residual-bound-desktop.png") });
    }
    if (selected.root.endsWith("an_exact_distance_scale_does_not_remove_a_joint_solar_coefficient_degeneracy")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["fit", "positiveShift", "distanceFollowsProjection"]);
      assert.match(node.type, /Real.cos/);
      assert.match(node.type, /alternative.distance = data.distance/);
    }
    if (selected.root.endsWith("an_antipodal_pair_identifies_the_coefficient_even_when_the_solar_solution_changes")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["rightAscension", "declination", "distanceSum", "sameFirst", "sameSecond"]);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "hubble-joint-identification-mobile.png") });
    }
    if (selected.root.endsWith("distinct_directions_and_exact_distances_can_retain_a_joint_fit_ambiguity")) {
      assert.match(node.type, /600/);
      assert.match(node.type, /Real.pi \/ 3/);
      assert.ok(selected.declarations.includes(hubbleCalibration + ".Countermodels.control"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "hubble-joint-distinct-sample-desktop.png") });
    }
    if (selected.root.endsWith("bounded_antipodal_residuals_do_not_identify_an_exact_coefficient")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      assert.match(node.type, /1750 \/ 3/);
      assert.match(node.type, /350 \/ 3/);
      assert.match(node.type, /data.coefficient ≠ alternative.coefficient/);
      assert.ok(selected.declarations.includes(hubbleCalibration + ".Countermodels.control"));
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "hubble-joint-two-coefficients-mobile.png") });
    }
    if (selected.root.endsWith("radial_records_underdetermine_the_two_positive_scales")) {
      assert.ok(node.type.includes("EmpiricallyUnderdetermined 1 2 false"));
      assert.ok(!node.statement.binders.some(binder => binder.hypothesis));
    }
    if (selected.root.endsWith("an_accessible_unobtained_anchor_is_not_discriminating_evidence")) {
      for (const fragment of ["accessible", "obtains", "supportsModel", "Discriminates", "false", "¬"])
        assert.ok(node.type.includes(fragment));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "unobtained-anchor-desktop.png") });
    }
    if (selected.root.endsWith("the_library_excludes_underdetermination_after_the_anchor_is_obtained")) {
      assert.ok(node.type.includes("EmpiricallyUnderdetermined 1 2 true") && node.type.includes("¬"));
      assert.ok(!node.statement.binders.some(binder => binder.hypothesis));
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "obtained-anchor-mobile.png") });
    }
  }
  for (const [selectedRoot, declaration, fields] of [
    [hubbleReport.primaryRoot, hubbleCalibration + ".Data", ["distance", "observedVelocity", "rightAscension", "declination", "solar", "coefficient"]],
    [hubbleReport.primaryRoot, hubbleNamespace + ".SolarReflexReadout", ["x", "y", "z"]],
    [hubbleReport.primaryRoot, hubbleNamespace + ".RadialVelocityReadout", ["observed", "solarReflex", "distanceEffect"]],
    [nebularConsumer + ".the_library_preserves_the_loss_with_a_changed_coefficient",
      "PhysicsLogic.Framework.NebularRadialData", ["distance", "observedVelocity", "solarReflex", "coefficient"]],
    [calibrationEvidence + ".radial_records_underdetermine_the_two_positive_scales",
      "PhysicsLogic.Philosophy.Evidence.ModelEvidenceContext", ["accessible", "obtains", "supportsModel"]],
  ]) {
    await page.locator("#root-picker").selectOption(selectedRoot);
    if (!await page.locator("#inventory").evaluate(node => node.open)) await page.locator("#inventory > summary").click();
    await page.locator("#search").fill(declaration);
    await page.locator('#inventory-list button[data-declaration="' + declaration + '"]').click();
    assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)),
      fields.map(field => declaration + "." + field));
  }
  const evidenceName = calibrationEvidence + ".evidence";
  await page.locator("#search").fill(evidenceName);
  await page.locator('#inventory-list button[data-declaration="' + evidenceName + '"]').click();
  const evidenceBody = hubbleReport.nodes.find(node => node.name === evidenceName).body;
  for (const fragment of ["100", "10", "anchorObtained = true", "distance = 1", "0 < scale", "≤ 3"])
    assert.ok(evidenceBody.replace(/\s+/g, " ").includes(fragment));
  assert.ok((await page.locator("#detail").textContent()).includes(evidenceBody));
  await page.setViewportSize({ width: 390, height: 1100 });
  if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "calibration-evidence-definition-mobile.png") });
  console.log("Hubble calibration browser checks passed: thirty-four exact statements, nine exercises, angular solar correction, finite radial-fit scale ambiguity, positive-distance scope, exact and controlled anchors, joint solar/coefficient inference, antipodal and same-direction decoders, projection-correlated ambiguity at fixed distances, saturated nonzero-residual bound and two compatible coefficients, accessible versus obtained supporting records, unchanged numeric compatibility criteria, prospective and obtained distance-anchor distinction, separate full paper and epistemic adapters, complete fields and pending review.");
  const invariancePath = resolve(root, "docs/review/LocalInvarianceClauses.html");
  await page.goto(pathToFileURL(invariancePath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const invarianceReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const invarianceContext = "PhysicsLogic.Paradigm.EquivalencePrinciples.LocalNongravitationalExperimentContext";
  assert.equal(await page.locator("#root-picker option").count(), 11);
  assert.equal(await page.locator("#exercise-list > section").count(), 3);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not tangent frames canonically identified/);
  for (const selected of invarianceReport.roots) {
    const node = invarianceReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === invarianceReport.primaryRoot) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["lorentz", "position", "nongrav", "firstLocal", "secondLocal", "firstFalling", "bridgeFalling", "secondFalling", "uniform"]);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "local-invariance-transfer-desktop.png") });
    }
    if (selected.root.endsWith("position_invariance_does_not_supply_lorentz_invariance")) {
      assert.match(node.type, /\(response 1 0\)/);
      assert.ok(!node.type.includes("PhysicsLogicConsumer.LocalInvariance.response"));
      assert.ok(node.explicitType.includes("PhysicsLogicConsumer.LocalInvariance.response"));
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "local-invariance-independence-mobile.png") });
    }
    if (selected.root.endsWith("scoped_invariances_do_not_compare_disconnected_laboratories")) {
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "local-invariance-disconnected-mobile.png") });
    }
  }
  await page.locator("#root-picker").selectOption(invarianceReport.primaryRoot);
  if (!await page.locator("#inventory").evaluate(node => node.open)) await page.locator("#inventory > summary").click();
  await page.locator("#search").fill(invarianceContext);
  await page.locator('#inventory-list button[data-declaration="' + invarianceContext + '"]').click();
  assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)),
    ["nongravitationalExperiment", "localAt", "freelyFallingFrameAt", "relativelyUniformAt", "experimentResult"].map(name => invarianceContext + "." + name));
  console.log("Local invariance browser checks passed: eleven exact statements, three exercises, fixed laboratory configuration versus location, two independent response coefficients, explicit availability bridge, populated disconnected and unmatched scopes, all five context fields and pending review.");
  const frequencyPath = resolve(root, "docs/review/FrequencyReferenceControl.html");
  await page.goto(pathToFileURL(frequencyPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const frequencyReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  assert.equal(await page.locator("#root-picker option").count(), 15);
  assert.equal(await page.locator("#exercise-list > section").count(), 4);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not the instrument's nominal label/);
  for (const selected of frequencyReport.roots) {
    const node = frequencyReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === frequencyReport.primaryRoot) {
      assert.match(node.type, /ratioError \* referenceError/);
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["ratioNonnegative", "realized", "ratioBound"]);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "frequency-reference-bound-desktop.png") });
    }
    if (selected.root.endsWith("an_exact_null_ratio_does_not_bound_the_signal")) {
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "frequency-reference-null-mobile.png") });
    }
    if (selected.root.endsWith("nuclear_scan_requires_both_frequency_reference_controls")) {
      assert.match(node.type, /ReferenceInsensitiveAt framework.atomichronFrequency/);
      assert.match(node.type, /ReferenceInsensitiveAt framework.protonReferenceFrequency/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "frequency-reference-source-mobile.png") });
    }
    if (selected.root.endsWith("all_three_gaps_are_positive_iff")) {
      assert.match(node.type, /6 \* \|q\|/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "hughes-spin-positivity-desktop.png") });
    }
    if (selected.root.endsWith("one_unsplit_configuration_does_not_supply_global_isotropy")) {
      assert.ok(node.type.includes("fun cosine => (3 * cosine ^ 2 - 1) / 2"));
      assert.ok(node.type.includes("0 < √(1 / 3)") && node.type.includes("√(1 / 3) < 1"));
      assert.ok(node.type.includes("response √(1 / 3)") && node.type.includes("response 1"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "hughes-fixed-orientation-desktop.png") });
    }
    if (selected.root.endsWith("rank_two_spin_half_response_supplies_proton_reference_control")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["positiveLarmor", "response"]);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "hughes-proton-response-mobile.png") });
    }
  }
  console.log("Frequency reference browser checks passed: fifteen exact statements, four exercises, quotient ambiguity, independent reference access, finite error product, explicit rank-two level energies and gaps, positive-spectrum domain, zero physical reference response, both nuclear reference controls and separate field stabilization, pending human review.");
  const workTailPath = resolve(root, "docs/review/WorkSamplingTail.html");
  await page.goto(pathToFileURL(workTailPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const workTailReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  assert.equal(await page.locator("#root-picker option").count(), 10);
  assert.equal(await page.locator("#exercise-list > section").count(), 3);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not all estimators/);
  for (const selected of workTailReport.roots) {
    const node = workTailReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === workTailReport.primaryRoot) {
      for (const fragment of ["variance work law < 1 / 1000", "0 < count", "count ≤ 1000", "999 / 1000", "Real.log 2"])
        assert.ok(node.type.includes(fragment));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "work-tail-budget-desktop.png") });
    }
    if (selected.root.endsWith("a_millionth_of_the_initial_mass_supplies_more_than_half_the_exponential_mean")) {
      assert.ok(node.type.includes("1000000") && node.type.includes("referenceMean / 2"));
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "work-tail-dominance-mobile.png") });
    }
    if (selected.root.endsWith("finite_second_moment_and_independent_repetition_supply_consistency")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["normalized", "independent", "square"]);
      assert.ok(node.statement.binders.find(b => b.name === "square").type.includes("Real.exp"));
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "work-tail-consistency-mobile.png") });
    }
  }
  console.log("Work sampling browser checks passed: ten exact statements, three exercises, canonical preparation, actual work and exponential moments, independent product laws, finite budget and error events, logarithmic readout, sufficient consistency premises, pending review.");
  const statePath = resolve(root, "docs/review/StatePositivity.html");
  await page.goto(pathToFileURL(statePath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const stateReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  assert.equal(await page.locator("#root-picker option").count(), 20);
  assert.equal(await page.locator("#exercise-list > section").count(), 5);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not the auxiliary ground term/);
  for (const selected of stateReport.roots) {
    const node = stateReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === stateReport.primaryRoot) {
      assert.ok(node.type.includes("Complex.I") && node.type.includes("IsStarProjection"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "state-positivity-counterexample-desktop.png") });
    }
    if (selected.root.endsWith("normalized_positive_iff_real_nonnegative")) {
      assert.ok(node.type.includes(".im = 0") && node.type.includes(".re"));
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "state-positivity-components-mobile.png") });
    }
    if (selected.root.endsWith("weak_star_limit_preserves_normalized_positivity")) {
      assert.ok(node.type.includes("NeBot"));
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "state-positivity-limit-mobile.png") });
    }
    if (selected.root.endsWith("individual_availability_does_not_supply_a_joint_measurement")) {
      assert.ok(node.type.includes("NonvacuousAvailableSectorAt") && node.type.includes("¬SharpMeasurement.JointMeasurementAt"));
      assert.ok(node.type.includes("zYes") && node.type.includes("xYes"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "sharp-access-not-joint-desktop.png") });
    }
    if (selected.root.endsWith("half_strength_unsharp_measurements_admit_a_joint")) {
      assert.ok(node.type.includes("1 / 2") && node.type.includes("1 / 4"));
      assert.ok(!node.statement.binders.some(binder => binder.hypothesis));
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "unsharp-joint-control-mobile.png") });
    }
    if (selected.root.endsWith("nonvacuous_availability_iff_inhabited_and_available")) {
      assert.ok(node.type.includes("∃") && node.type.includes("∀") && node.type.includes("availableOn"));
    }
  }
  const jointDefinition = stateReport.nodes.find(node => node.name.endsWith("SharpMeasurement.JointMeasurementAt"));
  for (const fragment of ["PosSemidef", "joint true true + joint true false = left",
    "joint false true + joint false false = 1 - left", "joint true true + joint false true = right",
    "joint true false + joint false false = 1 - right"]) assert.ok(jointDefinition.body.includes(fragment));
  await page.locator("#root-picker").selectOption(stateReport.roots.find(item =>
    item.root.endsWith("individual_availability_does_not_supply_a_joint_measurement")).root);
  await page.locator("#meaning-view").click();
  await page.locator("#inventory > summary").click();
  await page.locator("#search").fill(jointDefinition.name);
  await page.locator('#inventory-list button[data-declaration="' + jointDefinition.name + '"]').click();
  assert.ok((await page.locator("#detail").textContent()).includes(jointDefinition.body));
  await page.setViewportSize({ width: 390, height: 1100 });
  if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "joint-positive-marginals-mobile.png") });
  console.log("State positivity browser checks passed: twenty exact statements, five exercises, actual complex-linear counterexample and equal-mixture control, reality and probability interval, full vector and trace positivity, nontrivial weak-limit scope, nonempty individual availability, sharp qubit positive effects, four exact joint marginals, identical and unsharp joint controls, pending review.");
  const unitaryPath = resolve(root, "docs/review/UnitaryInfluence.html");
  await page.goto(pathToFileURL(unitaryPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const unitaryReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  assert.equal(await page.locator("#root-picker option").count(), 14);
  assert.equal(await page.locator("#exercise-list > section").count(), 3);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not an infinite-lattice Lieb-Robinson theorem/);
  for (const selected of unitaryReport.roots) {
    const node = unitaryReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === unitaryReport.primaryRoot) {
      for (const fragment of ["velocity * time < 1", "after time ≠ before time", "< epsilon"])
        assert.ok(node.type.includes(fragment));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "unitary-influence-small-front-desktop.png") });
    }
    if (selected.root.endsWith("actual_before_and_after_expectations")) {
      assert.ok(node.type.includes("Real.sin") && node.type.includes("before time = 0"));
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "unitary-influence-actual-readout-mobile.png") });
    }
    if (selected.root.endsWith("normalized_vector_intervention_bound")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis && b.binding === "explicit").map(b => b.name), ["normalized", "estimate"]);
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis && b.binding === "instance").map(b => b.type), ["CompleteSpace Hilbert"]);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "unitary-influence-vector-bound-mobile.png") });
    }
  }
  console.log("Unitary influence browser checks passed: fourteen exact statements, three exercises, unchanged Hamiltonian and readout, normalized positive preparation, actual tensor operation and sine response, norm control and nonzero early-time influence, candidate-front quantifiers, pending review.");
  const phaseRecoveryPath = resolve(root, "docs/review/PhaseMixingRecovery.html");
  await page.goto(pathToFileURL(phaseRecoveryPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const phaseRecoveryReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  assert.equal(await page.locator("#root-picker option").count(), 14);
  assert.equal(await page.locator("#exercise-list > section").count(), 4);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not Landau's fixed-ion/);
  for (const selected of phaseRecoveryReport.roots) {
    const node = phaseRecoveryReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === phaseRecoveryReport.primaryRoot) {
      for (const fragment of ["∃ turn", "0 < turn", "afterVelocityReversal turn turn", "1 / 2"])
        assert.ok(node.type.includes(fragment));
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["positive"]);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "phase-mixing-recovery-desktop.png") });
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail > pre").first().screenshot({ path: resolve(screenshots, "phase-mixing-recovery-exact-type-mobile.png") });
    }
    if (selected.root.endsWith("the_reversed_readout_is_the_actual_velocity_integral")) {
      assert.ok(node.type.includes("Real.exp") && node.type.includes("elapsed - turn"));
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "phase-mixing-readout-mobile.png") });
    }
    if (selected.root.endsWith("nonzero_asymptotic_coefficient_prevents_decay")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["asymptotic", "nonzero"]);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "phase-mixing-source-residue-mobile.png") });
    }
    if (selected.root.endsWith("collective_field_damping_coexists_with_undamped_velocity_distribution")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["damping", "distribution"]);
    }
  }
  console.log("Phase mixing browser checks passed: fourteen exact statements, four exercises, actual kinetic and Poisson equations, separate fixed-ion failure, positive reversal time and uniform density tolerance, complete recovery under imposed velocity reversal, independent source asymptotics and nonzero residue, pending review.");
  const lightConePath = resolve(root, "docs/review/LightConePropagation.html");
  await page.goto(pathToFileURL(lightConePath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const lightConeReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  assert.equal(await page.locator("#root-picker option").count(), 35);
  assert.equal(await page.locator("#exercise-list > section").count(), 5);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("footer").textContent(), /not a universal coordinate realization/);
  for (const selected of lightConeReport.roots) {
    const node = lightConeReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === lightConeReport.primaryRoot) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["bounded", "spacelike"]);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "light-cone-signal-bound-desktop.png") });
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail > pre").first().screenshot({ path: resolve(screenshots, "light-cone-signal-bound-mobile.png") });
    }
    if (selected.root.endsWith(".relation_respecting_signals_can_have_no_finite_numerical_speed_bound")) {
      assert.ok(node.type.includes("∀ (bound : ℝ)") && node.type.includes("∃ source target"));
    }
    if (selected.root.endsWith(".source_light_signals_have_the_actual_speed_in_the_unique_first_frame_chart")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["realized", "signal"]);
      for (const fragment of ["SourceCoordinateCalibration", "∀", "dist", "finiteCParameterValue"])
        assert.ok(node.type.includes(fragment));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "minkowski-coordinate-signal-desktop.png") });
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail > pre").first().screenshot({ path: resolve(screenshots, "minkowski-coordinate-signal-mobile.png") });
    }
    if (selected.root.endsWith(".the_source_setup_requires_distinct_timelike_and_light_endpoints")) {
      for (const fragment of ["pastPoint", "pastLightPoint", "futurePoint", "futureLightPoint", "≠"])
        assert.ok(node.type.includes(fragment));
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail > pre").first().screenshot({ path: resolve(screenshots, "minkowski-distinct-endpoints-mobile.png") });
    }
  }
  await page.locator("#inventory > summary").click();
  const coneReadout = "PhysicsLogic.Papers.Minkowski1908.OriginalConeProperTimeReadout";
  await page.locator("#root-picker").selectOption("PhysicsLogic.Papers.Minkowski1908.SpacetimeContext.causal_setup_and_geometry_realize_nonvacuous_shared_signal_exclusion");
  await page.locator("#search").fill(coneReadout);
  await page.locator(`#inventory-list button[data-declaration="${coneReadout}"]`).click();
  assert.equal(await page.locator("#detail .field-link").count(), 17);
  await page.setViewportSize({ width: 390, height: 1100 });
  if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "minkowski-cone-readout-mobile.png") });
  const calibratedOrder = coneReadout + ".HasOriginalInvariantTimelikeAndReversedSpacelikeOrder";
  await page.locator(`#inventory-list button[data-declaration="${calibratedOrder}"]`).click();
  assert.equal(await page.locator("#detail > pre").nth(1).textContent(), lightConeReport.nodes.find(n => n.name === calibratedOrder).body);
  if (screenshots) await page.locator("#detail > pre").nth(1).screenshot({ path: resolve(screenshots, "minkowski-calibrated-order-mobile.png") });
  for (const [name, fragments, screenshotName] of [
    ["PhysicsLogic.Papers.Minkowski1908.CausalCoordinates.Calibrates", ["Function.Bijective", "FutureNull", "FutureReach"], "minkowski-calibration-mobile.png"],
    ["PhysicsLogic.Papers.Minkowski1908.SpacetimeContext.SourceCoordinateCalibration", ["coordinateQuadrupleValueAt", "firstFrame", "FutureTimelike"], "minkowski-source-coordinates-mobile.png"],
  ]) {
    await page.locator("#search").fill(name);
    await page.locator(`#inventory-list button[data-declaration="${name}"]`).click();
    const body = lightConeReport.nodes.find(n => n.name === name).body;
    assert.equal(await page.locator("#detail > pre").nth(1).textContent(), body);
    for (const fragment of fragments) assert.ok(body.includes(fragment));
    if (screenshots) await page.locator("#detail > pre").nth(1).screenshot({ path: resolve(screenshots, screenshotName) });
  }
  console.log("Light-cone browser checks passed: thirty-five exact statements, five exercises, oriented three-space geometry, calibrated source coordinates and actual signal speed, distinct strict-interior and null endpoints, nonvacuous transverse and stationary countermodels, all seventeen original readout fields, pending review.");
  const thermalProbePath = resolve(root, "docs/review/ThermalProbeCompleteness.html");
  await page.goto(pathToFileURL(thermalProbePath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const thermalProbeReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  assert.equal(await page.locator("#root-picker option").count(), 60);
  assert.equal(await page.locator("#exercise-list > section").count(), 12);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not full quantum-state tomography/);
  for (const selected of thermalProbeReport.roots) {
    const node = thermalProbeReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === thermalProbeReport.primaryRoot) {
      assert.ok(node.type.includes("RecordConstrainsValueAt"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "thermal-probe-inference-desktop.png") });
    }
    if (selected.root.endsWith("all_resolved_adjacent_balances_and_normalization_determine_gibbs")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["normalized", "balances"]);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "thermal-probe-completeness-mobile.png") });
    }
    if (selected.root.endsWith("a_commuting_density_with_all_resolved_balances_is_gibbs")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["positive", "normalized", "commutes", "balances"]);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "thermal-coherence-completeness-desktop.png") });
    }
    if (selected.root.endsWith("the_coherent_state_changes_at_a_positive_time")) {
      assert.match(node.type, /Real.pi/);
      assert.match(node.type, /propagator/);
    }
    if (selected.root.endsWith("each_population_pair_is_decoded_from_the_actual_records")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis), []);
      assert.match(node.type, /Real.pi/);
      assert.match(node.type, /\/ 4/);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "thermal-record-decoder-mobile.png") });
    }
    if (selected.root.endsWith("a_commuting_state_is_gibbs_exactly_when_the_four_readings_match")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["commutes"]);
      assert.match(node.type, /↔/);
      assert.ok(!selected.declarations.includes("PhysicsLogicConsumer.ThermalProbeCompleteness.Balanced"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "thermal-record-gibbs-desktop.png") });
    }
    if (selected.root.endsWith("the_library_certifies_gibbs_conditionally_on_commutation")) {
      assert.match(node.type, /RecordConstrainsValueAt/);
      assert.match(node.type, /→/);
      assert.ok(selected.proofDeclarations.includes("PhysicsLogic.Philosophy.Measurement.RecordAccessContext.record_constraint_mono"));
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "thermal-record-conditional-mobile.png") });
    }
    if (selected.root.endsWith("equal_time_records_do_not_determine_even_stationary_populations")) {
      assert.match(node.type, /Matrix.trace/);
      assert.match(node.type, /Real.pi/);
      assert.match(node.type, /≠/);
    }
    if (selected.root.endsWith("the_library_cannot_certify_commutation_from_gibbs_records")) {
      assert.match(node.type, /¬/);
      assert.match(node.type, /RecordConstrainsValueAt/);
      assert.ok(selected.proofDeclarations.includes("PhysicsLogicConsumer.ThermalProbeCompleteness.coherent"));
    }
    if (selected.root.endsWith("the_same_record_is_complete_for_populations_but_omits_coherence")) {
      assert.match(node.type, /CompleteAt/);
      assert.match(node.type, /IncompleteAt/);
      assert.match(node.type, /¬/);
      assert.ok(selected.proofDeclarations.includes("PhysicsLogicConsumer.ThermalProbeCompleteness.coherent"));
      assert.ok(selected.proofDeclarations.includes("PhysicsLogic.Philosophy.DescriptiveCompleteness.incompleteness_excludes_completeness"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "thermal-descriptive-scope-desktop.png") });
    }
    if (selected.root.endsWith("completeness_iff_nonempty_entry_scope_and_recovery")) {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      for (const fragment of ["Matrix.PosSemidef actual", "Matrix.trace actual = 1", "∃", "candidate", "↔"])
        assert.ok(node.type.includes(fragment));
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "thermal-descriptive-readback-mobile.png") });
    }
    if (selected.root.endsWith("complete_cross_records_agree_exactly_on_even_separation_entries")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis), []);
      for (const fragment of ["↔", "% 2", "records", "initial", "final"]) assert.ok(node.type.includes(fragment));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "thermal-cross-block-readback-desktop.png") });
    }
    if (selected.root.endsWith("absence_of_cross_parity_coherence_makes_the_record_complete")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["firstBlocks", "secondBlocks"]);
      assert.match(node.type, /↔ first = second/);
    }
    if (selected.root.endsWith("the_conditional_recovery_includes_an_actual_nonstationary_state")) {
      for (const fragment of ["PosSemidef", "Matrix.trace", "propagator", "≠ coherent", "% 2", "→"])
        assert.ok(node.type.includes(fragment));
      assert.ok(selected.proofDeclarations.includes("PhysicsLogic.Philosophy.Measurement.RecordAccessContext.record_constraint_mono"));
    }
    if (selected.root.endsWith("the_missing_coherence_has_an_independent_hermitian_readout")) {
      for (const fragment of ["IsHermitian", "1 / 30", "∀", "evolved", "= 0"]) assert.ok(node.type.includes(fragment));
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "thermal-cross-hidden-coherence-mobile.png") });
    }
    if (selected.root.endsWith("the_library_rejects_full_state_recovery_from_all_cross_records")) {
      assert.match(node.type, /¬∃/);
      assert.match(node.type, /RecordDeterminesValueAt/);
      assert.ok(selected.proofDeclarations.includes("PhysicsLogic.Philosophy.Measurement.RecordAccessContext.ambiguous_record_does_not_determine_a_value"));
    }
  }
  await page.locator("#root-picker").selectOption(thermalProbeReport.primaryRoot);
  await page.locator("#inventory > summary").click();
  for (const name of ["density", "propagator", "probe", "ordered", "response", "recordAccess"]) {
    const qualified = "PhysicsLogicConsumer.ThermalProbeCompleteness." + name;
    await page.locator("#search").fill(qualified);
    await page.locator(`#inventory-list button[data-declaration="${qualified}"]`).click();
    assert.equal(await page.locator("#detail > pre").nth(1).textContent(), thermalProbeReport.nodes.find(n => n.name === qualified).body);
    await page.setViewportSize({ width: 390, height: 1100 });
    if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, `thermal-probe-${name}-mobile.png`) });
  }
  await page.locator("#root-picker").selectOption("PhysicsLogicConsumer.ThermalProbeCompleteness.the_library_excludes_thermal_certification_without_the_diagonal_restriction");
  for (const name of ["coherent", "stateOrdered", "stateReverseOrdered", "fullProbeAccess"]) {
    const qualified = "PhysicsLogicConsumer.ThermalProbeCompleteness." + name;
    await page.locator("#search").fill(qualified);
    await page.locator(`#inventory-list button[data-declaration="${qualified}"]`).click();
    assert.equal(await page.locator("#detail > pre").nth(1).textContent(), thermalProbeReport.nodes.find(n => n.name === qualified).body);
    await page.setViewportSize({ width: 390, height: 1100 });
    if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, `thermal-coherence-${name}-mobile.png`) });
  }
  await page.locator("#root-picker").selectOption("PhysicsLogicConsumer.ThermalProbeCompleteness.DescriptiveScope.the_same_record_is_complete_for_populations_but_omits_coherence");
  for (const name of ["PhysicsLogicConsumer.ThermalProbeCompleteness.entryDescription",
                     "PhysicsLogic.Philosophy.DescriptiveCompleteness.CompletenessContext"]) {
    await page.locator("#search").fill(name);
    await page.locator(`#inventory-list button[data-declaration="${name}"]`).click();
    const node = thermalProbeReport.nodes.find(n => n.name === name);
    if (typeof node.body === "string") assert.equal(await page.locator("#detail > pre").nth(1).textContent(), node.body);
    if (name.endsWith(".CompletenessContext")) assert.equal(await page.locator("#detail .field-link").count(), 2);
  }
  assert.match(await page.locator("#exercise-list").textContent(), /not an EPR reality criterion/);
  const crossNamespace = "PhysicsLogicConsumer.ThermalProbeCompleteness.CrossProbeScope.";
  for (const [name, rootName] of [["records", "the_library_rejects_full_state_recovery_from_all_cross_records"],
      ["access", "the_library_rejects_full_state_recovery_from_all_cross_records"],
      ["hidden", "the_missing_coherence_has_an_independent_hermitian_readout"],
      ["outerProbe", "the_missing_coherence_has_an_independent_hermitian_readout"]]) {
    await page.locator("#root-picker").selectOption(crossNamespace + rootName);
    await page.locator("#search").fill(crossNamespace + name);
    await page.locator(`#inventory-list button[data-declaration="${crossNamespace + name}"]`).click();
    const node = thermalProbeReport.nodes.find(n => n.name === crossNamespace + name);
    assert.equal(await page.locator("#detail > pre").nth(1).textContent(), node.body);
  }
  assert.match(await page.locator("#exercise-list").textContent(), /no physical superselection rule/);
  assert.match(await page.locator("#exercise-list").textContent(), /sequential observed outcomes/);
  console.log("Thermal probe browser checks passed: sixty exact statements, twelve exercises, positive density matrices and actual trace records, forward FDT and failed converses, calibrated population decoding, descriptive scope, exact cross-probe block recovery, nonstationary conditional identification, positive hidden coherence with zero probe means and an independent Hermitian readout, pending review.");
  const thermalCalibrationPath = resolve(root, "docs/review/ThermalProbeCalibration.html");
  await page.goto(pathToFileURL(thermalCalibrationPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const calibrationReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const calibrationNamespace = "PhysicsLogicConsumer.ThermalProbeCompleteness.Calibration.";
  assert.equal(await page.locator("#root-picker option").count(), 12);
  assert.equal(await page.locator("#exercise-list > section").count(), 4);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not at every possible temperature/);
  for (const selected of calibrationReport.roots) {
    const node = calibrationReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root.endsWith("normalized_commuting_states_are_identified_without_absolute_gain_calibration")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["positive", "normalized", "commutes", "nonzero", "matched"]);
      assert.match(node.type, /↔/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "thermal-calibration-identification-desktop.png") });
    }
    if (selected.root === calibrationReport.primaryRoot) {
      assert.match(node.type, /¬/);
      assert.match(node.type, /RecordConstrainsValueAt/);
      assert.ok(selected.proofDeclarations.includes(calibrationNamespace + "miscalibrated"));
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "thermal-calibration-ambiguity-mobile.png") });
    }
  }
  await page.locator("#root-picker").selectOption(calibrationNamespace + "all_three_complete_records_agree_despite_relative_miscalibration");
  await page.locator("#inventory > summary").click();
  for (const name of ["Configuration", "records", "detector", "drive", "alternativeGain", "miscalibrated"]) {
    const qualified = calibrationNamespace + name;
    await page.locator("#search").fill(qualified);
    await page.locator(`#inventory-list button[data-declaration="${qualified}"]`).click();
    const node = calibrationReport.nodes.find(n => n.name === qualified);
    if (name === "Configuration") {
      assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(n => n.dataset.declaration)),
        ["state", "detectorGain", "driveGain"].map(field => qualified + "." + field));
    } else {
      assert.equal(await page.locator("#detail > pre").nth(1).textContent(), node.body);
    }
    await page.setViewportSize({ width: 390, height: 1100 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (screenshots && name === "records") await page.locator("#detail").screenshot({ path: resolve(screenshots, "thermal-calibration-traces-mobile.png") });
  }
  console.log("Thermal calibration browser checks passed: twelve exact statements, four exercises, separate detector and drive operators, matched nonzero gain identification, all-time stationary ambiguity, nonzero channels, pending review.");
  const localityPath = resolve(root, "docs/review/LocalityAndAveraging.html");
  await page.goto(pathToFileURL(localityPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const localityReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const localityFramework = "PhysicsLogic.Framework.DeterministicLocalResponse.";
  const localityNamespace = "PhysicsLogicConsumer.BellLocality.Averaging.";
  assert.equal(await page.locator("#root-picker option").count(), 13);
  assert.equal(await page.locator("#exercise-list > section").count(), 4);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /does not violate a Bell inequality/);
  assert.match(await page.locator("header").textContent(), /Empty domains remain possible/);
  for (const selected of localityReport.roots) {
    const node = localityReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root.startsWith(localityFramework)) {
      assert.match(node.type, /↔/);
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      if (selected.root.endsWith("admits_local_factorization_iff_remote_setting_independence")) {
        await page.setViewportSize({ width: 1440, height: 1100 });
        if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "locality-pointwise-desktop.png") });
      }
    }
    if (selected.root.endsWith("both_operational_marginals_are_the_same_fair_law")) {
      assert.match(node.type, /Prod.fst/);
      assert.match(node.type, /Prod.snd/);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "locality-marginals-mobile.png") });
    }
    if (selected.root === localityReport.primaryRoot) {
      assert.ok(node.type.includes("¬" + localityFramework + "AdmitsLocalFactorization remotePermutation"));
      assert.ok(selected.proofDeclarations.includes(localityFramework + "admits_local_factorization_iff_pointwise_no_signalling"));
      for (const name of ["outcomeLaw", "fairCoin", "remotePermutation", "localRealization"]) {
        assert.ok(selected.declarations.includes(localityNamespace + name));
      }
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "locality-models-mobile.png") });
    }
  }
  await page.locator("#root-picker").selectOption(localityReport.primaryRoot);
  await page.locator("#inventory > summary").click();
  for (const qualified of [
    ...["LocalResponses", "BipartiteResponses"].map(name => localityFramework + name),
    ...["outcomeLaw", "fairCoin", "remotePermutation", "localRealization"].map(name => localityNamespace + name),
  ]) {
    await page.locator("#search").fill(qualified);
    await page.locator(`#inventory-list button[data-declaration="${qualified}"]`).click();
    const node = localityReport.nodes.find(n => n.name === qualified);
    if (node.isStructure) {
      assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(n => n.dataset.declaration)),
        ["left", "right"].map(field => qualified + "." + field));
    } else {
      assert.equal(await page.locator("#detail > pre").nth(1).textContent(), node.body);
    }
    await page.setViewportSize({ width: 390, height: 1100 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
  }
  console.log("Locality averaging browser checks passed: thirteen exact statements, four exercises, pointwise equivalences, actual common-law pushforwards, full marginal and joint distributions, distinct local and remote-dependent realizations, pending review.");
  const nuclearExpansionPath = resolve(root, "docs/review/NuclearExpansionControl.html");
  await page.goto(pathToFileURL(nuclearExpansionPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const nuclearReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  assert.ok(nuclearReport.roots.some(selected => selected.root ===
    "PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow.observable_matching_controls_the_complete_first_order_argument"));
  for (const name of ["pionlessRGFlow", "pionlessContactExpansionReadoutAt"]) {
    const selected = nuclearReport.nodes.find(node =>
      node.name === "PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework." + name);
    for (const coupling of ["c0", "c2"])
      assert.ok(selected.body.includes("pionlessCouplingValueAt channel framework." + coupling));
  }
  const nuclearConsumer = "PhysicsLogicConsumer.NuclearScattering.";
  const nuclearRange = nuclearConsumer + "RangeTruncation.";
  const nuclearReadout = nuclearConsumer + "ReadoutComparison.";
  const nuclearStability = nuclearConsumer + "ReadoutStability.";
  const approximationCore = "PhysicsLogic.Paradigm.ScaleAndRegime.";
  const predictiveCore = "PhysicsLogic.Philosophy.Representation.";
  const nuclearSource = "PhysicsLogic.Papers.KaplanSavageWise1998.PionlessContactExpansionReadout";
  assert.equal(await page.locator("#root-picker option").count(), 131);
  assert.equal(await page.locator("#exercise-list > section").count(), 19);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not a realization by a finite-range nuclear potential/);
  const physicsAuditLink = page.locator("header > a");
  assert.equal(await physicsAuditLink.getAttribute("href"), "../papers/KaplanSavageWise1998.html#physics-audit");
  await physicsAuditLink.click();
  assert.equal(new URL(page.url()).hash, "#physics-audit");
  const physicsAudit = page.locator("#physics-audit");
  assert.match(await physicsAudit.locator(".lead").textContent(), /not recorded human approval/);
  assert.equal(await physicsAudit.locator("#physics-audit-inputs > li").count(), 4);
  assert.equal(await physicsAudit.locator("#physics-audit-outputs > li").count(), 8);
  assert.match(await physicsAudit.locator("#physics-audit-verdict").textContent(), /no nucleon fields, pion mass/);
  assert.match(await physicsAudit.locator("#physics-audit-verdict").textContent(), /neither a bound on the physical remainder/);
  const completeFirstOrderContract = physicsAudit.locator("#complete-first-order-contract");
  assert.equal(await completeFirstOrderContract.locator('a[href$="CheckKSWCanonicalFirstOrder.lean"]').getAttribute("href"),
    "../../tests/semantic_review/CheckKSWCanonicalFirstOrder.lean");
  assert.equal(await completeFirstOrderContract.locator('a[href$="CheckKSWCompleteFirstOrder.lean"]').getAttribute("href"),
    "../../tests/semantic_review/CheckKSWCompleteFirstOrder.lean");
  for (const fragment of [/same contacts/, /actual beta derivatives/, /linearized optical theorem/,
    /finite raw leading-loop sum/, /not a count of independent semantic choices/,
    /omitted-term control remain separate/])
    assert.match(await completeFirstOrderContract.textContent(), fragment);
  const firstOrderContract = physicsAudit.locator("#first-order-contract");
  const gradedSpecification = physicsAudit.locator("#graded-scattering-specification");
  await gradedSpecification.locator("summary").click();
  for (const pattern of [/one defining equation/, /formal derivative grade/,
    /arbitrary higher interaction and amplitude tails/, /not convergence at X=1/,
    /assigned-exponent interpretation boundary/, /human approval/])
    assert.match(await gradedSpecification.textContent(), pattern);
  assert.equal(await gradedSpecification.locator('a[href$="CheckNuclearSourceExpansionDefinitions.lean"]').count(), 1);
  for (const width of [1440, 390, 320]) {
    await page.setViewportSize({ width, height: 1100 });
    assert.ok(await gradedSpecification.evaluate(section => section.scrollWidth <= section.clientWidth));
  }
  await gradedSpecification.locator("summary").click();
  const unitaryRealization = physicsAudit.locator("#unitary-first-order-realization");
  await unitaryRealization.locator("summary").click();
  for (const pattern of [/exact equivalence/, /not a new regularity assumption/,
    /complete first-order contract/, /infinite scattering length/, /zero effective range/,
    /not measured nuclear data/, /human approval/])
    assert.match(await unitaryRealization.textContent(), pattern);
  assert.equal(await unitaryRealization.locator('a[href$="CheckKSWUnitaryFirstOrder.lean"]').getAttribute("href"),
    "../../tests/semantic_review/CheckKSWUnitaryFirstOrder.lean");
  for (const width of [1440, 390, 320]) {
    await page.setViewportSize({ width, height: 1100 });
    assert.ok(await unitaryRealization.evaluate(section => section.scrollWidth <= section.clientWidth));
  }
  await unitaryRealization.locator("summary").click();
  const comparableWindow = physicsAudit.locator("#comparable-scale-chain-window");
  await comparableWindow.locator("summary").click();
  for (const pattern of [/before both μ and p/, /No assigned loop or coupling exponent/,
    /does not assert a ratio/, /No infinite-sum bound/, /human approval/])
    assert.match(await comparableWindow.textContent(), pattern);
  assert.equal(await comparableWindow.locator('a[href$="CheckKSWComparableScales.lean"]').getAttribute("href"),
    "../../tests/semantic_review/CheckKSWComparableScales.lean");
  for (const width of [1440, 390, 320]) {
    await page.setViewportSize({ width, height: 1100 });
    assert.ok(await comparableWindow.evaluate(section => section.scrollWidth <= section.clientWidth));
  }
  await comparableWindow.locator("summary").click();
  assert.equal(await firstOrderContract.locator("ol > li").count(), 4);
  assert.match(await firstOrderContract.textContent(), /without project-defined predicates/);
  assert.match(await firstOrderContract.textContent(), /All eight original outputs remain checked/);
  assert.match(await firstOrderContract.textContent(), /not from higher-order physics/);
  assert.match(await firstOrderContract.textContent(), /adds no premise/);
  assert.match(await firstOrderContract.textContent(), /not a sufficient condition for the whole EFT/);
  assert.match(await firstOrderContract.textContent(), /same observable/);
  assert.match(await firstOrderContract.textContent(), /200%/);
  assert.match(await firstOrderContract.textContent(), /not a nuclear model/);
  const msScope = page.locator("#ms-scope-boundary");
  assert.match(await msScope.textContent(), /necessary condition, not a sufficient one/);
  assert.match(await msScope.textContent(), /actual excluded pionless momentum/);
  const observableAmplitudes = physicsAudit.locator("#observable-to-amplitudes");
  assert.match(await observableAmplitudes.textContent(), /No full-amplitude scale-independence premise is used/);
  assert.match(await observableAmplitudes.textContent(), /larger unreviewed framework context/);
  const singlePDSLoop = physicsAudit.locator("#single-pds-loop");
  assert.match(await singlePDSLoop.textContent(), /derives its zero-power instance/);
  assert.match(await singlePDSLoop.textContent(), /faithful numerical readback of both sides/);
  assert.match(await singlePDSLoop.textContent(), /not a proof of nuclear applicability/);
  const compactCore = physicsAudit.locator("#compact-observable-core");
  const canonicalContact = physicsAudit.locator("#canonical-contact-family");
  assert.match(await canonicalContact.textContent(), /one existential function of scale and momentum/);
  assert.match(await canonicalContact.textContent(), /not one fewer independent physical assumption/);
  assert.match(await canonicalContact.textContent(), /common neighborhood for all scales/);
  assert.match(await canonicalContact.textContent(), /under the separate observable-matching premise/);
  assert.match(await canonicalContact.textContent(), /contact-only contract is weaker/);
  const pionBeta = page.locator("#single-pion-beta-readout");
  assert.match(await pionBeta.textContent(), /Four stored fields have been removed/);
  assert.match(await pionBeta.textContent(), /not equivalence to every old abstract representation/);
  assert.match(await pionBeta.textContent(), /not a global RG trajectory or nuclear fit/);
  const pionResidual = page.locator("#derived-pion-residual");
  const pionDiagrams = page.locator("#explicit-pion-diagrams");
  assert.match(await pionDiagrams.textContent(), /Nominal graph values are distinct from formal expansion coefficients/);
  assert.match(await pionDiagrams.textContent(), /do not establish the complete scale cancellation/);
  assert.match(await pionDiagrams.textContent(), /Finite threshold points are included/);
  const explicitLog = page.locator("#explicit-log-not-total-variation");
  assert.match(await explicitLog.textContent(), /not the total derivative of the running graph/);
  assert.match(await explicitLog.textContent(), /only when that additional variation witness is restored/);
  assert.match(await explicitLog.textContent(), /does not realize the open-domain graded route/);
  const pionJet = page.locator("#graded-pion-calculation");
  const coefficientInterface = page.locator("#coefficient-data-interface");
  assert.match(await coefficientInterface.textContent(), /projected from existing data/);
  assert.match(await coefficientInterface.textContent(), /including singlet identity/);
  assert.match(await coefficientInterface.textContent(), /only the leading and first-correction coefficients/);
  assert.match(await coefficientInterface.textContent(), /arbitrary changes above n=1/);
  assert.match(await coefficientInterface.textContent(), /changing the rest of the adapter/);
  assert.match(await coefficientInterface.textContent(), /78 fields are not removed/);
  const scatteringReadout = page.locator("#retained-scattering-readout");
  assert.match(await scatteringReadout.textContent(), /first phase increment varies/);
  assert.match(await scatteringReadout.textContent(), /No additional phase data or physical premises/);
  assert.match(await scatteringReadout.textContent(), /not threshold evaluations/);
  assert.match(await scatteringReadout.textContent(), /Human semantic approval remains pending/);
  const scaleSampling = page.locator("#calibrated-scale-sampling");
  assert.match(await scaleSampling.textContent(), /two distinct physical scale values/);
  assert.match(await scaleSampling.textContent(), /Two labels at the same physical scale cannot detect scale dependence/);
  assert.match(await scaleSampling.textContent(), /its full former existential contract/);
  assert.match(await scaleSampling.textContent(), /human semantic review remain open obligations/);
  assert.match(await pionJet.textContent(), /no longer imports both cancellation verdicts/);
  assert.match(await pionJet.textContent(), /not exact nominal equations/);
  assert.match(await pionJet.textContent(), /D\u22600 follows from real coupling data and p>0/);
  assert.match(await pionJet.textContent(), /still explicitly excludes a threshold pole/);
  assert.match(await pionJet.textContent(), /Absorption is not omission/);
  assert.match(await pionJet.textContent(), /no single mass-independent shift/);
  assert.match(await pionJet.textContent(), /source route no longer accepts a separate interpretation premise/);
  assert.match(await pionJet.textContent(), /They do not prove Nijmegen fit quality or omitted-term control/);
  assert.match(await pionJet.textContent(), /larger 78-field adapter/);
  const coefficientCompleteness = page.locator("#coefficient-completeness");
  assert.match(await coefficientCompleteness.textContent(), /throughout the represented scale family/);
  assert.match(await coefficientCompleteness.textContent(), /not an unconditional equivalence/);
  assert.match(await coefficientCompleteness.textContent(), /Graph identification/);
  const nominalMass = page.locator("#constructed-nominal-mass");
  assert.match(await nominalMass.textContent(), /one duplicated scalar is removed/);
  assert.match(await nominalMass.textContent(), /Nominal and graded contact functions remain distinct/);
  const scaleImageDescription = page.locator("#canonical-scale-image");
  assert.match(await scaleImageDescription.textContent(), /actual image of its subtraction-scale map/);
  assert.match(await scaleImageDescription.textContent(), /entire former contract/);
  assert.match(await scaleImageDescription.textContent(), /Openness and connectedness remain explicit inputs/);
  assert.match(await scaleImageDescription.textContent(), /does not say finite samples cannot disagree/);
  const retainedInsertionDescription = page.locator("#retained-insertion-obstruction");
  assert.match(await retainedInsertionDescription.textContent(), /no longer imports a separate negated suppression relation/);
  assert.match(await retainedInsertionDescription.textContent(), /Both order-label assignments remain imported/);
  assert.match(await retainedInsertionDescription.textContent(), /not a numerical lower bound at every scale/);
  assert.match(await retainedInsertionDescription.textContent(), /identical with\/without coefficients at/);
  const relativeOrderDescription = page.locator("#relative-order-countermodel");
  assert.match(await relativeOrderDescription.textContent(), /both the leading coefficient L and the insertion difference V are nonzero/);
  assert.match(await relativeOrderDescription.textContent(), /not with the Q0 pion exchange/);
  assert.match(await relativeOrderDescription.textContent(), /Four old declarations/);
  assert.match(await relativeOrderDescription.textContent(), /no new physical record or predicate/);
  const fitConstantsDescription = page.locator("#constructed-fit-constants");
  assert.match(await fitConstantsDescription.textContent(), /equality of the entire old and constructed jets/);
  assert.match(await fitConstantsDescription.textContent(), /complete former readback is recovered/);
  assert.match(await fitConstantsDescription.textContent(), /without changing the Fit\/real-scale indexing/);
  assert.match(await pionJet.textContent(), /Both remain unreviewed/);
  const actualFitControl = page.locator("#actual-fit-countermodel");
  assert.match(await actualFitControl.textContent(), /equal leading and first coefficients for every positive momentum/);
  assert.match(await actualFitControl.textContent(), /not five independent physical assumptions/);
  assert.match(await actualFitControl.textContent(), /not a nuclear fit or an RG trajectory/);
  assert.equal(await pionJet.locator('a[href="../review/PionCounterterm.html"]').count(), 2);
  assert.equal(await coefficientInterface.locator('a[href="../review/PionCounterterm.html"]').count(), 1);
  assert.match(await pionResidual.textContent(), /residual is derived; its order is not/);
  assert.match(await pionResidual.textContent(), /Bookkeeping is not a truncation estimate/);
  assert.match(await compactCore.textContent(), /existing five-field flow/);
  assert.match(await compactCore.textContent(), /Unitary-limit boundary/);
  assert.match(await compactCore.textContent(), /not a=0/);
  assert.match(await compactCore.textContent(), /still explicitly requires finite nonzero a/);
  assert.match(await compactCore.textContent(), /retains all four of its original outputs/);
  assert.match(await compactCore.textContent(), /not counts of independent physical assumptions/);
  assert.equal(await compactCore.locator("ol > li").count(), 4);
  const sharedCoupledKinematics = page.locator("#shared-coupled-kinematics");
  await sharedCoupledKinematics.locator("summary").click();
  assert.match(await sharedCoupledKinematics.textContent(), /two unrestricted kinematic representation flags have been removed/);
  assert.match(await sharedCoupledKinematics.textContent(), /matrix equality remains an input/);
  assert.match(await sharedCoupledKinematics.textContent(), /S minus identity is now derived/);
  assert.match(await sharedCoupledKinematics.textContent(), /normalization alone does not determine phases/);
  const coupledNormalization = page.locator("#derived-coupled-normalization");
  assert.match(await coupledNormalization.textContent(), /selected channel\/order contract without imposing conditions elsewhere/);
  assert.match(await coupledNormalization.textContent(), /nonzero-amplitude diagnostic satisfies normalization but fails the phase relation/);
  const coupledAccuracy = page.locator("#relative-coupled-accuracy");
  assert.match(await coupledAccuracy.textContent(), /Common phase degree is not relative accuracy/);
  assert.match(await coupledAccuracy.textContent(), /post-calibration prediction now uses degree 1/);
  assert.match(await coupledAccuracy.textContent(), /rejecting uniform relative next-to-leading accuracy/);
  assert.match(await coupledAccuracy.textContent(), /not a momentum Taylor order at fixed pion mass/);
  const coupledCoverage = page.locator("#cumulative-coupled-coverage");
  assert.match(await coupledCoverage.textContent(), /every lower degree/);
  assert.match(await coupledCoverage.textContent(), /not certified physical correctness/);
  assert.match(await coupledCoverage.textContent(), /does not set that coefficient to zero/);
  assert.match(await coupledCoverage.textContent(), /exactly when it was downward closed/);
  assert.match(await sharedCoupledKinematics.textContent(), /eight stored fields/);
  assert.match(await sharedCoupledKinematics.textContent(), /not intervals explicitly stated in the paper/);
  assert.match(await sharedCoupledKinematics.textContent(), /proof never divides by p/);
  assert.match(await sharedCoupledKinematics.textContent(), /Zero momentum remains allowed/);
  assert.match(await sharedCoupledKinematics.textContent(), /Phase-branch selection and nuclear applicability remain external/);
  for (const width of [1440, 390, 320]) {
    await page.setViewportSize({ width, height: 1100 });
    assert.ok(await sharedCoupledKinematics.evaluate(section => section.scrollWidth <= section.clientWidth));
  }
  await sharedCoupledKinematics.locator("summary").click();
  await physicsAudit.locator("#physics-audit-specification > summary").click();
  for (const width of [1440, 390, 320]) {
    await page.setViewportSize({ width, height: 1100 });
    assert.equal(await physicsAudit.locator("#physics-audit-inputs").isVisible(), true);
    assert.equal(await physicsAudit.locator("#physics-audit-outputs").isVisible(), true);
    assert.ok(await physicsAudit.evaluate(section => section.scrollWidth <= section.clientWidth));
    assert.ok(await observableAmplitudes.evaluate(section => section.scrollWidth <= section.clientWidth));
    assert.ok(await singlePDSLoop.evaluate(section => section.scrollWidth <= section.clientWidth));
    assert.ok(await compactCore.evaluate(section => section.scrollWidth <= section.clientWidth));
    assert.ok(await firstOrderContract.evaluate(section => section.scrollWidth <= section.clientWidth));
    assert.ok(await completeFirstOrderContract.evaluate(section => section.scrollWidth <= section.clientWidth));
  }
  for (const link of await physicsAudit.locator("a").all()) {
    const target = new URL(await link.getAttribute("href"), page.url());
    assert.equal(target.protocol, "file:");
    assert.ok((await readFile(fileURLToPath(target), "utf8")).length > 0);
  }
  await physicsAudit.locator("#physics-audit-specification > summary").click();
  await page.setViewportSize({ width: 1440, height: 1100 });
  if (screenshots) await physicsAudit.screenshot({ path: resolve(screenshots, "ksw-physics-assessment-desktop.png") });
  if (screenshots) await observableAmplitudes.screenshot({ path: resolve(screenshots, "ksw-observable-amplitudes-desktop.png") });
  if (screenshots) await singlePDSLoop.screenshot({ path: resolve(screenshots, "ksw-single-pds-loop-desktop.png") });
  if (screenshots) await compactCore.screenshot({ path: resolve(screenshots, "ksw-compact-core-desktop.png") });
  await page.setViewportSize({ width: 390, height: 1100 });
  if (screenshots) await physicsAudit.screenshot({ path: resolve(screenshots, "ksw-physics-assessment-mobile.png") });
  if (screenshots) await observableAmplitudes.screenshot({ path: resolve(screenshots, "ksw-observable-amplitudes-mobile.png") });
  if (screenshots) await singlePDSLoop.screenshot({ path: resolve(screenshots, "ksw-single-pds-loop-mobile.png") });
  if (screenshots) await compactCore.screenshot({ path: resolve(screenshots, "ksw-compact-core-mobile.png") });
  const observableRG = page.locator("#observable-rg");
  assert.match(await observableRG.textContent(), /R\(p\)\/p² → 0/);
  assert.match(await observableRG.textContent(), /with μ held fixed/);
  assert.match(await observableRG.textContent(), /is not equivalent to the old one/);
  assert.match(await observableRG.textContent(), /Human semantic review is pending/);
  for (const width of [1440, 390, 320]) {
    await page.setViewportSize({ width, height: 1100 });
    const target = new URL(page.url());
    target.hash = "observable-rg";
    await page.goto(target.href);
    await observableRG.evaluate(section => section.scrollIntoView({ block: "start" }));
    assert.ok(await observableRG.evaluate(section => section.scrollWidth <= section.clientWidth));
    assert.ok((await observableRG.boundingBox()).y >= (await page.locator(".toc").boundingBox()).height);
    if (screenshots && width !== 320) await page.screenshot({
      path: resolve(screenshots, `ksw-observable-rg-${width === 1440 ? "desktop" : "mobile"}.png`) });
  }
  await page.goto(pathToFileURL(nuclearExpansionPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  for (const selected of nuclearReport.roots) {
    const node = nuclearReport.nodes.find(item => item.name === selected.root);
    if (selected.root === "PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.canonical_contact_coefficients_iff_values") {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["observable", "nonpole"]);
      for (const fragment of ["↔", "-1 / (phase q + mu)", "inverseLength - mu ≠ 0",
        "g0 = 1 / (inverseLength - mu)", "g1 = rangeCoefficient / (inverseLength - mu) ^ 2"])
        assert.ok(node.type.includes(fragment), fragment);
    }
    if (selected.root === "PhysicsLogic.Papers.KaplanSavageWise1998.ContactChains.comparable_matching_window_controls_actual_chains") {
      assert.deepEqual(new Set(selected.declarations), new Set([selected.root,
        "PhysicsLogic.Papers.KaplanSavageWise1998.ContactChains.amplitude"]));
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["cutoffPositive", "windowFeasible", "ratioBelowOne", "boundNonnegative", "comparability",
          "natural", "leading", "matching"]);
      for (const fragment of ["p ≤ c * mu", "mu ≤ c * p", "g mu", "c + 1", "c * (1 + rho)"])
        assert.ok(node.type.includes(fragment), fragment);
      for (const fragment of ["couplingOrder", "loopOrder", "InterpretsContactCountingAt"])
        assert.ok(!node.type.includes(fragment), fragment);
    }
    if (selected.root === "PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow.observable_family_controls_running_and_resummed_terms") {
      assert.equal(selected.declarations.length, 19);
      assert.ok(selected.declarations.includes("PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow"));
      assert.ok(!selected.declarations.some(name => name.includes("NuclearScatteringFramework")));
      assert.ok(!selected.proofDeclarations.some(name => name.includes("NuclearScatteringFramework")));
      assert.match(node.type, /ExactBetaDerivativesAt/);
      assert.match(node.type, /leading correction/);
    }
    await page.locator("#root-picker").selectOption(selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === nuclearReport.primaryRoot) {
      const flow = "PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow";
      assert.equal(selected.root, flow + ".observable_matching_realizes_a_controlled_resummation_window");
      assert.deepEqual(new Set(selected.declarations), new Set([selected.root, flow,
        ...["mk", "mass", "inverseScatteringLength", "effectiveRange", "c0", "c2"].map(name => flow + "." + name)]));
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["physical", "observable", "couplings", "cutoffPositive", "naturalRange", "ratioPositive", "comparability",
          "loopWindow", "precisionPositive", "precisionBelowOne", "scaleSeparation"]);
      for (const fragment of ["∃ p mu", "p ≤ c * mu", "mu ≤ c * p", "rho ^ 2 + 2 * c * rho ≤ 1",
        "HasDerivAt", "Complex.normSq", "correction.im", "star leading", "‖correction‖ < epsilon * ‖leading‖",
        "‖leading‖ ≤ ‖loopSum - leading‖"])
        assert.ok(node.type.includes(fragment), fragment);
    }
    if (selected.root === "PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow.observable_matching_controls_the_complete_first_order_argument") {
      const flow = "PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow";
      assert.equal(selected.root, flow + ".observable_matching_controls_the_complete_first_order_argument");
      assert.deepEqual(new Set(selected.declarations), new Set([selected.root, flow,
        ...["mk", "mass", "inverseScatteringLength", "effectiveRange", "c0", "c2"].map(name => flow + "." + name)]));
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["physical", "observable", "couplings", "positive", "cutoffPositive", "naturalRange"]);
      assert.ok(!node.statement.binders.some(b => b.name === "contact"));
      assert.ok(node.statement.binders.find(b => b.name === "couplings").type.includes("-1 / (phase q + mu)"));
      for (const fragment of ["HasDerivAt", "Complex.normSq", "correction.im", "star leading",
        "loopSum", "1 + rho", "1 - rho"])
        assert.ok(node.type.includes(fragment), fragment);
      for (const fragment of ["EquationElevenAt", "HasFirstTwoCoefficients", "InterpretsContactCountingAt",
        "couplingScalingEstablished", "PowerSeries", "pionlessContactOrderAt"])
        assert.ok(!node.type.includes(fragment), fragment);
      assert.ok(selected.proofDeclarations.includes(flow + ".observable_family_derives_equation_eleven"));
      assert.ok(selected.proofDeclarations.includes(
        "PhysicsLogic.Framework.ElasticSWave.first_order_truncation_has_quadratic_optical_defect"));
    }
    if (selected.root === "PhysicsLogic.Papers.KaplanSavageWise1998.ContactChains.observable_matching_separates_loop_and_derivative_expansions") {
      assert.equal(selected.root, "PhysicsLogic.Papers.KaplanSavageWise1998.ContactChains.observable_matching_separates_loop_and_derivative_expansions");
      assert.deepEqual(new Set(selected.declarations), new Set([selected.root,
        "PhysicsLogic.Framework.EffectiveRangeExpansion.approach"]));
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["positive", "belowCutoff", "window", "ratioBelowOne", "observable", "couplings",
          "inverseAmplitude", "natural", "localEquations"]);
      for (const fragment of ["PowerSeries", "List", "higherInverseAmplitudeJet", "last"])
        assert.ok(!node.type.includes(fragment), fragment);
      for (const fragment of ["loopCut + 1", "1 + rho ≤", "bound * p < cutoff", "↑parameter ^ 2"])
        assert.ok(node.type.includes(fragment), fragment);
    }
    if (selected.root === "PhysicsLogic.Papers.KaplanSavageWise1998.ContactChains.matching_and_local_equations_control_the_pionless_expansion") {
      const chains = "PhysicsLogic.Papers.KaplanSavageWise1998.ContactChains.";
      assert.equal(selected.root, chains + "matching_and_local_equations_control_the_pionless_expansion");
      assert.deepEqual(new Set(selected.declarations), new Set([selected.root, chains + "amplitude",
        "PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients",
        "PhysicsLogic.Framework.EffectiveRangeExpansion.approach"]));
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["firstCorrectionRetained", "positive", "belowCutoff", "window",
          "ratioBelowOne", "observable", "couplings", "inverseAmplitude",
          "higherInverseAmplitudeJet", "natural", "localEquations"]);
      for (const fragment of ["cutoff", "List.replicate", "vertices.length - 1", "bound * p < cutoff",
        "correctionAmplitude", "Complex.I", "loopCut + 1", "1 + rho ≤"])
        assert.ok(node.type.includes(fragment), fragment);
      assert.ok(selected.proofDeclarations.includes(
        "PhysicsLogic.Framework.ElasticSWave.matched_contacts_bound_the_relative_range_insertion"));
      for (const name of ["chain_evaluation_iff_tree_and_pds_composition",
        "local_interaction_equations_iff_source_amplitudes",
        "local_equations_iff_quadratic_scattering_residual",
        "finite_leading_sum_has_exact_error",
        "matching_obstructs_finite_leading_loop_approximation"])
        assert.ok(selected.proofDeclarations.includes(chains + name), name);
      assert.ok(!selected.proofDeclarations.includes(chains + "every_finite_loop_cut_misses_a_leading_chain"));
      assert.ok(node.type.includes("∀ (parameter : ℝ)"));
      assert.ok(node.type.includes("↑parameter ^ 2"));
      assert.ok(node.type.includes("PowerSeries.coeff"));
      assert.ok(selected.proofDeclarations.includes(
        "PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.finite_inverse_amplitude_jet_iff_matching"));
      assert.ok(selected.proofDeclarations.includes(
        "PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.observable_coefficients_determine_contact_matching"));
      for (const fragment of ["2 ≤ n", "phase", "contact", "HasFirstTwoCoefficients"])
        assert.ok(node.type.includes(fragment), fragment);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "ksw-matched-argument-desktop.png") });
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "ksw-matched-argument-mobile.png") });
    }
    if (selected.root.endsWith(".matched_running_values_control_resummation_and_first_correction")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["values", "positive", "positiveScale", "cutoffPositive", "ratioBelowOne", "window",
          "naturalRange", "localEquations"]);
      assert.ok(!selected.declarations.some(name => name.includes("NuclearScatteringFramework")));
      assert.ok(!selected.declarations.some(name => name.includes("SemanticContext")));
      for (const fragment of ["NonpoleAt mu", "1 + rho", "bound * p < cutoff", "n + 1"])
        assert.ok(node.type.includes(fragment), fragment);
    }
    if (selected.root.endsWith(".diagram_interpretation_derives_mixed_treatments")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["contactOrders", "loopScaling", "interpretation"]);
      for (const fragment of ["resummedAt", "perturbativeAt", "retainedThrough", "contributesAt"])
        assert.ok(node.type.includes(fragment), fragment);
      const interpretation = nuclearReport.nodes.find(n => n.name.endsWith(".InterpretsContactCountingAt"));
      assert.ok(interpretation.body.includes("momentumOrder couplingOrder loopOrder"));
      assert.ok(interpretation.body.includes("couplingOrder n + 2 * ↑n = q"));
      assert.ok(!interpretation.body.includes("momentumOrder couplingOrder loopOrder vertices = q"));
      assert.equal(interpretation.body.split("q ≤ 0").length - 1, 2);
      assert.ok(interpretation.body.includes("bound < List.count n vertices"));
      assert.ok(interpretation.body.includes("List.count n vertices ≤ bound"));
      assert.ok(!interpretation.body.includes("List.length"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "ksw-treatment-bridge-desktop.png") });
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "ksw-treatment-bridge-mobile.png") });
    }
    if (selected.root.endsWith(".finite_matching_jet_derives_enhanced_contact_bounds")) {
      const premises = node.statement.binders.filter(b => b.hypothesis).map(b => b.name);
      for (const name of ["muPositive", "cutoffPositive", "belowCutoff", "inverseLengthWindow",
        "ratioBelowOne", "boundNonnegative", "leading", "matching", "natural"])
        assert.ok(premises.includes(name), name);
      assert.deepEqual(selected.declarations, [selected.root]);
      for (const fragment of ["n < last", "j ≤ last", "2 * j - 1", "mu ^ (n + 1)"])
        assert.ok(node.type.includes(fragment), fragment);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "ksw-finite-matching-desktop.png") });
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "ksw-finite-matching-mobile.png") });
    }
    if (selected.root.endsWith(".a_fixed_matching_jet_controls_a_nonempty_scale_window")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["cutoffPositive", "windowFeasible", "ratioBelowOne", "boundNonnegative",
          "natural", "leading", "matching"]);
      assert.ok(node.type.includes("∃ mu"));
      assert.deepEqual(selected.declarations, [selected.root]);
    }
    if (selected.root.endsWith(".equation_eleven_classifies_nonconstant_couplings")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["solution"]);
      for (const fragment of ["flow.c0 left ≠ flow.c0 right", "flow.c2 left ≠ flow.c2 right",
        "flow.effectiveRange ≠ 0", "flow.NonpoleAt left", "flow.NonpoleAt right", "0 < left", "0 < right"])
        assert.ok(node.type.includes(fragment), fragment);
      const exercise = nuclearReport.reviewExercises.find(item => item.id === "running-window");
      assert.match(exercise.question, /not an equivalence to that old contract/);
      assert.match(exercise.question, /arbitrary sampled Scale type/);
      assert.match(exercise.question, /Arbitrary values at the excluded pole cannot witness running/);
    }
    if (selected.root.endsWith(".scale_window_derives_first_two_contact_bounds")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["solution", "positive", "ratioBelowOne", "window"]);
      for (const fragment of ["|flow.inverseScatteringLength|", "|flow.effectiveRange|", "1 - rho"])
        assert.ok(node.type.includes(fragment), fragment);
      const flow = "PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow";
      assert.deepEqual(nuclearReport.nodes.find(n => n.name === flow).fields.map(f => f.name),
        ["mass", "inverseScatteringLength", "effectiveRange", "c0", "c2"].map(n => flow + "." + n));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "ksw-running-window-desktop.png") });
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "ksw-running-window-mobile.png") });
    }
    if (selected.root.endsWith(".real_contact_bubble_formula_has_unitary_source_normalization")) {
      assert.equal(selected.root,
        "PhysicsLogic.Papers.KaplanSavageWise1998.real_contact_bubble_formula_has_unitary_source_normalization");
      assert.deepEqual(selected.declarations, [selected.root]);
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["_positiveMass", "_nonnegativeMomentum", "realContact", "nonpole", "formula"]);
      for (const fragment of ["contact.im = 0", "Complex.I * amplitude", "4 * Real.pi", "2 * Real.pi"])
        assert.ok(node.type.includes(fragment), fragment);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "ksw-pointwise-argument-desktop.png") });
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "ksw-pointwise-argument-mobile.png") });
    }
    if (selected.root === nuclearRange + "a_physical_phase_remainder_needs_its_own_error_budget") {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["hierarchy", "admissible", "phaseControl"]);
      assert.ok(node.type.includes("phaseError / data.momentum ^ 2"));
      assert.ok(selected.proofDeclarations.includes("PhysicsLogic.Framework.ElasticSWave.real_inverse_range_shift_has_relative_quadratic_error"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "nuclear-error-budget-desktop.png") });
    }
    if (selected.root.endsWith(".nonvacuous_elastic_s_wave_iff_explicit_amplitude")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis), []);
      assert.ok(node.type.includes("Complex.I"));
      const compact = nuclearReport.nodes.find(item => item.name.endsWith(".NonvacuousElasticSWaveAt"));
      assert.ok(compact.body.includes("0 < momentum"));
      assert.ok(!compact.body.includes("ElasticUnitaryAt"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "elastic-compact-specification-desktop.png") });
    }
    if (selected.root === nuclearConsumer + "zero_contact_is_unitary_but_outside_the_finite_inverse_range_chart") {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["positive"]);
      assert.ok(node.type.includes("¬∃"));
      assert.ok(node.type.includes("contactAmplitude 0 scale momentum = 0"));
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "elastic-zero-chart-boundary-mobile.png") });
    }
    if (selected.root === nuclearRange + "two_low_energy_coefficients_and_unitarity_do_not_bound_the_omitted_terms") {
      assert.equal(node.localStatementContext.entries[0].name, "phase");
      assert.equal(node.localStatementContext.entries[0].defined, true);
      assert.match(node.localStatementContext.entries[0].value, /33 \*/);
      assert.match(node.localStatementContext.entries[0].value, /momentum \^ 4/);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "nuclear-omitted-polynomial-mobile.png") });
    }
    if (selected.root === predictiveCore + "empirical_equivalence_iff_readout_equivalence_of_separating_predictions") {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["separates"]);
      assert.match(node.type, /context\.predicts left observable leftValue/);
      assert.match(node.type, /context\.predicts right observable rightValue/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "predictive-readout-reflection-desktop.png") });
    }
    if (selected.root === nuclearReadout + "a_nonnegative_branch_makes_cross_section_agreement_reflective") {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["branch"]);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "scattering-readout-branch-mobile.png") });
    }
    if (selected.root === nuclearReadout + "elastic_cross_section_equivalence_does_not_determine_complex_amplitudes") {
      assert.deepEqual(node.localStatementContext.entries.map(entry => entry.name),
        ["left", "right", "band", "sector", "readout"]);
      assert.match(node.type, /NonvacuousElasticSWaveAt/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "scattering-readout-ambiguity-mobile.png") });
    }
    if (selected.root === approximationCore + "controlled_approximation_iff_explicit_prediction_matches") {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      for (const fragment of ["validAt approximate regime", "validAt target regime", "∃ observable targetValue",
        "∀ (targetValue", "∃ approximateValue", "agreesWithin accuracy approximateValue targetValue"])
        assert.ok(node.type.replace(/\s+/g, " ").includes(fragment), fragment);
    }
    if (selected.root === predictiveCore + "active_prediction_sector_iff_value_readout") {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      assert.match(node.type, /ActivePredictionSectorAt/);
      assert.match(node.type, /↔/);
    }
    if (selected.root === nuclearReadout + "all_three_readouts_have_the_same_active_momentum_sector") {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      assert.match(node.type, /sector momentum ∧ momentum ∈ band/);
      assert.ok(node.proofReferences.includes(predictiveCore + "active_prediction_sector_iff_value_readout"));
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "prediction-activity-readouts-desktop.png") });
    }
    if (selected.root === nuclearReadout + "active_totalized_readouts_do_not_establish_physical_validity") {
      assert.deepEqual(node.localStatementContext.entries.map(entry => entry.name), ["phase", "band", "sector"]);
      assert.equal(node.localStatementContext.entries[1].value, "{0}");
      assert.match(node.type, /¬phaseApproximationContext.validity.validAt/);
      assert.match(node.type, /¬amplitudeApproximationContext.validity.validAt/);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "prediction-activity-invalid-domain-mobile.png") });
    }
    if (selected.root === nuclearStability + "inverse_amplitude_functions_converge_uniformly_on_the_positive_band") {
      assert.match(node.type, /∃ cutoff/);
      assert.match(node.type, /Set.Ioc 0 1/);
    }
    if (selected.root === nuclearStability + "the_moving_momentum_exposes_the_amplitude_error") {
      assert.match(node.type, /1 \/ \(2 \* shift\)/);
      assert.match(node.type, /reducedAmplitude shift shift/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "scattering-moving-momentum-mobile.png") });
    }
    if (selected.root === nuclearStability + "uniform_phase_control_and_unitarity_do_not_give_uniform_amplitude_control") {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["positive", "atMostOne"]);
      for (const fragment of ["NonvacuousElasticSWaveAt", "¬amplitudeApproximationContext.ControlledApproximation", "1 / 4"])
        assert.ok(node.type.includes(fragment), fragment);
    }
    if (selected.root === nuclearStability + "a_positive_momentum_floor_restores_uniform_amplitude_convergence") {
      assert.match(node.type, /0 < floor/);
      assert.match(node.type, /Set.Icc floor 1/);
      assert.match(node.type, /∃ cutoff/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "scattering-uniform-cutoff-desktop.png") });
    }
    if (selected.root.endsWith(".controlled_amplitude_approximation_recovers_the_phase")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["controlled", "lowerPositive", "conditioned"]);
      assert.match(node.type, /error \/ lowerAmplitude \^ 2/);
      assert.match(node.type, /sector momentum/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "scattering-conditioned-inverse-desktop.png") });
    }
    if (selected.root === nuclearStability + "bounded_phase_values_on_a_fixed_band_allow_stable_inverse_recovery") {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["controlled", "bounded"]);
      assert.match(node.type, /9 \* error/);
      assert.match(node.type, /Set.Icc 1 2/);
    }
    if (selected.root === nuclearStability + "exact_unitarity_and_a_positive_momentum_floor_do_not_control_inverse_recovery") {
      for (const fragment of ["∀ (tolerance", "∃ large", "Set.Icc 1 2", "NonvacuousElasticSWaveAt",
        "¬phaseApproximationContext.ControlledApproximation"]) assert.ok(node.type.includes(fragment), fragment);
      await page.setViewportSize({ width: 320, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "scattering-small-amplitude-obstruction-mobile.png") });
    }
  }
  await page.locator("#inventory > summary").click();
  for (const [selected, names] of [
    [nuclearSource + ".equation_thirteen_has_actual_reduced_amplitudes",
      [nuclearSource, nuclearSource + ".EquationThirteenAt"]],
    [nuclearRange + "a_physical_phase_remainder_needs_its_own_error_budget",
      [nuclearConsumer + "LowEnergyData", nuclearConsumer + "LowEnergyData.LowEnergyHierarchyAt"]],
    [approximationCore + "controlled_approximation_iff_explicit_prediction_matches",
      [approximationCore + "ApproximationContext", approximationCore + "ValidityContext",
       approximationCore + "ApproximationContext.ActiveTargetSectorAt", predictiveCore + "PredictionContext.ActivePredictionSectorAt"]],
  ]) {
    await page.locator("#root-picker").selectOption(selected);
    for (const qualified of names) {
      await page.locator("#search").fill(qualified);
      await page.locator(`#inventory-list button[data-declaration="${qualified}"]`).click();
      const node = nuclearReport.nodes.find(n => n.name === qualified);
      if (node.isStructure) {
        const fields = {
          [nuclearSource]: ["mass", "momentum", "subtractionScale", "leadingCoupling",
            "derivativeCoupling", "leadingAmplitude", "derivativeInsertionAmplitude"],
          [nuclearConsumer + "LowEnergyData"]: ["inverseScatteringLength", "effectiveRange", "momentum", "referenceShortDistanceLength"],
          [approximationCore + "ApproximationContext"]: ["predictions", "validity", "agreesWithin"],
          [approximationCore + "ValidityContext"]: ["validAt"],
        }[qualified];
        assert.ok(fields, qualified);
        assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(n => n.dataset.declaration)),
          fields.map(field => qualified + "." + field));
      } else {
        assert.equal(await page.locator("#detail > pre").nth(1).textContent(), node.body);
        if (qualified === approximationCore + "ApproximationContext.ActiveTargetSectorAt") {
          assert.match(node.body, /context.predictions.ActivePredictionSectorAt/);
          assert.ok(node.dependencies.includes(predictiveCore + "PredictionContext.ActivePredictionSectorAt"));
          assert.ok(!node.body.includes("∃"));
        }
      }
      if (qualified === nuclearSource + ".EquationThirteenAt") {
        for (const name of ["contactAmplitude", "contactInsertionAmplitude", "bubbleDenominator"])
          assert.ok(!node.body.includes(name));
        for (const fragment of ["PowerSeries.C readout.leadingReducedAmplitude",
          "PowerSeries.C readout.correctionReducedAmplitude", "scaledInsertion", "n ≤ 1"])
          assert.ok(node.body.includes(fragment));
        await page.setViewportSize({ width: 1440, height: 1100 });
        if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "nuclear-source-insertion-desktop.png") });
      }
    }
  }
  console.log("Nuclear expansion browser checks passed: 131 exact statements, nineteen exercises, derived nonrelativistic energy with complete readout preservation, connected observable matching and actual running derivatives, first-order unitarity and finite-loop error, one graded scattering equation preserving the local interaction contract, arbitrary higher tails, dimensionful source-formula equivalence, actual finite-chain bounds and derived relative insertion control, assigned-order treatment interpretation, zero-range and pole boundaries, predictive readouts and inverse conditioning, all displayed specifications and pending review.");
  await page.locator("#root-picker").selectOption(nuclearReport.primaryRoot);
  await page.locator("#comparison-panel > summary").click();
  const alteredInterpretation = structuredClone(nuclearReport);
  const changedScope = '<img src=x onerror="globalThis.physicslogicInterpretationProbe=1">Synthetic changed physical scope';
  alteredInterpretation.interpretationContext.scope = changedScope;
  const uploadInterpretation = async report => {
    await page.locator("#baseline-file").setInputFiles({ name: "interpretation-fixture.json", mimeType: "application/json",
      buffer: Buffer.from(JSON.stringify({ format: "physicslogic-review-extraction", version: 1, report })) });
    await page.waitForSelector(".comparison-interpretation");
  };
  await uploadInterpretation(alteredInterpretation);
  assert.match(await page.locator("#comparison-status").textContent(), /0 changed specifications, 0 readable-form-only/);
  const interpretationChange = page.locator(".comparison-interpretation");
  await interpretationChange.locator("summary").click();
  assert.deepEqual(await interpretationChange.locator('section[data-path="scope"] pre').allTextContents(),
    [changedScope, nuclearReport.interpretationContext.scope]);
  assert.equal(await interpretationChange.locator("img").count(), 0);
  assert.equal(await page.evaluate(() => globalThis.physicslogicInterpretationProbe), undefined);
  assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
  for (const [width, label] of [[1440, "desktop"], [390, "mobile"]]) {
    await page.setViewportSize({ width, height: 1100 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    if (screenshots) await interpretationChange.screenshot({ path: resolve(screenshots, "interpretation-change-" + label + ".png") });
  }
  alteredInterpretation.sourceFiles[alteredInterpretation.interpretationContext.source_file] = "a".repeat(64);
  await uploadInterpretation(alteredInterpretation);
  await page.waitForSelector(".comparison-sources");
  assert.ok((await page.locator(".comparison-sources").textContent()).includes(nuclearReport.interpretationContext.source_file));
  const oldContextless = structuredClone(nuclearReport); delete oldContextless.interpretationContext;
  await uploadInterpretation(oldContextless);
  await page.waitForSelector('.comparison-interpretation section[data-path=""]', { state: "attached" });
  await page.locator(".comparison-interpretation summary").click();
  assert.match(await page.locator(".comparison-interpretation").textContent(), /Absent/);
  await page.locator("#clear-comparison").click();
  assert.equal(await page.locator(".comparison-interpretation").count(), 0);
  assert.deepEqual(await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent).nodes.map(item => item.review)),
    nuclearReport.nodes.map(item => item.review));
  console.log("Interpretation-version browser checks passed: unchanged Lean specifications with changed physical scope, linked-edition changes, missing earlier context, exact inert text, pending review preserved, desktop/mobile layout.");
  const densityGaugePath = resolve(root, "docs/review/DensityPotentialGauge.html");
  await page.setViewportSize({ width: 1440, height: 1100 });
  await page.goto(pathToFileURL(densityGaugePath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const gaugeReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const gaugePrefix = "PhysicsLogicConsumer.CondensedMatter.DensityVariational.";
  assert.equal(await page.locator("#root-picker option").count(), 15);
  assert.equal(await page.locator("#exercise-list > section").count(), 5);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not a continuum Coulomb proof/);
  for (const selected of gaugeReport.roots) {
    await page.locator("#root-picker").selectOption(selected.root);
    const node = gaugeReport.nodes.find(n => n.name === selected.root);
    assert.equal(await page.locator("#detail > pre").first().textContent(), node.type);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    await page.locator("#explicit").check();
    assert.equal(await page.locator("#detail > pre").first().textContent(), node.explicitType);
    await page.locator("#explicit").uncheck();
    if (selected.root === gaugePrefix + "ground_density_equality_iff_constant_potential_shift") {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name),
        ["leftGround", "rightGround"]);
      assert.match(node.type, /↔/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "density-gauge-classification-desktop.png") });
    }
    if (selected.root === gaugePrefix + "arbitrary_eigenstates_with_equal_density_need_not_have_gauge_equivalent_potentials") {
      assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
      assert.match(node.type, /-8 \/ 3/);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "density-gauge-excited-state-mobile.png") });
      await page.setViewportSize({ width: 1440, height: 1100 });
    }
    if (selected.root === gaugePrefix + "a_nondegenerate_ground_state_has_full_site_support") {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["ground"]);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "density-derived-support-desktop.png") });
    }
    if (selected.root === gaugePrefix + "a_nodal_eigenstate_ray_does_not_determine_unoccupied_site_potentials") {
      assert.deepEqual(node.localStatementContext.entries.map(entry => entry.name), ["wave", "potential"]);
      assert.ok(node.localStatementContext.entries.every(entry => entry.defined));
      assert.match(node.localStatementContext.entries[0].value, /1 \/ 2/);
      assert.match(node.localStatementContext.entries[1].value, /!\[0, 0, 1\]/);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "density-nodal-support-mobile.png") });
      await page.setViewportSize({ width: 1440, height: 1100 });
    }
  }
  await page.locator("#root-picker").selectOption(gaugeReport.primaryRoot);
  await page.locator("#inventory > summary").click();
  for (const name of ["PotentialState", "NondegenerateGroundAt", "ConstantShiftEquivalent", "potentialDetermination"]) {
    const qualified = gaugePrefix + name;
    await page.locator("#search").fill(qualified);
    await page.locator(`#inventory-list button[data-declaration="${qualified}"]`).click();
    const node = gaugeReport.nodes.find(n => n.name === qualified);
    if (node.isStructure) {
      assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(n => n.dataset.declaration)),
        ["potential", "energy", "wave"].map(field => qualified + "." + field));
    } else {
      assert.equal(await page.locator("#detail > pre").nth(1).textContent(), node.body);
    }
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      if (screenshots && name === "NondegenerateGroundAt" && width === 1440) {
        await page.locator("#detail").screenshot({ path: resolve(screenshots, "density-gauge-ground-definition-desktop.png") });
      }
    }
  }
  console.log("Density gauge browser checks passed: fifteen exact statements, five exercises, derived ground-state support, unchanged admissible domain, actual nodal eigenstate with explicit local values, constant-shift action, three physical data fields, non-ground eigenstate counterexamples, pending review.");
  const bohmObservablePath = resolve(root, "docs/review/BohmKineticInterpretation.html");
  await page.setViewportSize({ width: 1440, height: 1100 });
  await page.goto(pathToFileURL(bohmObservablePath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const bohmReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const bohmPrefix = "BohmObservableChallenges.";
  const oscillatorPrefix = "PhysicsLogic.Papers.Bohm1952.StationaryGaussianOscillator.";
  assert.equal(await page.locator("#root-picker option").count(), 16);
  assert.equal(await page.locator("#exercise-list > section").count(), 4);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not a momentum-measurement model/);
  for (const selected of bohmReport.roots) {
    await page.locator("#root-picker").selectOption(selected.root);
    const node = bohmReport.nodes.find(n => n.name === selected.root);
    assert.equal(node.statement.binders.filter(b => b.hypothesis).length, 0);
    assert.equal(await page.locator("#detail > pre").first().textContent(), node.type);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    await page.locator("#explicit").check();
    assert.equal(await page.locator("#detail > pre").first().textContent(), node.explicitType);
    await page.locator("#explicit").uncheck();
    if (selected.root === bohmPrefix + "kinetic_disagreement_is_compatible_with_equal_total_energy") {
      assert.match(node.type, /≠/);
      assert.match(node.type, /quantumPotential/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "bohm-kinetic-total-energy-desktop.png") });
    }
  }
  await page.locator("#root-picker").selectOption(bohmReport.primaryRoot);
  await page.locator("#inventory > summary").click();
  for (const qualified of [
    ...["momentumWave", "operatorKineticExpectation", "guidingKineticExpectation", "kineticInterpretation"].map(name => bohmPrefix + name),
    ...["amplitude", "phase", "phaseFactor", "wave", "guidanceVelocity"].map(name => oscillatorPrefix + name),
  ]) {
    await page.locator("#search").fill(qualified);
    await page.locator(`#inventory-list button[data-declaration="${qualified}"]`).click();
    const node = bohmReport.nodes.find(n => n.name === qualified);
    assert.equal(await page.locator("#detail > pre").nth(1).textContent(), node.body);
    await page.locator("#explicit").check();
    assert.equal(await page.locator("#detail > pre").nth(1).textContent(), node.explicitBody);
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
      if (screenshots && qualified === bohmPrefix + "kineticInterpretation" && width === 390) {
        await page.locator("#detail").screenshot({ path: resolve(screenshots, "bohm-kinetic-interpretation-mobile.png") });
      }
    }
  }
  console.log("Bohm observable browser checks passed: sixteen exact statements, four exercises, actual normalized wave and derivatives, finite momentum quadratic form, Born-averaged guiding kinetic and quantum potential energies, explicit seven-relation interpretation, pending review.");
  const gaugeCurrentPath = resolve(root, "docs/review/GaugeIndependentCurrent.html");
  await page.goto(pathToFileURL(gaugeCurrentPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const gaugeCurrentReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const spatialConsumer = "PhysicsLogicConsumer.CondensedMatter.SpatialScreening";
  const gaugeValues = spatialConsumer + ".GaugeValues";
  const gaugeContext = "PhysicsLogic.Philosophy.SymmetryAndGauge.RepresentationContext";
  assert.equal(await page.locator("#root-picker option").count(), 14);
  assert.equal(await page.locator("#exercise-list > section").count(), 3);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /negative-wavevector reality condition/);
  assert.match(await page.locator("footer").textContent(), /not formulas or material predictions attributed to Nambu/);
  assert.deepEqual(gaugeCurrentReport.nodes.find(node => node.name === gaugeContext).fields.map(field => field.name),
    ["represents", "relatedByRedundancy", "valueAt"].map(name => gaugeContext + "." + name));
  for (const selected of gaugeCurrentReport.roots) {
    const node = gaugeCurrentReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === gaugeCurrentReport.primaryRoot) {
      assert.deepEqual(node.statement.binders.filter(binder => binder.hypothesis).map(binder => binder.name),
        ["ward", "transverse"]);
      assert.match(node.type, /∃ current/);
      assert.match(node.type, /∀ \(potential/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "gauge-attained-current-desktop.png") });
    }
    if (selected.root === gaugeValues + ".a_gauge_independent_nonzero_response_need_not_distinguish_magnetic_fields") {
      assert.equal(node.statement.binders.filter(binder => binder.hypothesis).length, 0);
      assert.match(node.type.replace(/\s+/g, " "), /Matrix.mulVec partialKernel otherProbe ≠ 0/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "gauge-forward-not-inverse-mobile.png") });
    }
  }
  console.log("Gauge-current browser checks passed: fourteen exact statements, three exercises, actual Fourier curl, complete gauge orbits, transverse representation scope, attained representative-independent currents, nonzero but incomplete response and an invertible comparison, both printed forms and pending human review.");
  const spacetimeRedescriptionPath = resolve(root, "docs/review/SpacetimeRedescription.html");
  await page.goto(pathToFileURL(spacetimeRedescriptionPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const spacetimeReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const spacetimePrefix = "PhysicsLogicConsumer.LightConePropagation.Redescription.";
  assert.equal(await page.locator("#root-picker option").count(), 11);
  assert.equal(await page.locator("#exercise-list > section").count(), 3);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not a full dynamical theory/);
  assert.match(await page.locator("footer").textContent(), /not a theorem or numerical example attributed to Minkowski/);
  assert.deepEqual(spacetimeReport.nodes.find(node => node.name === spacetimePrefix + "Description").fields.map(field => field.name),
    ["chart", "coordinate"].map(name => spacetimePrefix + "Description." + name));
  for (const selected of spacetimeReport.roots) {
    const node = spacetimeReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === spacetimeReport.primaryRoot) {
      assert.equal(node.statement.binders.filter(binder => binder.hypothesis).length, 0);
      assert.match(node.type, /targetChart = true/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "spacetime-interpretation-desktop.png") });
    }
    if (selected.root === spacetimePrefix + "an_active_boost_preserves_the_future_interval_but_moves_the_event") {
      assert.match(node.type, /NonvacuousLawCovariant/);
      assert.match(node.type, /¬/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "spacetime-active-boost-mobile.png") });
    }
  }
  await page.locator("#root-picker").selectOption(spacetimeReport.primaryRoot);
  await page.locator("#meaning-view").click();
  if (!await page.locator("#inventory").evaluate(node => node.open)) await page.locator("#inventory > summary").click();
  for (const name of ["Description", "coordinates", "decodedEvent", "comparison", "intervalCovariance", "eventInterpretation"]) {
    const qualified = spacetimePrefix + name;
    const node = spacetimeReport.nodes.find(item => item.name === qualified);
    await page.locator("#search").fill(qualified);
    await page.locator(`#inventory-list button[data-declaration="${qualified}"]`).click();
    if (name === "Description") {
      assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(links => links.map(link => link.dataset.declaration)),
        [qualified + ".chart", qualified + ".coordinate"]);
    } else {
      assert.equal(await page.locator("#detail > pre").first().textContent(), node.type);
      assert.equal(await page.locator("#detail > pre").nth(1).textContent(), node.body);
    }
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
  }
  console.log("Spacetime-redescription browser checks passed: eleven exact statements, three exercises, two actual inverse chart maps, inherited comparison scope, passive identity and active interval preservation without identity, pending human review.");
  const selectedAutonomyPath = resolve(root, "docs/review/SelectedBehaviorAutonomy.html");
  await page.goto(pathToFileURL(selectedAutonomyPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const selectedAutonomyReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const realizerPrefix = "PhysicsLogicConsumer.StatMech.RealizerPrediction.";
  const sufficiencyPrefix = "PhysicsLogicConsumer.StatMech.StateSufficiencyReuse.";
  assert.equal(await page.locator("#root-picker option").count(), 13);
  assert.equal(await page.locator("#exercise-list > section").count(), 4);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /does not quantify over every future behavior/);
  assert.match(await page.locator("footer").textContent(), /not calculations or claims attributed to either paper/);
  for (const selected of selectedAutonomyReport.roots) {
    const node = selectedAutonomyReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === realizerPrefix + "a_robust_scalar_prediction_requires_the_missing_momentum_coefficient_to_vanish") {
      assert.match(node.type, /Real.sin time = 0/);
      assert.match(node.type, /future = Real.cos time \* present/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "selected-autonomy-time-criterion-desktop.png") });
    }
    if (selected.root === selectedAutonomyReport.primaryRoot) {
      assert.equal(node.statement.binders.filter(binder => binder.hypothesis).length, 0);
      assert.match(node.type, /¬MeasurableStateClosureOn/);
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "selected-autonomy-not-closure-mobile.png") });
    }
  }
  await page.locator("#root-picker").selectOption(selectedAutonomyReport.primaryRoot);
  await page.locator("#meaning-view").click();
  if (!await page.locator("#inventory").evaluate(node => node.open)) await page.locator("#inventory > summary").click();
  for (const qualified of [realizerPrefix + "predictionRealization", sufficiencyPrefix + "update",
      sufficiencyPrefix + "retainedState", sufficiencyPrefix + "position",
      "PhysicsLogicConsumer.StatMech.InitialEnsembleReuse.propagator",
      "PhysicsLogic.Framework.InitialEnsemblePrediction.MeasurableStateClosureOn"]) {
    const node = selectedAutonomyReport.nodes.find(item => item.name === qualified);
    await page.locator("#root-picker").selectOption(qualified.endsWith(".propagator")
      ? realizerPrefix + "the_retained_pair_is_the_actual_full_propagator_readout"
      : selectedAutonomyReport.primaryRoot);
    await page.locator("#search").fill(qualified);
    await page.locator(`#inventory-list button[data-declaration="${qualified}"]`).click();
    assert.equal(await page.locator("#detail > pre").first().textContent(), node.type);
    assert.equal(await page.locator("#detail > pre").nth(1).textContent(), node.body);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
  }
  console.log("Selected-autonomy browser checks passed: thirteen exact statements, four exercises, actual three-coordinate propagator and retained pair, literal realization relations, selected-time criterion, reduction with nonunique microstate recovery, closed pair and nonclosed position, pending human review.");
  const periodicSamplingPath = resolve(root, "docs/review/PeriodicSampling.html");
  await page.goto(pathToFileURL(periodicSamplingPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const periodicReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const periodicPrefix = "PhysicsLogicConsumer.PeriodicSampling.";
  const samplingUniform = periodicPrefix + "UniformControl.";
  const finiteKernel = "PhysicsLogic.Framework.FiniteTransitionKernel";
  assert.equal(await page.locator("#root-picker option").count(), 27);
  assert.equal(await page.locator("#exercise-list > section").count(), 7);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not either original spatial or gauge algorithm/);
  assert.match(await page.locator("footer").textContent(), /not attributed to either paper/);
  assert.deepEqual(periodicReport.nodes.find(node => node.name === finiteKernel).fields.map(field => field.name),
    [finiteKernel + ".transition"]);
  for (const selected of periodicReport.roots) {
    const node = periodicReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === periodicReport.primaryRoot) {
      assert.equal(node.statement.binders.filter(binder => binder.hypothesis).length, 0);
      assert.match(node.type, /DetailedBalanceAt/);
      assert.match(node.type, /NonvacuousFiniteStationaryUpdateAt/);
      assert.match(node.type, /steps ≤ 1/);
      assert.match(node.type, /¬Tendsto/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "periodic-balanced-nonconvergence-desktop.png") });
    }
    if (selected.root === periodicPrefix + "all_alternating_sample_averages_converge_despite_failed_distribution_convergence") {
      assert.match(node.type, /0 < tolerance/);
      assert.match(node.type, /∃ cutoff/);
      assert.match(node.type, /0 < cutoff/);
      assert.match(node.type, /cutoff ≤ count/);
      assert.match(node.type, /¬Tendsto/);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "periodic-empirical-average-mobile.png") });
    }
    if (selected.root === periodicPrefix + "positive_switching_and_holding_restore_relaxation") {
      assert.deepEqual(node.statement.binders.filter(binder => binder.hypothesis).map(binder => binder.name), ["domain"]);
      assert.match(node.type, /0 < switching ∧ switching < 1/);
    }
    if (selected.root === finiteKernel + ".an_absolutely_contracting_mode_has_zero_asymptotic_mean") {
      assert.deepEqual(node.statement.binders.filter(binder => binder.hypothesis).map(binder => binder.name), ["mode", "contracting"]);
      assert.match(node.type, /\|rate\| < 1/);
    }
    if (selected.root === samplingUniform + "a_fixed_positive_gap_gives_one_uniform_relaxation_cutoff") {
      assert.deepEqual(node.statement.binders.filter(binder => binder.hypothesis).map(binder => binder.type),
        ["0 < gap", "gap ≤ 1 / 2", "0 < tolerance"]);
      assert.match(node.type, /0 < gap/);
      assert.match(node.type, /gap ≤ 1 \/ 2/);
      assert.match(node.type, /∃ cutoff/);
      assert.match(node.type, /switching ≤ 1 - gap/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "sampling-uniform-band-desktop.png") });
    }
    if (selected.root === samplingUniform + "a_near_periodic_update_also_has_large_error_at_any_proposed_count") {
      assert.ok(node.localStatementContext.reconstructionChecked);
      assert.deepEqual(node.localStatementContext.entries.map(entry => entry.defined), [false, true]);
      assert.equal(node.localStatementContext.entries[1].name, "switching");
      assert.deepEqual(node.localStatementContext.entries[1].valueReferences.binders, [0]);
      assert.match(node.localStatementContext.entries[1].value, /8 \*/);
      assert.match(node.localStatementContext.conclusion, /3 \/ 8/);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "sampling-slow-parameter-mobile.png") });
    }
    if (selected.root === samplingUniform + "pointwise_control_does_not_give_a_parameter_independent_burn_in") {
      assert.match(node.type, /¬∃ cutoff/);
      assert.match(node.type, /1 \/ 4/);
      assert.match(node.type, /ControlledApproximation/);
    }
  }
  await page.locator("#root-picker").selectOption(periodicPrefix +
    "all_alternating_sample_averages_converge_despite_failed_distribution_convergence");
  await page.locator("#meaning-view").click();
  if (!await page.locator("#inventory").evaluate(node => node.open)) await page.locator("#inventory > summary").click();
  for (const name of ["target", "prepared", "update", "signal", "trajectory", "sampleMean"]) {
    const qualified = periodicPrefix + name;
    const node = periodicReport.nodes.find(item => item.name === qualified);
    await page.locator("#search").fill(qualified);
    await page.locator(`#inventory-list button[data-declaration="${qualified}"]`).click();
    assert.equal(await page.locator("#detail > pre").first().textContent(), node.type);
    assert.equal(await page.locator("#detail > pre").nth(1).textContent(), node.body);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
  }
  await page.locator("#root-picker").selectOption(samplingUniform + "pointwise_control_does_not_give_a_parameter_independent_burn_in");
  await page.locator("#search").fill(samplingUniform + "lawComparison");
  await page.locator(`#inventory-list button[data-declaration="${samplingUniform}lawComparison"]`).click();
  const lawComparison = periodicReport.nodes.find(node => node.name === samplingUniform + "lawComparison");
  assert.match(lawComparison.body, /NormalizedWeightsAt/);
  assert.match(lawComparison.body, /value = law state/);
  for (const explicit of [false, true]) {
    await page.locator("#explicit").setChecked(explicit);
    assert.equal(await page.locator("#detail > pre").nth(1).textContent(), explicit ? lawComparison.explicitBody : lawComparison.body);
  }
  await page.locator("#explicit").uncheck();
  console.log("Periodic-sampling browser checks passed: twenty-seven exact statements, seven exercises, seven literal definitions, balanced periodic law, empirical averages, negative contracting mode, normalized probability comparison, uniform gapped-band control, locally specified slow updates at both endpoints, no parameter-independent burn-in, pending human review.");
  const rejectedMovesPath = resolve(root, "docs/review/RejectedMoves.html");
  await page.goto(pathToFileURL(rejectedMovesPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const rejectedReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const rejectedPrefix = "PhysicsLogicConsumer.RejectedMoves.";
  assert.equal(await page.locator("#root-picker option").count(), 16);
  assert.equal(await page.locator("#exercise-list > section").count(), 6);
  assert.equal(await page.locator('nav[aria-label="Review arguments"] a').count(), REVIEW_PAGE_COUNT);
  assert.match(await page.locator("header").textContent(), /not the original rigid-disk simulation/);
  assert.match(await page.locator("footer").textContent(), /not for the random error of a finite-run estimator/);
  for (const selected of rejectedReport.roots) {
    const node = rejectedReport.nodes.find(item => item.name === selected.root);
    await page.locator("#root-picker").selectOption(selected.root);
    assert.equal(await page.locator("#detail > .full-name").textContent(), selected.root);
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").first().textContent(), explicit ? node.explicitType : node.type);
    }
    await page.locator("#explicit").uncheck();
    for (const width of [1440, 390, 320]) {
      await page.setViewportSize({ width, height: 1100 });
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
    }
    if (selected.root === rejectedReport.primaryRoot) {
      assert.equal(node.statement.binders.filter(binder => binder.hypothesis).length, 0);
      assert.match(node.type, /Tendsto/);
      assert.match(node.type, /1 \/ 3/);
      assert.match(node.type, /2 \/ 5/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "rejected-moves-distinct-limits-desktop.png") });
    }
    if (selected.root === rejectedPrefix + "retained_events_have_the_acceptance_weighted_canonical_law") {
      assert.deepEqual(node.statement.binders.filter(binder => binder.hypothesis).map(binder => binder.name), ["domain"]);
      assert.match(node.type, /0 < q ∧ q ≤ 1/);
      assert.match(node.type, /0 < ∑/);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "rejected-moves-positive-conditioning-mobile.png") });
    }
    if (selected.root === rejectedPrefix + "first_acceptance_and_survival_have_total_probability_one") {
      assert.match(node.type, /0 ≤/);
      assert.match(node.type, /\^ count/);
      assert.match(node.type, /= 1/);
    }
    if (selected.root === rejectedPrefix + "accepted_self_proposals_are_not_rejected_moves") {
      assert.match(node.type, /acceptedMass/);
      assert.match(node.type, /2 \/ 3/);
    }
  }
  await page.locator("#meaning-view").click();
  if (!await page.locator("#inventory").evaluate(node => node.open)) await page.locator("#inventory > summary").click();
  for (const name of ["energy", "target", "proposal", "acceptance", "acceptedMass", "acceptanceRate", "attempts",
      "retained", "retainedLaw", "firstAcceptedBy", "reweightedLaw", "prepared"]) {
    const qualified = rejectedPrefix + name;
    const rootName = name === "firstAcceptedBy" ? "first_acceptance_and_survival_have_total_probability_one"
      : name === "reweightedLaw" ? "inverse_acceptance_weighting_recovers_the_stationary_canonical_law"
      : "deleting_rejections_changes_the_limit_even_when_both_chains_converge";
    await page.locator("#root-picker").selectOption(rejectedPrefix + rootName);
    await page.locator("#search").fill(qualified);
    await page.locator(`#inventory-list button[data-declaration="${qualified}"]`).click();
    const node = rejectedReport.nodes.find(item => item.name === qualified);
    assert.equal(await page.locator("#detail > pre").first().textContent(), node.type);
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").nth(1).textContent(), explicit ? node.explicitBody : node.body);
    }
    await page.locator("#explicit").uncheck();
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
  }
  console.log("Rejected-move browser checks passed: sixteen exact statements, six exercises, twelve literal definitions, actual Boltzmann acceptance, retained rejection mass, normalized first-acceptance and survival probabilities, positive conditioning event, biased stationary event law, distinct convergent limits, inverse-rate correction, pending human review.");
  const scfEnergyPath = resolve(root, "docs/review/SelfConsistentEnergy.html");
  await checkSCFEnergy(page, scfEnergyPath, screenshots);
  const chemicalForcePath = resolve(root, "docs/review/ConstrainedChemicalForces.html");
  await checkChemicalForces(page, chemicalForcePath, screenshots);
  const pionCountertermPath = resolve(root, "docs/review/PionCounterterm.html");
  await page.goto(pathToFileURL(pionCountertermPath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const pionReport = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const pionPrefix = "PhysicsLogic.Papers.KaplanSavageWise1998.";
  assert.equal(pionReport.primaryRoot, pionPrefix + "PionCoefficientData.calibrated_scattering_readout_requires_mass_insertion");
  const pionCore = pionReport.roots.find(item => item.root === pionReport.primaryRoot);
  const pionAdapter = pionReport.roots.find(item => item.root ===
    pionPrefix + "NuclearScatteringFramework.pion_coefficient_calculation_requires_the_mass_counterterm");
  assert.ok(pionCore.declarations.includes(pionPrefix + "PionAmplitudeJet.firstCoefficient"));
  assert.ok(pionCore.declarations.includes(pionPrefix + "PionCoefficientData.CalibratedAt"));
  assert.ok(!pionCore.declarations.includes(pionPrefix + "PionCoefficientData.CalculationAt"));
  assert.ok(!pionCore.externalBoundaries.some(item => ["IsOpen", "IsPreconnected"].includes(item.name)));
  for (const name of ["PionCoefficientData.calibrated_counterterm_iff_separated_scales",
    "PionAmplitudeJet.reference_coefficients_agree_at_any_regular_scale",
    "PionAmplitudeJet.reference_omission_has_logarithmic_scale_difference",
    "PionAmplitudeJet.reference_omission_agrees_iff_scales_agree"]) {
    assert.ok(pionCore.proofDeclarations.includes(pionPrefix + name));
  }
  const calibrated = pionReport.nodes.find(item => item.name === pionPrefix + "PionCoefficientData.CalibratedAt");
  assert.doesNotMatch(calibrated.body, /IsOpen|IsPreconnected/);
  const sampledObservation = pionReport.nodes.find(item => item.name === pionCore.root);
  assert.deepEqual(sampledObservation.statement.binders.filter(item => item.hypothesis).map(item => item.name),
    ["calibrated", "separated"]);
  assert.match(sampledObservation.statement.binders.find(item => item.name === "separated").type,
    /data.scaleValue left ≠ data.scaleValue right/);
  for (const name of ["calculation_at_iff_reference_domain", "calculation_has_separated_scales",
    "calibrated_counterterm_iff_separated_scales", "calculation_requires_mass_insertion"]) {
    assert.ok(pionReport.roots.some(item => item.root === pionPrefix + "PionCoefficientData." + name));
  }
  const coefficientFields = pionReport.nodes.find(item => item.name === pionPrefix + "PionCoefficientData").fields;
  assert.deepEqual(coefficientFields.map(item => item.name.split(".").at(-1)),
    ["mass", "axialCoupling", "decayConstant", "pionMass", "scaleValue", "momentumValue", "selectedMomentum",
      "withMassInsertion", "withoutMassInsertion"]);
  for (const field of coefficientFields.slice(-2)) {
    assert.equal(field.context.type, "Scale → Momentum → ℂ × ℂ");
    assert.ok(!field.context.references.declarations.includes("Nat"));
  }
  const pairedRequirement = pionReport.nodes.find(item => item.name === pionPrefix + "PionCoefficientData.RequiresMassInsertionAt");
  assert.doesNotMatch(pairedRequirement.body, /Nat|n ≤/);
  assert.match(pairedRequirement.body, /data.withMassInsertion left momentum = data.withMassInsertion right momentum/);
  for (const name of ["PionCoefficientData.family_specializes_at_momentum",
    "PionCoefficientData.calculation_exposes_a_nonzero_insertion",
    "NuclearScatteringFramework.pion_coefficient_argument_iff_selected_data",
    "NuclearScatteringFramework.singlet_coefficient_argument_preserved_by_same_data"]) {
    assert.ok(pionReport.roots.some(item => item.root === pionPrefix + name));
  }
  assert.ok(pionAdapter.proofDeclarations.includes(pionPrefix + "PionCoefficientData.calibrated_counterterm_iff_separated_scales"));
  assert.ok(!pionCore.declarations.includes(pionPrefix + "NuclearScatteringFramework"));
  assert.ok(pionAdapter.declarations.includes(pionPrefix + "NuclearScatteringFramework"));
  assert.ok(pionAdapter.declarations.length > pionCore.declarations.length);
  for (const name of ["PionCoefficientData.counterterm_requirement_iff_scattering_readout",
    "PionCoefficientData.calculation_requires_mass_insertion_in_scattering_readout",
    "PionAmplitudeJet.retained_scattering_readout_eq_iff",
    "PionAmplitudeJet.retained_scattering_readout_has_unitary_leading_value",
    "PionAmplitudeJetCalculus.leading_s_matrix_is_conjugate_ratio"]) {
    assert.ok(pionReport.roots.some(item => item.root === pionPrefix + name));
  }
  const observedRoot = pionReport.roots.find(item => item.root ===
    pionPrefix + "PionCoefficientData.calculation_requires_mass_insertion_in_scattering_readout");
  assert.ok(observedRoot.declarations.includes(pionPrefix + "PionAmplitudeJet.retainedScatteringReadout"));
  for (const name of ["PionCoefficientData.calibrated_scattering_readout_requires_mass_insertion",
    "PionCoefficientData.counterterm_requirement_iff_scattering_readout",
    "PionAmplitudeJet.first_phase_increment_is_real",
    "PionAmplitudeJet.retained_scattering_readout_has_unitary_leading_value"]) {
    assert.ok(observedRoot.proofDeclarations.includes(pionPrefix + name));
  }
  const observation = pionReport.nodes.find(item => item.name === observedRoot.root);
  assert.deepEqual(observation.statement.binders.filter(item => item.hypothesis).map(item => item.name), ["calculation"]);
  const readoutFormula = pionReport.nodes.find(item => item.name === pionPrefix + "PionAmplitudeJet.retainedScatteringReadout");
  assert.match(readoutFormula.body, /mass \/ \(4 \* Real.pi\) \* p/);
  assert.match(readoutFormula.body, /leadingS, factor \* coefficients.2 \/ leadingS/);
  assert.match(pionReport.nodes.find(item => item.name === pionPrefix + "PionAmplitudeJet.firstPhaseIncrement").body,
    /retainedScatteringReadout jet.couplings.mass p/);
  const nominalFlow = pionReport.nodes.find(item => item.name === pionPrefix +
    "NuclearScatteringFramework.pionInclusiveRetainedFlow");
  assert.equal(nominalFlow.kind, "definition");
  assert.match(nominalFlow.body, /framework.nucleonMassValue/);
  assert.match(nominalFlow.body, /framework.pionInclusiveC0/);
  for (const name of ["pion_flow_eq_iff_calibrated_data",
    "pion_flow_representation_iff_with_mass_calibration"]) {
    assert.ok(pionReport.roots.some(item => item.root === pionPrefix + "NuclearScatteringFramework." + name));
  }
  assert.ok(pionReport.roots.some(item => item.root === pionPrefix +
    "NuclearScatteringFramework.pion_coefficient_calculation_iff_explicit_scale_coverage"));
  const scaleCalculation = pionReport.nodes.find(item => item.name === pionPrefix +
    "NuclearScatteringFramework.PionSubleadingCoefficientCalculationAt");
  assert.match(scaleCalculation.body, /pionCoefficientData channel/);
  assert.match(scaleCalculation.body, /CalculationAt momentum/);
  const compactCalculation = pionReport.nodes.find(item => item.name === pionPrefix + "PionCoefficientData.CalculationAt");
  assert.match(compactCalculation.body, /Set.range data.scaleValue/);
  assert.match(compactCalculation.body, /data.CalibratedAt momentum/);
  assert.match(compactCalculation.body, /IsOpen \(Set.range data.scaleValue\)/);
  assert.match(compactCalculation.body, /IsPreconnected \(Set.range data.scaleValue\)/);
  assert.doesNotMatch(scaleCalculation.body, /\u2203 scales/);
  assert.match(calibrated.body, /\b(?:PionAmplitudeJet\.)?fromReferenceValues\b/);
  assert.doesNotMatch(calibrated.body, /jet.RunsAt/);
  assert.doesNotMatch(calibrated.body, /\u2203 jet/);
  const referenceFlow = pionReport.nodes.find(item => item.name === pionPrefix +
    "PionAmplitudeJet.fromReferenceValues");
  assert.equal(referenceFlow.kind, "definition");
  assert.match(referenceFlow.body, /Real.log/);
  assert.match(referenceFlow.body, /mu \/ reference/);
  for (const name of ["reference_values_are_recovered", "reference_values_satisfy_the_graded_running",
    "reference_contact_controls_the_whole_domain", "graded_running_is_determined_by_one_scale",
    "graded_running_iff_reference_reconstruction", "retained_predictions_eq_of_contact_values"]) {
    assert.ok(pionReport.roots.some(item => item.root === pionPrefix + "PionAmplitudeJet." + name));
  }
  const gradedJet = pionReport.nodes.find(item => item.name === pionPrefix +
    "NuclearScatteringFramework.pionCoefficientJet");
  assert.equal(gradedJet.kind, "definition");
  for (const field of ["nucleonMassValue", "pionAxialCouplingValue", "pionDecayConstantValue"]) {
    assert.ok(gradedJet.body.includes("framework." + field));
  }
  for (const name of ["pion_coefficient_jet_eq_iff_calibrated_data",
    "pion_coefficient_calculation_iff_calibrated_jet"]) {
    assert.ok(pionReport.roots.some(item => item.root === pionPrefix + "NuclearScatteringFramework." + name));
  }
  for (const name of ["pion_coefficient_calculation_exposes_a_nonzero_mass_insertion",
    "weinberg_counting_fails_for_declared_resummed_system"]) {
    assert.ok(pionReport.roots.some(item => item.root === pionPrefix + "NuclearScatteringFramework." + name));
  }
  const retainedInsertion = pionReport.nodes.find(item => item.name === pionPrefix +
    "NuclearScatteringFramework.quarkMassCountertermNotSubdominantToOnePionExchange");
  assert.match(retainedInsertion.body, /amplitudeExpansionCoefficient/);
  assert.doesNotMatch(retainedInsertion.body, /suppressedRelativeTo/);
  const pionCalculation = pionReport.nodes.find(item => item.name === pionPrefix +
    "NuclearScatteringFramework.ExplicitPionSubleadingCalculation");
  assert.doesNotMatch(pionCalculation.body, /suppressedRelativeTo/);
  assert.match(pionCalculation.body, /PionSubleadingCoefficientFamily/);
  assert.doesNotMatch(pionCalculation.body, /PionSubleadingCoefficientCalculationAt/);
  const pionFamily = pionReport.nodes.find(item => item.name === pionPrefix +
    "NuclearScatteringFramework.PionSubleadingCoefficientFamily");
  assert.match(pionFamily.body, /CalculationFamily/);
  const compactFamily = pionReport.nodes.find(item => item.name === pionPrefix + "PionCoefficientData.CalculationFamily");
  assert.match(compactFamily.body, /selectedMomentum/);
  assert.match(compactFamily.body, /ReadoutAt/);
  const pionReadout = pionReport.nodes.find(item => item.name === pionPrefix +
    "NuclearScatteringFramework.PionCoefficientReadoutAt");
  assert.match(pionReadout.body, /ReadoutAt/);
  assert.match(pionReport.nodes.find(item => item.name === pionPrefix + "PionCoefficientData.ReadoutAt").body,
    /withoutMassInsertion.firstCoefficient/);
  for (const name of ["NuclearScatteringFramework.pion_coefficient_family_specializes_at_momentum",
    "NuclearScatteringFramework.pion_coefficient_family_iff_common_calibrated_jet",
    "PionAmplitudeJet.leading_coefficient_eq_iff_contact_eq",
    "PionAmplitudeJet.Diagnostics.separate_momentum_models_need_not_share_a_leading_contact"]) {
    assert.ok(pionReport.roots.some(item => item.root === pionPrefix + name));
  }
  const explicitLogContract = pionReport.nodes.find(item => item.name === pionPrefix +
    "NuclearScatteringFramework.logarithmicScaleDependenceAtSubleadingOrder");
  const radiationAbsence = pionReport.nodes.find(item => item.name === pionPrefix +
    "NuclearScatteringFramework.radiationPionsAbsentAtSubleadingOrder");
  assert.equal(radiationAbsence.kind, "definition");
  assert.match(radiationAbsence.body, /radiationPionAmplitudeCoefficientAt/);
  assert.match(radiationAbsence.body, /n ≤ 1/);
  assert.match(radiationAbsence.body, /momentum n = 0/);
  const completeness = pionReport.nodes.find(item => item.name === pionPrefix +
    "NuclearScatteringFramework.subleadingAmplitudeComplete");
  assert.equal(completeness.kind, "definition");
  assert.match(completeness.body, /∀.*evaluationScale/);
  assert.match(completeness.body, /fullAmplitudeValueAt channel evaluationScale momentum/);
  assert.match(completeness.body, /truncatedAmplitudeValueWithTermAt framework.quarkMassContact/);
  const cancellation = pionReport.nodes.find(item => item.name === pionPrefix +
    "NuclearScatteringFramework.ScaleCancellationCalculation");
  assert.match(cancellation.body, /subleadingAmplitudeComplete/);
  assert.match(cancellation.body, /fullAmplitudeScaleIndependent/);
  assert.doesNotMatch(cancellation.body, /OmittedBeyondSubleadingAt/);
  for (const name of ["radiation_absence_iff_zero_leading_and_first_coefficients",
    "subleading_complete_iff_omitted_coefficients_vanish",
    "scale_cancellation_iff_identified_legacy_contract"]) {
    assert.ok(pionReport.roots.some(item => item.root === pionPrefix + "NuclearScatteringFramework." + name));
  }
  assert.match(explicitLogContract.body, /pionLogPrefactor/);
  assert.doesNotMatch(explicitLogContract.body, /leftScale|rightScale/);
  for (const name of ["PionInclusiveRGFlow.pion_log_prefactor_nonzero_iff",
    "PionInclusiveRGFlow.explicit_pion_log_response_at_fixed_dressing",
    "NuclearScatteringFramework.explicit_pion_log_has_a_nonzero_fixed_dressing_response",
    "NuclearScatteringFramework.former_pion_log_contract_iff_explicit_log_and_graph_variation"]) {
    assert.ok(pionReport.roots.some(item => item.root === pionPrefix + name));
  }
  const relativeOrderRoot = pionReport.roots.find(item => item.root === pionPrefix +
    "NuclearScatteringFramework.Countermodels.scale_independence_requirement_alone_does_not_fix_relative_power_counting");
  assert.ok(relativeOrderRoot.declarations.includes(pionPrefix + "PionAmplitudeJet.firstCoefficient"));
  assert.ok(relativeOrderRoot.declarations.includes(pionPrefix + "PionAmplitudeJet.leadingCoefficient"));
  assert.ok(!relativeOrderRoot.declarations.includes(pionPrefix + "NuclearScatteringFramework"));
  assert.ok(!relativeOrderRoot.declarations.some(name => name.includes("ScaleIndependencePowerCountingContext")));
  const relativeOrderNode = pionReport.nodes.find(item => item.name === relativeOrderRoot.root);
  assert.match(relativeOrderNode.type, /Tendsto/);
  assert.ok(pionReport.roots.some(item => item.root ===
    pionPrefix + "PionAmplitudeJet.admissible_on_iff_regular_domain"));
  for (const name of ["absorbing_the_mass_insertion_preserves_the_fixed_mass_prediction",
    "absorbed_contact_running_contains_the_mass_source",
    "mass_independent_contacts_do_not_cancel_the_pion_log_at_two_masses"]) {
    assert.ok(pionReport.roots.some(item => item.root === pionPrefix + "PionAmplitudeJet." + name));
  }
  const fitInference = pionReport.roots.find(item => item.root ===
    pionPrefix + "NuclearScatteringFramework.singlet_fit_retains_c0_d2_combination_scope");
  assert.ok(fitInference.declarations.includes(pionPrefix + "PionAmplitudeJet.withSubleadingContacts"));
  assert.ok(fitInference.declarations.includes(pionPrefix + "NuclearScatteringFramework.SingletFitCoefficientReadbackAt"));
  assert.ok(fitInference.declarations.includes(pionPrefix + "NuclearScatteringFramework.singletFitJet"));
  assert.ok(pionReport.roots.some(item => item.root === pionPrefix +
    "NuclearScatteringFramework.singlet_fit_jet_eq_iff_calibrated_data"));
  const fittedJetNode = pionReport.nodes.find(item => item.name === pionPrefix + "NuclearScatteringFramework.singletFitJet");
  assert.equal(fittedJetNode.kind, "definition");
  assert.match(fittedJetNode.body, /framework.pionCoefficientJet/);
  assert.match(fittedJetNode.body, /framework.singletFitLeadingC0/);
  const actualFitRoot = pionReport.roots.find(item => item.root === pionPrefix +
    "NuclearScatteringFramework.Countermodels.reported_c0_and_d2_values_with_combination_only_amplitude_do_not_supply_separate_meaning");
  assert.ok(actualFitRoot.declarations.includes(pionPrefix + "PionAmplitudeJet.firstCoefficient"));
  assert.ok(actualFitRoot.declarations.includes(pionPrefix + "PionAmplitudeJet.withSubleadingContacts"));
  assert.ok(!actualFitRoot.declarations.includes(pionPrefix + "NuclearScatteringFramework"));
  assert.ok(!actualFitRoot.declarations.some(name => name.includes("CombinationOnlyFitContext")));
  assert.ok(actualFitRoot.proofDeclarations.includes(pionPrefix +
    "PionAmplitudeJet.subleading_contact_prediction_eq_iff_combination_eq"));
  assert.match(await page.locator("header > .notice").textContent(), /Human semantic review is pending/);
  console.log("Pion counterterm review exposes the complete coefficient/RG core and the larger unreviewed adapter separately.");
  await checkCompactFieldTables(page);
  const reviewPaths = [path, forecastPath, densityPath, residualPath, quotientPath, comparisonPath, bellPath,
    orderedPath, measurementPath, representationPath, typicalityPath, dgzTimePath, wittenPath, bethePath,
    observerPath, cosmicPath, layerPath, onsagerPath, coarsePath, hubblePath, invariancePath, frequencyPath,
    workTailPath, statePath, unitaryPath, phaseRecoveryPath, lightConePath, thermalProbePath,
    thermalCalibrationPath, localityPath, nuclearExpansionPath, densityGaugePath, bohmObservablePath,
    gaugeCurrentPath, spacetimeRedescriptionPath, selectedAutonomyPath, periodicSamplingPath, rejectedMovesPath, scfEnergyPath,
    chemicalForcePath, pionCountertermPath];
  assert.equal(reviewPaths.length, REVIEW_PAGE_COUNT);
  assert.equal(new Set(reviewPaths).size, REVIEW_PAGE_COUNT);
  await checkReviewPresentation(page, [path, wittenPath, nuclearExpansionPath, pionCountertermPath]);
  await checkLocalStatementContexts(page, reviewPaths, screenshots);
  await checkCompleteSpecifications(page, reviewPaths);
  await checkStatementReferenceLinks(page, reviewPaths);
  await checkArgumentScopes(page, reviewPaths);
  await checkMeaningPathNavigation(page, screenshots);
  const fixtureDirectory = await mkdtemp(resolve(tmpdir(), "physicslogic-structure-browser-"));
  fixtureDirectories.push(fixtureDirectory);
  const predicateFixturePath = resolve(fixtureDirectory, "AppliedPredicateFixture.html");
  await writeFile(predicateFixturePath, execFileSync(process.env.PHYSICSLOGIC_PYTHON || "python3",
    ["-B", resolve(root, "scripts/test_meaning_inspection.py"), "--applied-predicate-browser-fixture"],
    { cwd: root, encoding: "utf8", maxBuffer: 16 * 1024 * 1024 }));
  await checkAppliedPredicates(page, [path, resolve(root, "docs/review/DensityVariational.html"), predicateFixturePath], screenshots);
  await checkCompleteSpecifications(page, [predicateFixturePath]);
  const localFixturePath = resolve(fixtureDirectory, "LocalStatementContextFixture.html");
  await writeFile(localFixturePath, execFileSync(process.env.PHYSICSLOGIC_PYTHON || "python3",
    ["-B", resolve(root, "scripts/test_meaning_inspection.py"), "--local-context-browser-fixture"],
    { cwd: root, encoding: "utf8", timeout: 120000, maxBuffer: 16 * 1024 * 1024 }));
  await checkLocalStatementContexts(page, [localFixturePath], screenshots);
  const fixturePath = resolve(fixtureDirectory, "StructureLayoutFixture.html");
  const fixtureHtml = execFileSync(process.env.PHYSICSLOGIC_PYTHON || "python3",
    ["-B", resolve(root, "scripts/test_meaning_inspection.py"), "--browser-fixture"],
    { cwd: root, encoding: "utf8", timeout: 120000, maxBuffer: 16 * 1024 * 1024 });
  await writeFile(fixturePath, fixtureHtml);
  await page.goto(pathToFileURL(fixturePath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const layout = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  assert.equal(layout.schemaVersion, 7);
  assert.equal(layout.roots.length, 4);
  assert.match(await page.locator("header").textContent(), /Synthetic Lean inspector fixture/);
  await page.locator("#inventory > summary").click();
  await page.locator("#search").fill("Stray.Diamond");
  await page.locator('#inventory-list button[data-declaration="Stray.Diamond"]').click();
  assert.deepEqual(await page.locator("#detail .field-link").evaluateAll(nodes => nodes.map(node => node.dataset.declaration)),
    ["toLeftBranch", "rightRestriction", "remainingRestriction"].map(name => "Stray.Diamond." + name));
  assert.deepEqual(await page.locator("#detail .parent-kind").allTextContents(),
    ["Parent 1: embedded subobject", "Parent 2: reconstructed from shared fields"]);
  await page.setViewportSize({ width: 390, height: 844 });
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
  if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "structure-diamond-mobile.png") });
  await page.locator('#detail .parent-entry[data-embedded="false"] [data-role="projection"]').click();
  assert.equal(await page.locator("#detail > .full-name").textContent(), "Stray.Diamond.toRightBranch");
  const reconstructed = layout.nodes.find(node => node.name === "Stray.Diamond.toRightBranch");
  assert.equal(await page.locator("#detail > pre").nth(1).textContent(), reconstructed.body);
  await page.locator("#back").click();
  await page.locator('#detail .parent-entry[data-embedded="false"] [data-role="structure"]').click();
  assert.equal(await page.locator("#detail > .full-name").textContent(), "Stray.RightBranch");
  await page.locator('#detail .field-link[data-declaration="Stray.RightBranch.rightRestriction"]').click();
  assert.match(await page.locator("#detail > pre").first().textContent(), /ExtraLaw/);
  await page.locator("#root-picker").selectOption("hiddenClaim");
  await page.locator("#search").fill("Stray.HiddenInputs");
  await page.locator('#inventory-list button[data-declaration="Stray.HiddenInputs"]').click();
  assert.deepEqual(await page.locator("#detail .field-metadata").allTextContents(),
    ["Field 1: implicit", "Field 2: instance", "Field 3: explicit"]);
  await page.setViewportSize({ width: 1440, height: 1100 });
  if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "structure-bindings-desktop.png") });
  await page.locator("#root-picker").selectOption("contextualClaim");
  await page.locator("#search").fill("Stray.DependentInputs");
  await page.locator('#inventory-list button[data-declaration="Stray.DependentInputs"]').click();
  assert.deepEqual(await page.locator("#detail .structure-parameters tr[data-context-binder] td:first-child").allTextContents(),
    ["State", "admitted", "reading"]);
  assert.deepEqual(await page.locator("#detail .structure-field .context-type").allTextContents(),
    ["Nat", "Fin count → State", "∀ (index : Fin count), admitted (sample index)", "count = Reading.offset"]);
  const dependent = layout.nodes.find(node => node.name === "Stray.DependentInputs");
  await page.locator('#detail .context-references[data-context-part="6"] > summary').click();
  await page.locator('#detail .context-references[data-context-part="6"] button[data-binder="2"]').click();
  assert.equal(await page.evaluate(() => document.activeElement.dataset.contextBinder), "2");
  assert.equal(await page.evaluate(() => document.activeElement.children[0].textContent), "reading");
  await page.locator('#detail .context-references[data-context-part="4"] > summary').click();
  await page.locator('#detail .context-references[data-context-part="4"] button[data-binder="3"]').click();
  assert.equal(await page.evaluate(() => document.activeElement.dataset.contextBinder), "3");
  await page.locator("#detail .structure-field .field-projection > summary").nth(1).click();
  assert.equal(await page.locator("#detail .structure-field .field-projection pre").nth(1).textContent(), dependent.fields[1].type);
  assert.equal(await page.locator("#detail .structure-field .field-projection pre").nth(1).isVisible(), true);
  await page.locator("#explicit").check();
  assert.match(await page.locator("#detail .structure-field .context-type").nth(3).textContent(), /@Stray.Reading.offset reading/);
  await page.locator("#explicit").uncheck();
  await page.setViewportSize({ width: 390, height: 844 });
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
  if (screenshots) await page.locator("#detail .structure-context").screenshot({ path: resolve(screenshots, "context-dependent-mobile.png") });
  await page.locator('#detail .context-references[data-context-part="6"] > summary').click();
  await page.locator('#detail .context-references[data-context-part="6"] button[data-declaration="Stray.Reading.offset"]').click();
  assert.equal(await page.locator("#detail > .full-name").textContent(), "Stray.Reading.offset");
  await page.setViewportSize({ width: 1440, height: 1100 });
  await checkCompleteSpecifications(page, [fixturePath]);
  await checkExtractionComparison(page, layout, fixturePath);
  console.log("Structure layout browser checks passed: four compiled diagnostic statements, constructor-anchored dependent field contexts, parameter and earlier-field navigation, explicit instance application, preserved full projection types, both diamond parents, proposition-valued restrictions, complete specifications and mobile layout.");
  assert.deepEqual(errors, []);
}
try {
  const context = await browser.newContext({ viewport: { width: 1440, height: 1100 } });
  const page = await context.newPage();
  const errors = [];
  page.on("pageerror", error => errors.push(error.message));
  if (sharedRendererOnly) {
    const reviewPaths = (await readdir(resolve(root, "docs/review"))).filter(name => name.endsWith(".html"))
      .sort().map(name => resolve(root, "docs/review", name));
    assert.equal(reviewPaths.length, REVIEW_PAGE_COUNT);
    await checkReviewPresentation(page, reviewPaths.filter(file =>
      ["GuthRadiationHorizon.html", "WittenSpectralIndex.html", "NuclearExpansionControl.html", "PionCounterterm.html"].some(name => file.endsWith(name))));
    await checkCompleteSpecifications(page, reviewPaths);
    await checkLocalStatementContexts(page, reviewPaths, screenshots);
    await checkStatementReferenceLinks(page, reviewPaths);
    await checkCompactFieldTables(page);
    assert.deepEqual(errors, []);
    console.log("Shared-renderer-only checks completed. Paper-specific browser assertions and compiled fixtures were not run in this mode.");
  } else await checkPaperSpecificPages(page, errors);
} finally {
  try { await browser.close(); }
  finally { for (const directory of fixtureDirectories) await rm(directory, { recursive: true, force: true }); }
}
