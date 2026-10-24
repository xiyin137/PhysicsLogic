import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

export async function checkInspectionNotebook(page, fixturePath, variants, screenshots) {
  await page.goto(pathToFileURL(fixturePath).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const checks = await page.evaluate(({ before, after }) => {
    const api = globalThis.PhysicsLogicNotebook;
    const check = (condition, label) => { if (!condition) throw new Error(label); };
    const unchanged = JSON.stringify(before);
    const note = api.create(before, "Stray.Law", "diamondClaim", "question", "Does the strict boundary match the intended regime?");
    const inherited = api.create(before, "Stray.Diamond", "diamondClaim", "concern", "Inspect both inherited restrictions.");
    check(api.attachment(note, before) === "matching", "Current project attachment");
    check(api.attachment(note, after) === "stale", "Actually recompiled predicate change");
    check(api.attachment(inherited, after) === "stale", "Actually recompiled inherited restriction change");
    const unrelated = structuredClone(before); unrelated.sourceSnapshot = "c".repeat(64);
    check(api.attachment(note, unrelated) === "matching", "Unrelated snapshot change is not a changed project meaning fingerprint");
    const sourceOnly = structuredClone(before);
    sourceOnly.nodes.find(node => node.name === note.declaration).review.fingerprint = "d".repeat(64);
    check(api.attachment(note, sourceOnly) === "stale", "Source fingerprint changes conservatively invalidate attachment");
    const missing = { ...before, nodes: before.nodes.filter(node => node.name !== note.declaration) };
    check(api.attachment(note, missing) === "outside", "Absent declarations are not considered current");
    const external = api.create(before, before.externalNodes[0].name, "diamondClaim", "observation", "Only a type boundary was inspected.");
    check(api.attachment(external, before) === "matching", "Current external type attachment");
    check(api.attachment(external, unrelated) === "stale", "External notes conservatively track the whole extraction snapshot");
    const moved = { ...before, nodes: before.nodes.filter(node => node.name !== note.declaration),
      externalNodes: [...before.externalNodes, before.nodes.find(node => node.name === note.declaration)] };
    check(api.attachment(note, moved) === "stale", "Expanded project meaning cannot become an approved external boundary");
    check(api.decode(api.encode([note, inherited])).length === 2, "Exact export round trip");
    check(api.merge([note], [note, inherited]).length === 2, "Idempotent lossless merge");
    check(api.merge([note], [api.create(after, note.declaration, "diamondClaim", "observation", "A new inspection does not erase the old question.")]).length === 2,
      "Earlier and later versions remain separate");
    const rejected = [];
    const rejects = (label, run) => { try { run(); } catch { rejected.push(label); return; } throw new Error("Accepted " + label); };
    for (const [key, value] of [["id", "bad"], ["declaration", ""], ["argument", ""], ["scope", "reviewed"],
      ["fingerprint", "bad"], ["kind", "approved"], ["kind", "__proto__"], ["text", " "], ["text", "x".repeat(8001)],
      ["createdAt", "2026-02-30T00:00:00.000Z"], ["createdAt", "yesterday"]]) {
      rejects(key + String(value).slice(0, 20), () => api.merge([{ ...note, [key]: value }]));
    }
    rejects("approval field", () => api.merge([{ ...note, approved: true }]));
    rejects("conflicting ID", () => api.merge([note], [{ ...note, text: "Different content" }]));
    rejects("duplicate JSON key", () => api.decode(api.encode([note]).replace('"version":1', '"version":1,"version":1')));
    rejects("duplicate entry", () => api.decode(JSON.stringify({ format: "physicslogic-inspection-notebook", version: 1,
      semanticApproval: false, entries: [note, note] })));
    rejects("approval import", () => api.decode(api.encode([note]).replace('"semanticApproval":false', '"semanticApproval":true')));
    rejects("ledger import", () => api.decode('{"schemaVersion":1,"records":[]}'));
    rejects("HTML import", () => api.decode("<script>alert(1)</script>"));
    rejects("oversized import", () => api.decode(" ".repeat(api.limit + 1)));
    rejects("too many entries", () => api.merge(Array(api.maximum + 1).fill(note)));
    const values = new Map();
    const storage = { get length() { return values.size; }, key: i => [...values.keys()][i],
      getItem: key => values.get(key) ?? null, setItem: (key, value) => values.set(key, value) };
    check(api.persist(storage, [note]).length === 0, "First persistence");
    api.persist(storage, [inherited]); api.persist(storage, [note]);
    check(api.load(storage).entries.length === 2 && values.size === 2, "Independent tab writes retain both entries");
    const originalStorage = JSON.stringify([...values]);
    rejects("storage conflict", () => api.persist(storage, [external, { ...note, text: "Conflict" }]));
    check(JSON.stringify([...values]) === originalStorage, "Conflicts rejected before writing any entry");
    values.set(api.prefix + "broken", "invalid");
    check(api.load(storage).entries.length === 2 && api.load(storage).errors.length === 1, "Corrupt entry does not erase readable notes");
    storage.setItem = () => { throw new Error("Quota exceeded"); };
    check(api.persist(storage, [external]).length === 1, "Storage failure is reported");
    check(JSON.stringify(before) === unchanged, "Notes must not mutate the extracted data or review ledger");
    return { rejected, note, inherited };
  }, variants);
  assert.equal(checks.rejected.length, 21);

  const payload = '</textarea><img src="https://invalid.example/notebook" onerror="alert(1)"> Unresolved boundary question.';
  await page.locator("#detail .write-inspection-note").click();
  await page.locator("#note-kind").selectOption("question");
  await page.locator("#note-text").fill(payload);
  await page.locator("#root-picker").selectOption("hiddenClaim");
  assert.equal(await page.locator("#note-text").inputValue(), "");
  await page.locator("#root-picker").selectOption("diamondClaim");
  assert.equal(await page.locator("#note-text").inputValue(), payload);
  assert.equal(await page.locator("#note-kind").inputValue(), "question");
  await page.locator('#note-form button[type="submit"]').click();
  assert.equal(await page.locator(".notebook-entry").count(), 1);
  assert.equal(await page.locator("#note-text").inputValue(), "");
  assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
  assert.match(await page.locator("#notebook-message").textContent(), /Human review status is unchanged/);
  await page.reload(); await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  assert.equal(await page.locator(".notebook-entry").count(), 1);
  await page.locator("#inspection-panel > summary").click();
  await page.locator(".notebook-entry > summary").click();
  assert.equal(await page.locator(".note-content").textContent(), payload);
  assert.equal(await page.locator("#inspection-panel img").count(), 0);

  const downloading = page.waitForEvent("download");
  await page.locator("#export-notebook").click();
  const download = await downloading;
  const exported = await readFile(await download.path(), "utf8");
  const original = JSON.parse(exported);
  assert.equal(original.semanticApproval, false);
  assert.equal(original.entries[0].text, payload);
  const upload = async contents => {
    await page.locator("#notebook-file").setInputFiles({ name: "inspection-notes.json", mimeType: "application/json", buffer: Buffer.from(contents) });
    await page.waitForFunction(() => document.getElementById("notebook-file").value === "");
  };
  await upload(exported);
  assert.equal(await page.locator(".notebook-entry").count(), 1);
  const prior = structuredClone(original), entry = prior.entries[0];
  entry.id = "00000000-0000-4000-8000-000000000001"; entry.fingerprint = "b".repeat(64);
  await upload(JSON.stringify(prior));
  assert.equal(await page.locator('.notebook-entry[data-attachment="stale"]').count(), 1);
  const outside = structuredClone(prior);
  outside.entries[0].id = "00000000-0000-4000-8000-000000000002";
  outside.entries[0].declaration = "Not.In.This.Extraction";
  await upload(JSON.stringify(outside));
  assert.equal(await page.locator('.notebook-entry[data-attachment="outside"]').count(), 1);
  const conflict = structuredClone(original); conflict.entries[0].text = "Must not overwrite the original.";
  await upload(JSON.stringify(conflict));
  assert.match(await page.locator("#notebook-message").textContent(), /Import rejected: Conflicting/);
  assert.equal(await page.locator(".notebook-entry").count(), 3);
  await upload(exported.replace('"semanticApproval":false', '"semanticApproval":true'));
  assert.match(await page.locator("#notebook-message").textContent(), /Import rejected/);
  assert.equal(await page.locator(".notebook-entry").count(), 3);
  assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
  await page.locator('.notebook-entry[data-attachment="stale"] > summary').click();
  for (const width of [1440, 390, 320]) {
    await page.setViewportSize({ width, height: 1100 });
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    assert.ok(await page.locator("#note-text").evaluate(node => parseFloat(getComputedStyle(node).fontSize) >= 16));
    if (screenshots && width !== 390) await page.locator("#inspection-panel").screenshot({
      path: resolve(screenshots, width === 1440 ? "inspection-notebook-desktop.png" : "inspection-notebook-mobile.png") });
  }
  await page.setViewportSize({ width: 1440, height: 1100 });
  await page.locator('.notebook-entry[data-attachment="stale"] button').click();
  assert.equal(await page.locator("#detail > .full-name").textContent(), "diamondClaim");
  await page.locator("#specification-view").click();
  await page.locator('.specification-declaration[data-declaration="Stray.Diamond"] .write-inspection-note').click();
  assert.equal(await page.locator("#note-declaration").textContent(), "Stray.Diamond");
  assert.equal(await page.locator("#detail").isVisible(), true);
  const second = await page.context().newPage();
  try {
    await second.goto(pathToFileURL(fixturePath).href);
    await second.waitForSelector('html[data-semantic-graph-ready="true"]');
    await second.locator("#detail .write-inspection-note").click();
    await second.locator("#note-text").fill("Second-tab inspection, not approval.");
    await second.locator('#note-form button[type="submit"]').click();
    await page.waitForFunction(() => document.querySelectorAll(".notebook-entry").length === 4);
    await page.locator("#note-text").fill("First-tab follow-up retains the other tab's note.");
    await page.locator('#note-form button[type="submit"]').click();
    await second.waitForFunction(() => document.querySelectorAll(".notebook-entry").length === 5);
  } finally { await second.close(); }
  await page.evaluate(() => {
    const api = globalThis.PhysicsLogicNotebook, stored = api.load(localStorage).entries[0];
    localStorage.setItem(api.prefix + stored.id, api.encode([{ ...stored, text: "Conflicting later storage content" }]));
  });
  const conflictDownload = page.waitForEvent("download"); await page.locator("#export-notebook").click();
  const conflictExport = JSON.parse(await readFile(await (await conflictDownload).path(), "utf8"));
  assert.equal(conflictExport.entries.length, 5);
  assert.ok(!conflictExport.entries.some(item => item.text === "Conflicting later storage content"));
  assert.match(await page.locator("#notebook-message").textContent(), /Storage merge failed; exporting/);
  await page.evaluate(() => Object.defineProperty(window, "localStorage", { get() { throw new Error("Storage denied for test"); } }));
  await page.locator("#note-text").fill("Retain this in memory when storage is denied.");
  await page.locator('#note-form button[type="submit"]').click();
  assert.equal(await page.locator(".notebook-entry").count(), 6);
  assert.match(await page.locator("#notebook-storage").textContent(), /Keep this tab open and export/);
  const fallbackDownload = page.waitForEvent("download"); await page.locator("#export-notebook").click();
  const fallback = await fallbackDownload;
  assert.equal(JSON.parse(await readFile(await fallback.path(), "utf8")).entries.length, 6);
  assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
  assert.equal(await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent).nodes.every(item => item.review.status === "pending")), true);
  console.log("Inspection notebook passed: compiled predicate/inherited-field version changes, 21 rejected inputs/conflicts, immutable merge, browser reload, two-tab retention, storage failure with export, inert text, current/stale/absent scope, complete-view navigation and mobile layouts; no human approval recorded.");
}
