import assert from "node:assert/strict";

// Review state is extraction metadata; hiding a repeated badge must not promote it.
export async function assertPendingReview(page, declaration, region = page.locator("#detail")) {
  const name = declaration ?? await page.locator("#detail > .full-name").textContent();
  const node = await page.locator("#graph-data").evaluate((script, selected) =>
    JSON.parse(script.textContent).nodes.find(item => item.name === selected), name);
  assert.ok(node, "Selected project declaration is missing from the extraction: " + name);
  assert.equal(node.review.status, "pending", "Presentation changes must not promote human review: " + name);
  assert.equal(await region.locator(".review-status").count(), 0,
    "An unreviewed declaration must not gain a visible reviewed/stale record or repeated pending badge");
}

export async function assertAllPendingReviews(page) {
  const report = await page.locator("#graph-data").evaluate(script => JSON.parse(script.textContent));
  assert.ok(report.nodes.length > 0);
  assert.equal(report.humanSemanticApproval, false);
  for (const node of report.nodes) assert.equal(node.review.status, "pending", node.name);
}

export async function assertSourceOwnership(page, expectedPath) {
  const name = await page.locator("#detail > .full-name").textContent();
  const source = await page.locator("#graph-data").evaluate((script, selected) => {
    const report = JSON.parse(script.textContent);
    const node = report.nodes.find(item => item.name === selected);
    if (!node) return null;
    const path = report.moduleSources?.[node.module] ||
      (node.module.startsWith("PhysicsLogic.") ? node.module.replaceAll(".", "/") + ".lean" : null);
    return { path, hash: report.sourceFiles?.[path] };
  }, name);
  assert.ok(source, name);
  assert.equal(source.path, expectedPath, "Source ownership metadata changed: " + name);
  assert.match(source.hash, /^[0-9a-f]{64}$/, "Owning source must remain pinned in the extraction");
  assert.equal(await page.locator('#detail a[href*=".lean"]').count(), 0,
    "Declaration inspection must not replace code with a whole-file link");
}
