import assert from "node:assert/strict";
import { assertPendingReview } from "./test_semantic_review_status.mjs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

export async function checkAppliedPredicates(page, paths, screenshots) {
  let statements = 0, localScopes = 0;
  for (const path of paths) {
    await page.goto(pathToFileURL(path).href);
    await page.waitForSelector('html[data-semantic-graph-ready="true"]');
    const report = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
    const before = JSON.stringify(report);
    for (const root of report.roots) {
      const node = report.nodes.find(item => item.name === root.root);
      await page.locator("#meaning-view").click();
      await page.locator("#root-picker").selectOption(root.root);
      const expansions = node.appliedPredicates;
      assert.equal(await page.locator("#detail .applied-predicates").count(), expansions.entries.length ? 1 : 0);
      if (!expansions.entries.length) continue;
      statements++;
      const local = expansions.scope === "local";
      if (local) localScopes++;
      const context = local ? node.localStatementContext : node.statement;
      const binders = context[local ? "entries" : "binders"];
      for (const explicit of [false, true]) {
        await page.locator("#explicit").setChecked(explicit);
        await page.locator("#detail .applied-predicates > summary").click();
        const text = (item, key) => item[explicit ? "explicit" + key[0].toUpperCase() + key.slice(1) : key];
        assert.ok(expansions.entries.every(entry => entry.kernelChecked === true));
        assert.equal(report.humanSemanticApproval, false);
        for (const width of [1440, 390, 320]) {
          await page.setViewportSize({ width, height: 1100 });
          const actual = await page.locator("#detail .applied-predicates").evaluate(panel =>
            [...panel.querySelectorAll(".applied-predicate")].map(entry => ({
              part: entry.dataset.part, scope: entry.dataset.scope,
              original: entry.querySelector(".predicate-original").textContent,
              definition: entry.querySelector(".predicate-definition").textContent,
              expression: entry.querySelector(".predicate-expansion").textContent,
              binders: [...entry.querySelectorAll(".part-binders button")].map(button => Number(button.dataset.binder)),
              declarations: [...entry.querySelectorAll(".part-declarations button")].map(button => button.dataset.declaration),
              visible: entry.querySelector(".predicate-expansion").checkVisibility(),
              clipped: [...entry.querySelectorAll("pre,button")].some(element => element.scrollWidth > element.clientWidth + 1),
            })));
          assert.deepEqual(actual, expansions.entries.map(entry => ({
            part: entry.part, scope: expansions.scope,
            original: entry.part === "conclusion" ? text(context, "conclusion") : text(binders[Number(entry.part)], "type"),
            definition: entry.definition, expression: text(entry, "expression"),
            binders: entry.references.binders, declarations: entry.references.declarations, visible: true, clipped: false,
          })), root.root);
          assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
          if (screenshots && !explicit && node.name === "Stray.localPredicate" && width === 320)
            await page.locator("#detail .applied-predicates").screenshot({ path: resolve(screenshots, "applied-predicate-local-mobile.png") });
          if (screenshots && !explicit && path.endsWith("DensityVariational.html") && root.root === report.primaryRoot && width === 1440)
            await page.locator("#detail .applied-predicates").screenshot({ path: resolve(screenshots, "applied-predicate-density-desktop.png") });
        }
      }
      const first = expansions.entries[0];
      const panel = page.locator("#detail .applied-predicates");
      const source = panel.locator(".predicate-definition").first();
      await source.focus(); await page.keyboard.press("Enter");
      assert.equal(await page.locator("#detail > .full-name").textContent(), first.definition);
      assert.equal(await page.locator("#root-picker").inputValue(), root.root);
      await page.locator("#back").click();
      assert.equal(await page.locator("#detail > .full-name").textContent(), root.root);
      await panel.locator(":scope > summary").click();
      if (first.references.binders.length) {
        const index = first.references.binders[0];
        const target = panel.locator(".part-binders button").first();
        await target.focus(); await page.keyboard.press("Enter");
        const selector = local ? `[data-local-entry="${index}"]` : `.statement-part[data-part="${index}"]`;
        assert.equal(await page.locator("#detail " + selector).evaluate(element => element === document.activeElement), true);
      }
      await assertPendingReview(page);
    }
    assert.equal(await page.locator("#graph-data").evaluate(node => JSON.stringify(JSON.parse(node.textContent))), before);
  }
  assert.ok(statements > 4); assert.ok(localScopes > 0);
  console.log(`Applied predicate browser checks passed: ${statements} statements, ${localScopes} local scopes, exact original and substituted forms, instance and proof arguments, keyboard definition and binder navigation, no external expansion or review changes, both printing modes and desktop/mobile layouts.`);
}
