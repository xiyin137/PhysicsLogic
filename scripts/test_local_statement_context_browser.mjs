import assert from "node:assert/strict";
import { assertPendingReview } from "./test_semantic_review_status.mjs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

export async function checkLocalStatementContexts(page, paths, screenshots) {
  let contexts = 0, definitions = 0;
  for (const path of paths) {
    await page.goto(pathToFileURL(path).href);
    await page.waitForSelector('html[data-semantic-graph-ready="true"]');
    const report = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
    assert.equal(report.schemaVersion, 7);
    for (const root of report.roots) {
      const node = report.nodes.find(item => item.name === root.root), context = node.localStatementContext;
      await page.locator("#root-picker").selectOption(root.root);
      assert.equal(await page.locator("#detail .local-statement-context").count(), context ? 1 : 0);
      if (!context) continue;
      contexts++; definitions += context.entries.filter(entry => entry.defined).length;
      assert.equal(context.reconstructionChecked, true);
      for (const explicit of [false, true]) {
        await page.locator("#explicit").setChecked(explicit);
        await page.locator("#detail .local-statement-context > summary").click();
        const text = (item, key) => item[explicit ? "explicit" + key[0].toUpperCase() + key.slice(1) : key];
        const actual = await page.locator("#detail .local-statement-context").evaluate(panel => ({
          entries: [...panel.querySelectorAll(".local-statement-entry")].map(entry => ({
            position: Number(entry.dataset.localEntry), name: entry.querySelector(".local-name").textContent,
            kind: entry.querySelector(".local-kind").textContent, type: entry.querySelector(".local-type").textContent,
            value: entry.querySelector(".local-value")?.textContent ?? null,
            visible: entry.querySelector(".local-type").checkVisibility() &&
              (!entry.querySelector(".local-value") || entry.querySelector(".local-value").checkVisibility()),
          })),
          conclusion: panel.querySelector(".local-conclusion").textContent,
          references: [...panel.querySelectorAll(".local-references")].map(part => ({
            key: part.dataset.localPart,
            binders: [...part.querySelectorAll(".part-binders button")].map(button => Number(button.dataset.binder)),
            declarations: [...part.querySelectorAll(".part-declarations button")].map(button => button.dataset.declaration),
          })),
        }));
        assert.deepEqual(actual.entries, context.entries.map((entry, index) => ({
          position: index, name: (index + 1) + ": " + entry.name,
          kind: entry.defined ? (entry.propositionValued ? "Defined proof, not an independent hypothesis" : "Local data definition") :
            entry.binding + (entry.propositionValued ? " hypothesis" : " parameter"),
          type: text(entry, "type"), value: entry.defined ? text(entry, "value") : null, visible: true,
        })));
        assert.equal(actual.conclusion, text(context, "conclusion"));
        const references = context.entries.flatMap((entry, index) => [
          { key: index + ":type", ...entry.references },
          ...(entry.defined ? [{ key: index + ":value", ...entry.valueReferences }] : []),
        ]);
        references.push({ key: "conclusion", ...context.conclusionReferences });
        assert.deepEqual(actual.references, references);
      }
      await page.locator("#explicit").uncheck();
      await page.locator("#inference-view").click();
      assert.deepEqual(await page.locator("#diagram .hypothesis > strong").allTextContents(),
        context.entries.filter(entry => !entry.defined && entry.propositionValued).map(entry => entry.name));
      assert.equal(await page.locator("#diagram .conclusion > pre").textContent(), context.conclusion);
      await page.locator('#diagram .inspect-local-entry[data-local-entry-target="conclusion"]').click();
      assert.equal(await page.evaluate(() => document.activeElement.dataset.localEntry), "conclusion");
      const referring = context.entries.findIndex(entry => entry.defined && entry.valueReferences.binders.length);
      if (referring >= 0) {
        const disclosure = page.locator(`#detail .local-references[data-local-part="${referring}:value"]`);
        await disclosure.locator("summary").click();
        await disclosure.locator(".part-binders button").first().focus();
        await page.keyboard.press("Enter");
        assert.equal(await page.evaluate(() => Number(document.activeElement.dataset.localEntry)),
          context.entries[referring].valueReferences.binders[0]);
      }
      for (const width of [1440, 390, 320]) {
        await page.setViewportSize({ width, height: 1100 });
        assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth));
        const snapshot = root.root === "Stray.localData" ? "fixture" :
          root.root.endsWith("bounded_antipodal_residuals_do_not_identify_an_exact_coefficient") ? "hubble" : null;
        if (screenshots && snapshot && width !== 320) {
          await page.locator("#detail .local-statement-context").screenshot({ path: resolve(screenshots,
            `local-context-${snapshot}-${width === 1440 ? "desktop" : "mobile"}.png`) });
        }
      }
      await page.locator("#specification-view").click();
      const article = page.locator(`#specification article[data-declaration="${root.root}"]`);
      await article.locator(".local-statement-context > summary").click();
      assert.deepEqual(await article.locator(".local-value").allTextContents(),
        context.entries.filter(entry => entry.defined).map(entry => entry.value));
      await assertPendingReview(page, root.root, article);
      await page.locator("#meaning-view").click();
      const direct = context.entries.flatMap((entry, index) => entry.defined ?
        entry.valueReferences.declarations.map(name => ({ index, name })) : [])
        .find(item => report.nodes.some(node => node.name === item.name));
      if (direct) {
        await page.locator("#detail .local-statement-context > summary").click();
        const disclosure = page.locator(`#detail .local-references[data-local-part="${direct.index}:value"]`);
        await disclosure.locator("summary").click();
        await disclosure.locator(`button[data-declaration="${direct.name}"]`).click();
        assert.equal(await page.locator("#detail > .full-name").textContent(), direct.name);
        await page.locator("#back").click();
        assert.equal(await page.locator("#detail > .full-name").textContent(), root.root);
      }
    }
  }
  assert.ok(contexts > 0 && definitions >= contexts);
  console.log(`Local statement contexts passed: ${contexts} selected contexts, ${definitions} assigned definitions, exact types/values/references, defined proofs distinct from hypotheses, scoped inference and keyboard navigation, complete-view parity, both printing modes and desktop/mobile layout.`);
}
