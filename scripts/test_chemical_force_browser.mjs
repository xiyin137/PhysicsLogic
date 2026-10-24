import assert from "node:assert/strict";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

export async function checkChemicalForces(page, path, screenshots) {
  await page.goto(pathToFileURL(path).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const report = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const prefix = "PhysicsLogic.Papers.Onsager1931.ChemicalTriangleFormulaReadout";
  const controls = "PhysicsLogic.Papers.Onsager1931.ReciprocalRelationsFramework.Countermodels";
  assert.equal(report.roots.length, 28);
  assert.equal(await page.locator("#exercise-list > section").count(), 11);
  assert.match(await page.locator("header").textContent(), /not an exact nonlinear kinetic claim/);
  assert.match(await page.locator("footer").textContent(), /microscopic reversibility remain separate/);
  for (const selected of report.roots) {
    const node = report.nodes.find(item => item.name === selected.root);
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
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    }
    if (selected.root === report.primaryRoot) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["formulas", "conserving"]);
      assert.match(node.type, /deltaA \+ deltaB \+ deltaC = 0/);
      assert.match(node.type, /HasDerivAt/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "chemical-conserved-derivative-desktop.png") });
    }
    if (selected.root.endsWith("forces_agree_on_conserved_variations_iff_they_differ_by_a_common_shift")) {
      assert.match(node.type, /∃/);
      assert.match(node.type, /forceC = readout.forceCValue \+ offset/);
    }
    if (selected.root.endsWith("changing_total_amount_is_not_the_fixed_number_variation")) {
      assert.deepEqual(node.statement.binders, []);
      assert.match(node.type, /¬HasDerivAt/);
    }
    if (selected.root.endsWith("the_exact_force_substitution_still_agrees_to_first_order")) {
      assert.deepEqual(node.statement.binders, []);
      assert.match(node.type, /=\s*0\s*∧/);
      assert.match(node.type, /HasDerivAt/);
    }
    if (selected.root.endsWith("arbitrarily_small_displacements_do_not_make_the_linearized_substitution_exact")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["positive"]);
      assert.match(node.type, /displacement < tolerance/);
      assert.match(node.type, /SourceFormulaAt/);
      assert.match(node.type, /massActionRatesAt/);
      assert.match(node.type, /forceLawRatesAt/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "chemical-finite-error-desktop.png") });
    }
    if (selected.root.endsWith("a_relative_displacement_cutoff_gives_a_uniform_force_error_tolerance")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["positive", "gas", "temperature"]);
      assert.match(node.type, /0 < min/);
      assert.match(node.type, /∀ \(reference displacement/);
      assert.match(node.type, /\|displacement \/ reference\|/);
      assert.match(node.type, /0 < reference \+ displacement/);
      assert.match(node.type, /tolerance \* \|readout.linearizedForceAt/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "chemical-relative-control-desktop.png") });
    }
    if (selected.root.endsWith("absolute_displacement_does_not_control_the_force_error_uniformly")) {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["positive"]);
      assert.match(node.type, /displacement < cutoff/);
      assert.match(node.type, /displacement \/ reference = 1/);
      assert.match(node.type, /1 - Real.log 2/);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "chemical-absolute-smallness-mobile.png") });
    }
  }
  await page.locator("#meaning-view").click();
  if (!await page.locator("#inventory").evaluate(node => node.open)) await page.locator("#inventory > summary").click();
  for (const name of ["FormulaDomainAt", "idealFreeEnergyAt", "EquationThreeSevenAt", "EquationThreeEightAt",
      "EquationThreeNineAt", "EquationThreeTenAt", "SourceFormulaAt", "equilibriumChemicalTriangleFormula",
      "wrongChemicalTriangleFormula", "PositiveChemicalRateLaw", "logarithmicForceAt", "linearizedForceAt",
      "forceLawRatesAt", "massActionRatesAt", "displacedChemicalTriangleFormula"]) {
    const qualified = (name.startsWith("equilibrium") || name.startsWith("wrong") || name.startsWith("Positive") || name.startsWith("displaced") ? controls : prefix) + "." + name;
    const node = report.nodes.find(item => item.name === qualified);
    const selected = report.roots.find(root => root.declarations.includes(qualified));
    assert.ok(selected);
    await page.locator("#root-picker").selectOption(selected.root);
    await page.locator("#search").fill(qualified);
    await page.locator(`#inventory-list button[data-declaration="${qualified}"]`).click();
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").nth(1).textContent(), explicit ? node.explicitBody : node.body);
    }
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
    if (name === "EquationThreeEightAt") {
      assert.match(node.body, /deltaA \+ deltaB \+ deltaC = 0/);
      await page.locator("#explicit").uncheck();
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "chemical-variation-contract-mobile.png") });
    }
    if (name === "EquationThreeNineAt") {
      assert.match(node.body, /HasDerivAt/);
      assert.match(node.body, /linearizedForceAt/);
      assert.doesNotMatch(node.body, /approximatelyEqualAt/);
      await page.locator("#explicit").uncheck();
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "chemical-first-order-contract-mobile.png") });
    }
    if (name === "EquationThreeTenAt") {
      assert.match(node.body, /massActionRatesAt/);
      assert.match(node.body, /equilibriumAmountCValue/);
      assert.match(node.body, /linearizedForceAt/);
      assert.doesNotMatch(node.body, /readout.forceAValue/);
    }
  }
  assert.doesNotMatch(report.nodes.find(node => node.name === prefix).type, /approximatelyEqualAt/);
  console.log("Chemical-force browser checks passed: twenty-eight exact statements, eleven exercises, fifteen literal definitions, conserved variations, calibrated forces, actual first-order expansion, stationary reference and mass-action kinetics, positive nearby family, arbitrarily small finite-displacement mismatch, quantitative relative-force control, explicit positive uniform ratio cutoff, absolute-smallness counterexample, explicit printing, mobile layout and pending human review.");
}
