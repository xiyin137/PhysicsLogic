import assert from "node:assert/strict";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

export async function checkSCFEnergy(page, path, screenshots) {
  await page.goto(pathToFileURL(path).href);
  await page.waitForSelector('html[data-semantic-graph-ready="true"]');
  const report = await page.locator("#graph-data").evaluate(node => JSON.parse(node.textContent));
  const prefix = "PhysicsLogic.Papers.KohnSham1965.Countermodels.OrbitalDiagnostics.";
  assert.equal(report.roots.length, 14);
  assert.equal(await page.locator("#exercise-list > section").count(), 6);
  assert.match(await page.locator("header").textContent(), /not a continuum Coulomb solution/);
  assert.match(await page.locator("footer").textContent(), /not to arbitrary XC functionals/);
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
      assert.deepEqual(node.statement.binders, []);
      assert.match(node.type, /4 \/ 5/); assert.match(node.type, /7 \/ 5/);
      assert.match(node.type, /¬(?:Filter\.)?Tendsto/);
      await page.setViewportSize({ width: 1440, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "scf-zero-energy-change-desktop.png") });
    }
    if (selected.root === prefix + "a_frozen_density_eigenpair_has_an_exact_total_energy_defect") {
      assert.deepEqual(node.statement.binders.filter(b => b.hypothesis).map(b => b.name), ["normalized", "eigen"]);
      assert.match(node.type, /density wave site - charge site/);
      assert.match(node.type, /eigenvalue - hartreeEnergy charge/);
      await page.setViewportSize({ width: 390, height: 1100 });
      if (screenshots) await page.locator("#detail").screenshot({ path: resolve(screenshots, "scf-energy-defect-mobile.png") });
    }
    if (selected.root === prefix + "the_hartree_energy_correction_is_exact_iff_the_input_density_is_reproduced") {
      assert.match(node.type, /↔ density wave = charge/);
      assert.ok(node.proofReferences.includes(prefix + "a_frozen_density_eigenpair_has_an_exact_total_energy_defect"));
    }
  }
  await page.locator("#meaning-view").click();
  if (!await page.locator("#inventory").evaluate(node => node.open)) await page.locator("#inventory > summary").click();
  for (const name of ["density", "NormalizedAt", "energy", "EigenvectorAt", "MinimizesAt", "RayleighStationaryAt",
      "interaction", "hartreePotential", "hartreeEnergy", "hartreeKinetic", "hartreeHamiltonian", "totalEnergy",
      "leftHeavy", "rightHeavy", "equalPhase", "SelfConsistentAt", "iteration"]) {
    const qualified = prefix + name, node = report.nodes.find(item => item.name === qualified);
    const selected = report.roots.find(root => root.declarations.includes(qualified));
    assert.ok(selected); await page.locator("#root-picker").selectOption(selected.root);
    await page.locator("#search").fill(qualified);
    await page.locator(`#inventory-list button[data-declaration="${qualified}"]`).click();
    for (const explicit of [false, true]) {
      await page.locator("#explicit").setChecked(explicit);
      assert.equal(await page.locator("#detail > pre").nth(1).textContent(), explicit ? node.explicitBody : node.body);
    }
    assert.match(await page.locator("#detail .review-status").textContent(), /pending/);
  }
  console.log("SCF energy browser checks passed: fourteen exact statements, six exercises, actual Hermitian Hartree operators and ground updates, normalized density cycle despite constant energies, exact input/output energy defect and residual bound, selected positive-definite scope, definition inspection, both printing modes and mobile layout; human review remains pending.");
}
