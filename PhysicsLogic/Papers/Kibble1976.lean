import PhysicsLogic.Framework.CausalDomainDefectFormation
import PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Formal Logic of Kibble 1976

This module parses T. W. B. Kibble's original paper
*Topology of Cosmic Domains and Strings*, Journal of Physics A 9 (1976),
1387-1398.

The formalization keeps the paper's logical stages distinct:

* a hot expanding universe cools through a symmetry-restoring transition;
* random, sufficiently separated local vacuum choices form a nonequilibrium
  protodomain structure whose initial scale is set by a correlation-length
  calculation;
* disconnected vacuum components obstruct interpolation across two-cell
  boundaries and trap domain walls;
* noncontractible loops around three-cell edges trap strings;
* noncontractible surfaces around four-cell vertices trap monopoles;
* the one-in-four string and one-in-eight monopole estimates additionally use
  uncorrelated choices and shortest-path interpolation;
* wall and string evolution is assessed separately from formation;
* present monopole density, detailed string effectiveness, and the physical
  relevance of a possible global pi-three invariant remain unresolved.

The printed one-loop thermal potential, critical temperature, broken-phase
order parameter, and correlation length are retained as value-level
propositions. Initial-production fractions are evaluated normalized weights
of three-domain and four-domain orientation configurations. Unbiasedness,
independence, and the shortest-path geometric reduction remain separate
assumptions; the original paper does not prove the continuum reduction.
Loop evaluation, homotopy calculations, defect solutions, network evolution,
annihilation, and gravitational bounds remain explicit proposition-valued
inputs. Lean checks their composition and preserves Kibble's qualifications.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kibble1976

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly

universe u

/-- Typed token for Kibble's original protodomain-topology derivation. -/
inductive KibbleDefectFormationDerivation where
  | protodomainsAndNoncontractibleFourDomainSurface
deriving DecidableEq, Repr

/-- The one-loop illustrative `O(N)` transition on journal p. 1389. -/
structure FiniteTemperatureSymmetryBreakingReadout where
  orderParameterComponentCountValue : Nat
  scalarCouplingValue : Real
  gaugeCouplingValue : Real
  zeroTemperatureVacuumMagnitudeValue : Real
  aboveCriticalTemperatureValue : Real
  belowCriticalTemperatureValue : Real
  criticalTemperatureValue : Real
  normalPhaseOrderParameterMagnitudeValue : Real
  orderedPhaseOrderParameterMagnitudeValue : Real
  effectivePotentialValueAt : Real → Real → Real

namespace FiniteTemperatureSymmetryBreakingReadout

def FormulaDomainAt
    (readout : FiniteTemperatureSymmetryBreakingReadout) : Prop :=
  2 ≤ readout.orderParameterComponentCountValue ∧
    0 < readout.scalarCouplingValue ∧
      0 < readout.gaugeCouplingValue ∧
        0 < readout.zeroTemperatureVacuumMagnitudeValue ∧
          0 < readout.belowCriticalTemperatureValue ∧
            readout.belowCriticalTemperatureValue <
                readout.criticalTemperatureValue ∧
              readout.criticalTemperatureValue <
                  readout.aboveCriticalTemperatureValue ∧
                0 ≤ readout.normalPhaseOrderParameterMagnitudeValue ∧
                  0 ≤ readout.orderedPhaseOrderParameterMagnitudeValue

/-- The printed scalar and gauge one-loop thermal potential, equation (3). -/
def EquationThreeThermalEffectivePotentialAt
    (readout : FiniteTemperatureSymmetryBreakingReadout) : Prop :=
  ∀ orderParameter temperature,
    readout.effectivePotentialValueAt orderParameter temperature =
      (1 / 8 : Real) * readout.scalarCouplingValue ^ 2 *
          (orderParameter ^ 2 -
            readout.zeroTemperatureVacuumMagnitudeValue ^ 2) ^ 2 +
        (1 / 48 : Real) *
          (((readout.orderParameterComponentCountValue : Real) + 2) *
              readout.scalarCouplingValue ^ 2 +
            6 * ((readout.orderParameterComponentCountValue : Real) - 1) *
              readout.gaugeCouplingValue ^ 2) *
            temperature ^ 2 * orderParameter ^ 2

/-- Equation (4), with its essential gauge-to-scalar coupling ratio. -/
def EquationFourCriticalTemperatureAt
    (readout : FiniteTemperatureSymmetryBreakingReadout) : Prop :=
  readout.criticalTemperatureValue =
    readout.zeroTemperatureVacuumMagnitudeValue /
      Real.sqrt
        (((readout.orderParameterComponentCountValue : Real) + 2) / 12 +
          ((readout.orderParameterComponentCountValue : Real) - 1) / 2 *
            (readout.gaugeCouplingValue ^ 2 /
              readout.scalarCouplingValue ^ 2))

/-- Equation (5), together with the source's unbroken normal-phase value. -/
def EquationFiveBrokenPhaseOrderParameterAt
    (readout : FiniteTemperatureSymmetryBreakingReadout) : Prop :=
  readout.normalPhaseOrderParameterMagnitudeValue = 0 ∧
    readout.orderedPhaseOrderParameterMagnitudeValue ^ 2 =
      readout.zeroTemperatureVacuumMagnitudeValue ^ 2 *
        (1 - readout.belowCriticalTemperatureValue ^ 2 /
          readout.criticalTemperatureValue ^ 2)

def SourceFormulaAt
    (readout : FiniteTemperatureSymmetryBreakingReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationThreeThermalEffectivePotentialAt ∧
      readout.EquationFourCriticalTemperatureAt ∧
        readout.EquationFiveBrokenPhaseOrderParameterAt

theorem equation_five_forces_nonzero_broken_phase_order_parameter
    (readout : FiniteTemperatureSymmetryBreakingReadout)
    (domain : readout.FormulaDomainAt)
    (equation : readout.EquationFiveBrokenPhaseOrderParameterAt) :
    0 < readout.orderedPhaseOrderParameterMagnitudeValue := by
  have vacuumPositive := domain.2.2.2.1
  have belowPositive := domain.2.2.2.2.1
  have belowCritical := domain.2.2.2.2.2.1
  have criticalPositive := lt_trans belowPositive belowCritical
  have differencePositive :
      0 < readout.criticalTemperatureValue -
        readout.belowCriticalTemperatureValue :=
    sub_pos.mpr belowCritical
  have sumPositive :
      0 < readout.criticalTemperatureValue +
        readout.belowCriticalTemperatureValue :=
    add_pos criticalPositive belowPositive
  have squareBelow :
      readout.belowCriticalTemperatureValue ^ 2 <
        readout.criticalTemperatureValue ^ 2 := by
    nlinarith [mul_pos differencePositive sumPositive]
  have criticalSquarePositive :
      0 < readout.criticalTemperatureValue ^ 2 := by
    positivity
  have fractionBelowOne :
      readout.belowCriticalTemperatureValue ^ 2 /
          readout.criticalTemperatureValue ^ 2 < 1 :=
    (div_lt_iff₀ criticalSquarePositive).2 (by nlinarith)
  have brokenSquarePositive :
      0 < readout.zeroTemperatureVacuumMagnitudeValue ^ 2 *
        (1 - readout.belowCriticalTemperatureValue ^ 2 /
          readout.criticalTemperatureValue ^ 2) := by
    exact mul_pos (by positivity) (sub_pos.mpr fractionBelowOne)
  have nonnegative := domain.2.2.2.2.2.2.2.2
  nlinarith [equation.2]

namespace Countermodels

noncomputable def namedBrokenPhaseWithoutThermalPotential :
    FiniteTemperatureSymmetryBreakingReadout where
  orderParameterComponentCountValue := 2
  scalarCouplingValue := 1
  gaugeCouplingValue := 1
  zeroTemperatureVacuumMagnitudeValue := 1
  aboveCriticalTemperatureValue := 2
  belowCriticalTemperatureValue := 1 / 2
  criticalTemperatureValue := 1
  normalPhaseOrderParameterMagnitudeValue := 0
  orderedPhaseOrderParameterMagnitudeValue := 1
  effectivePotentialValueAt := fun _ _ => 0

def NamedBrokenPhaseAt
    (readout : FiniteTemperatureSymmetryBreakingReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.normalPhaseOrderParameterMagnitudeValue = 0 ∧
      0 < readout.orderedPhaseOrderParameterMagnitudeValue

theorem named_broken_phase_does_not_supply_printed_thermal_potential :
    NamedBrokenPhaseAt namedBrokenPhaseWithoutThermalPotential ∧
      ¬namedBrokenPhaseWithoutThermalPotential.SourceFormulaAt := by
  constructor
  · norm_num [NamedBrokenPhaseAt, FormulaDomainAt,
      namedBrokenPhaseWithoutThermalPotential]
  · intro source
    have potential := source.2.1 0 0
    norm_num [namedBrokenPhaseWithoutThermalPotential] at potential

noncomputable def gaugeBlindThermalPotentialReadout :
    FiniteTemperatureSymmetryBreakingReadout where
  orderParameterComponentCountValue := 2
  scalarCouplingValue := 1
  gaugeCouplingValue := 1
  zeroTemperatureVacuumMagnitudeValue := 1
  aboveCriticalTemperatureValue := 2
  belowCriticalTemperatureValue := 1 / 2
  criticalTemperatureValue := 1
  normalPhaseOrderParameterMagnitudeValue := 0
  orderedPhaseOrderParameterMagnitudeValue := 1
  effectivePotentialValueAt := fun orderParameter temperature =>
    (1 / 8 : Real) * (orderParameter ^ 2 - 1) ^ 2 +
      (1 / 48 : Real) * 4 * temperature ^ 2 * orderParameter ^ 2

def GaugeBlindThermalPotentialAt
    (readout : FiniteTemperatureSymmetryBreakingReadout) : Prop :=
  ∀ orderParameter temperature,
    readout.effectivePotentialValueAt orderParameter temperature =
      (1 / 8 : Real) * readout.scalarCouplingValue ^ 2 *
          (orderParameter ^ 2 -
            readout.zeroTemperatureVacuumMagnitudeValue ^ 2) ^ 2 +
        (1 / 48 : Real) *
          (((readout.orderParameterComponentCountValue : Real) + 2) *
            readout.scalarCouplingValue ^ 2) *
            temperature ^ 2 * orderParameter ^ 2

theorem gauge_blind_potential_does_not_supply_original_gauge_thermal_term :
    gaugeBlindThermalPotentialReadout.FormulaDomainAt ∧
      GaugeBlindThermalPotentialAt gaugeBlindThermalPotentialReadout ∧
        ¬gaugeBlindThermalPotentialReadout.EquationThreeThermalEffectivePotentialAt := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [FormulaDomainAt, gaugeBlindThermalPotentialReadout]
  · intro orderParameter temperature
    norm_num [gaugeBlindThermalPotentialReadout]
  · intro equation
    have wrong := equation 1 1
    norm_num [gaugeBlindThermalPotentialReadout] at wrong
    have distinct : (1 : Real) / 12 ≠ 1 / 48 * (4 + 6 * 1) := by
      norm_num
    exact distinct wrong

end Countermodels

end FiniteTemperatureSymmetryBreakingReadout

/--
The finite orientation chambers used in the paper's initial-defect estimate.
The reduction from continuous vacuum geometry to these chambers remains an
explicit physical assumption; it is not a proof of the geometric probability
statement omitted from the original paper.
-/
structure VacuumOrientationChamberEnsemble (domainCount : Nat) where
  localOrientationWeight : Fin domainCount -> Bool -> Rat
  configurationWeight : (Fin domainCount -> Bool) -> Rat
  shortestPathObstruction : (Fin domainCount -> Bool) -> Bool

namespace VacuumOrientationChamberEnsemble

/-- A simplex encloses the vacuum origin when all oriented chamber signs agree. -/
def orientationSignsAgree
    {domainCount : Nat}
    (configuration : Fin domainCount -> Bool) : Bool :=
  let positiveCount :=
    ((Finset.univ : Finset (Fin domainCount)).filter fun domain =>
      configuration domain = true).card
  decide (positiveCount = 0 || positiveCount = domainCount)

/-- Uncorrelated domain orientations factor their actual configuration weights. -/
def IndependentVacuumChoicesAt
    {domainCount : Nat}
    (ensemble : VacuumOrientationChamberEnsemble domainCount) : Prop :=
  forall configuration,
    ensemble.configurationWeight configuration =
      Finset.univ.prod fun domain =>
        ensemble.localOrientationWeight domain (configuration domain)

/-- No preferred vacuum orientation gives equal weight to both sign chambers. -/
def UnbiasedVacuumChoicesAt
    {domainCount : Nat}
    (ensemble : VacuumOrientationChamberEnsemble domainCount) : Prop :=
  forall domain,
    ensemble.localOrientationWeight domain true = (1 / 2 : Rat) /\
      ensemble.localOrientationWeight domain false = (1 / 2 : Rat)

/--
The shortest-path geometric reduction is retained as an independent premise:
the selected interpolations trap a defect precisely in the all-agree chambers.
-/
def ShortestPathOrientationObstructionAt
    {domainCount : Nat}
    (ensemble : VacuumOrientationChamberEnsemble domainCount) : Prop :=
  forall configuration,
    ensemble.shortestPathObstruction configuration =
      orientationSignsAgree configuration

/-- Actual total weight of all sampled domain-orientation configurations. -/
def totalConfigurationWeight
    {domainCount : Nat}
    (ensemble : VacuumOrientationChamberEnsemble domainCount) : Rat :=
  Finset.univ.sum ensemble.configurationWeight

/-- Actual weight of configurations with the specified topological obstruction. -/
def trappedConfigurationWeight
    {domainCount : Nat}
    (ensemble : VacuumOrientationChamberEnsemble domainCount) : Rat :=
  Finset.univ.sum fun configuration =>
    if ensemble.shortestPathObstruction configuration then
      ensemble.configurationWeight configuration
    else
      0

/-- Initial production probability is a normalized physical event weight. -/
def initialDefectProbability
    {domainCount : Nat}
    (ensemble : VacuumOrientationChamberEnsemble domainCount) : Rat :=
  ensemble.trappedConfigurationWeight / ensemble.totalConfigurationWeight

/-- Independent unbiased orientations with the source shortest-path event. -/
def unbiasedShortestPathEnsemble
    (domainCount : Nat) : VacuumOrientationChamberEnsemble domainCount where
  localOrientationWeight := fun _ _ => 1 / 2
  configurationWeight := fun _ =>
    Finset.univ.prod fun _ : Fin domainCount => (1 / 2 : Rat)
  shortestPathObstruction := orientationSignsAgree

theorem independent_unbiased_shortest_path_ensemble_is_canonical
    {domainCount : Nat}
    (ensemble : VacuumOrientationChamberEnsemble domainCount)
    (independent : ensemble.IndependentVacuumChoicesAt)
    (unbiased : ensemble.UnbiasedVacuumChoicesAt)
    (shortestPath : ensemble.ShortestPathOrientationObstructionAt) :
    ensemble = unbiasedShortestPathEnsemble domainCount := by
  have localWeight :
      ensemble.localOrientationWeight =
        fun (_ : Fin domainCount) (_ : Bool) => (1 / 2 : Rat) := by
    funext domain orientation
    cases orientation with
    | false => exact (unbiased domain).2
    | true => exact (unbiased domain).1
  have configurationWeight :
      ensemble.configurationWeight =
        (unbiasedShortestPathEnsemble domainCount).configurationWeight := by
    funext configuration
    calc
      ensemble.configurationWeight configuration =
          Finset.univ.prod fun domain =>
            ensemble.localOrientationWeight domain (configuration domain) :=
        independent configuration
      _ = (unbiasedShortestPathEnsemble domainCount).configurationWeight
          configuration := by
        simp [localWeight, unbiasedShortestPathEnsemble]
  have obstruction :
      ensemble.shortestPathObstruction = orientationSignsAgree :=
    funext shortestPath
  cases ensemble with
  | mk localWeights configurationWeights event =>
      dsimp at localWeight configurationWeight obstruction
      cases localWeight
      cases configurationWeight
      cases obstruction
      rfl

theorem unbiased_three_domain_chambers_compute_one_quarter :
    (unbiasedShortestPathEnsemble 3).totalConfigurationWeight = 1 /\
      (unbiasedShortestPathEnsemble 3).trappedConfigurationWeight = 1 / 4 /\
        (unbiasedShortestPathEnsemble 3).initialDefectProbability = 1 / 4 := by
  decide +kernel

theorem unbiased_four_domain_chambers_compute_one_eighth :
    (unbiasedShortestPathEnsemble 4).totalConfigurationWeight = 1 /\
      (unbiasedShortestPathEnsemble 4).trappedConfigurationWeight = 1 / 8 /\
        (unbiasedShortestPathEnsemble 4).initialDefectProbability = 1 / 8 := by
  decide +kernel

def biasedIndependentShortestPathEnsemble
    (domainCount : Nat) : VacuumOrientationChamberEnsemble domainCount where
  localOrientationWeight := fun _ orientation =>
    if orientation then 3 / 4 else 1 / 4
  configurationWeight := fun configuration =>
    Finset.univ.prod fun domain =>
      if configuration domain then (3 / 4 : Rat) else 1 / 4
  shortestPathObstruction := orientationSignsAgree

def correlatedUnbiasedShortestPathEnsemble
    (domainCount : Nat) : VacuumOrientationChamberEnsemble domainCount where
  localOrientationWeight := fun _ _ => 1 / 2
  configurationWeight := fun configuration =>
    if orientationSignsAgree configuration then 1 / 2 else 0
  shortestPathObstruction := orientationSignsAgree

def unbiasedEnsembleWithoutShortestPathObstruction
    (domainCount : Nat) : VacuumOrientationChamberEnsemble domainCount :=
  { unbiasedShortestPathEnsemble domainCount with
      shortestPathObstruction := fun _ => false }

theorem biased_independent_three_domain_choices_change_string_fraction :
    (biasedIndependentShortestPathEnsemble 3).IndependentVacuumChoicesAt /\
      ShortestPathOrientationObstructionAt
          (biasedIndependentShortestPathEnsemble 3) /\
        initialDefectProbability
            (biasedIndependentShortestPathEnsemble 3) = 7 / 16 /\
          ¬UnbiasedVacuumChoicesAt
            (biasedIndependentShortestPathEnsemble 3) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · decide +kernel
  · intro unbiased
    have impossible := (unbiased (0 : Fin 3)).1
    norm_num [biasedIndependentShortestPathEnsemble] at impossible

theorem biased_independent_four_domain_choices_change_monopole_fraction :
    (biasedIndependentShortestPathEnsemble 4).IndependentVacuumChoicesAt /\
      ShortestPathOrientationObstructionAt
          (biasedIndependentShortestPathEnsemble 4) /\
        initialDefectProbability
            (biasedIndependentShortestPathEnsemble 4) = 41 / 128 /\
          ¬UnbiasedVacuumChoicesAt
            (biasedIndependentShortestPathEnsemble 4) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · decide +kernel
  · intro unbiased
    have impossible := (unbiased (0 : Fin 4)).1
    norm_num [biasedIndependentShortestPathEnsemble] at impossible

theorem unbiased_correlated_choices_do_not_give_source_string_fraction :
    (correlatedUnbiasedShortestPathEnsemble 3).UnbiasedVacuumChoicesAt /\
      ShortestPathOrientationObstructionAt
          (correlatedUnbiasedShortestPathEnsemble 3) /\
        initialDefectProbability
            (correlatedUnbiasedShortestPathEnsemble 3) = 1 /\
          ¬IndependentVacuumChoicesAt
            (correlatedUnbiasedShortestPathEnsemble 3) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, ?_, ?_⟩
  · decide +kernel
  · intro independent
    have impossible := independent (fun _ => true)
    have unequal :
        (correlatedUnbiasedShortestPathEnsemble 3).configurationWeight
              (fun _ => true) ≠
          Finset.univ.prod fun domain : Fin 3 =>
            (correlatedUnbiasedShortestPathEnsemble 3).localOrientationWeight
              domain true := by
      decide +kernel
    exact unequal impossible

theorem independent_unbiased_choices_without_shortest_path_form_no_string :
    IndependentVacuumChoicesAt
        (unbiasedEnsembleWithoutShortestPathObstruction 3) /\
      UnbiasedVacuumChoicesAt
          (unbiasedEnsembleWithoutShortestPathObstruction 3) /\
        initialDefectProbability
            (unbiasedEnsembleWithoutShortestPathObstruction 3) = 0 /\
          ¬ShortestPathOrientationObstructionAt
            (unbiasedEnsembleWithoutShortestPathObstruction 3) := by
  refine ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · decide +kernel
  · intro shortestPath
    have impossible := shortestPath (fun _ => true)
    change false = true at impossible
    contradiction

theorem string_and_monopole_chamber_arities_produce_distinct_fractions :
    (unbiasedShortestPathEnsemble 3).initialDefectProbability = 1 / 4 /\
      (unbiasedShortestPathEnsemble 4).initialDefectProbability = 1 / 8 /\
        (unbiasedShortestPathEnsemble 3).initialDefectProbability ≠
          (unbiasedShortestPathEnsemble 4).initialDefectProbability := by
  decide +kernel

/-- Unnormalized chamber counts make the two favorable orientations explicit. -/
def equallyCountedShortestPathEnsemble
    (domainCount : Nat) : VacuumOrientationChamberEnsemble domainCount where
  localOrientationWeight := fun _ _ => 1
  configurationWeight := fun _ => 1
  shortestPathObstruction := orientationSignsAgree

theorem actual_chamber_counts_distinguish_strings_from_monopoles :
    (equallyCountedShortestPathEnsemble 3).totalConfigurationWeight = 8 /\
      (equallyCountedShortestPathEnsemble 3).trappedConfigurationWeight = 2 /\
        (equallyCountedShortestPathEnsemble 3).initialDefectProbability =
            1 / 4 /\
          (equallyCountedShortestPathEnsemble 4).totalConfigurationWeight =
              16 /\
            (equallyCountedShortestPathEnsemble 4).trappedConfigurationWeight =
                2 /\
              (equallyCountedShortestPathEnsemble 4).initialDefectProbability =
                1 / 8 := by
  decide +kernel

theorem favorable_configuration_weight_is_not_normalized_probability :
    (equallyCountedShortestPathEnsemble 3).trappedConfigurationWeight = 2 /\
      (equallyCountedShortestPathEnsemble 3).initialDefectProbability =
          1 / 4 /\
        (equallyCountedShortestPathEnsemble 3).trappedConfigurationWeight ≠
          (equallyCountedShortestPathEnsemble 3).initialDefectProbability := by
  decide +kernel

/-- Actual selected vacuum vectors for a circle triangle or sphere tetrahedron. -/
structure RationalVacuumSimplex
    (domainCount ambientDimension : Nat) where
  vacuumAt : Fin domainCount -> Fin ambientDimension -> Rat

namespace RationalVacuumSimplex

/-- Every selected order parameter must lie on its unit vacuum manifold. -/
def vacuaOnUnitManifold
    {domainCount ambientDimension : Nat}
    (simplex : RationalVacuumSimplex domainCount ambientDimension) : Bool :=
  decide
    (((Finset.univ : Finset (Fin domainCount)).filter fun domain =>
      Finset.univ.sum
          (fun coordinate : Fin ambientDimension =>
            simplex.vacuumAt domain coordinate ^ 2) ≠
        1).card = 0)

def orientedArea
    (first second : Fin 2 -> Rat) : Rat :=
  first 0 * second 1 - first 1 * second 0

/-- Signed barycentric coefficients of the selected circular-vacuum triangle. -/
def circleOrientationCoefficient
    (simplex : RationalVacuumSimplex 3 2)
    (domain : Fin 3) : Rat :=
  if domain = 0 then
    orientedArea (simplex.vacuumAt 1) (simplex.vacuumAt 2)
  else if domain = 1 then
    orientedArea (simplex.vacuumAt 2) (simplex.vacuumAt 0)
  else
    orientedArea (simplex.vacuumAt 0) (simplex.vacuumAt 1)

def scalarTripleProduct
    (first second third : Fin 3 -> Rat) : Rat :=
  first 0 * (second 1 * third 2 - second 2 * third 1) -
    first 1 * (second 0 * third 2 - second 2 * third 0) +
      first 2 * (second 0 * third 1 - second 1 * third 0)

/-- Signed barycentric coefficients of the selected spherical-vacuum tetrahedron. -/
def sphereOrientationCoefficient
    (simplex : RationalVacuumSimplex 4 3)
    (domain : Fin 4) : Rat :=
  if domain = 0 then
    scalarTripleProduct
      (simplex.vacuumAt 1) (simplex.vacuumAt 2) (simplex.vacuumAt 3)
  else if domain = 1 then
    -scalarTripleProduct
      (simplex.vacuumAt 0) (simplex.vacuumAt 2) (simplex.vacuumAt 3)
  else if domain = 2 then
    scalarTripleProduct
      (simplex.vacuumAt 0) (simplex.vacuumAt 1) (simplex.vacuumAt 3)
  else
    -scalarTripleProduct
      (simplex.vacuumAt 0) (simplex.vacuumAt 1) (simplex.vacuumAt 2)

/-- Zero barycentric coefficients are boundary cases, not trapped interiors. -/
def nondegenerateOrientationCoefficients
    {domainCount : Nat}
    (coefficient : Fin domainCount -> Rat) : Bool :=
  decide
    (((Finset.univ : Finset (Fin domainCount)).filter fun domain =>
      coefficient domain = 0).card = 0)

/-- A circular vacuum traps a string when its actual triangle encloses zero. -/
def circularVacuumTrapsString
    (simplex : RationalVacuumSimplex 3 2) : Bool :=
  simplex.vacuaOnUnitManifold &&
    nondegenerateOrientationCoefficients simplex.circleOrientationCoefficient &&
      orientationSignsAgree fun domain =>
        decide (0 < simplex.circleOrientationCoefficient domain)

/-- A spherical vacuum traps a monopole when its actual tetrahedron encloses zero. -/
def sphericalVacuumTrapsMonopole
    (simplex : RationalVacuumSimplex 4 3) : Bool :=
  simplex.vacuaOnUnitManifold &&
    nondegenerateOrientationCoefficients simplex.sphereOrientationCoefficient &&
      orientationSignsAgree fun domain =>
        decide (0 < simplex.sphereOrientationCoefficient domain)

def circularVacuaEnclosingOrigin : RationalVacuumSimplex 3 2 where
  vacuumAt := fun domain coordinate =>
    if domain = 0 then
      if coordinate = 0 then 1 else 0
    else if domain = 1 then
      if coordinate = 0 then -3 / 5 else 4 / 5
    else
      if coordinate = 0 then -3 / 5 else -4 / 5

def circularVacuaWithinSemicircle : RationalVacuumSimplex 3 2 where
  vacuumAt := fun domain coordinate =>
    if domain = 0 then
      if coordinate = 0 then 1 else 0
    else if domain = 1 then
      if coordinate = 0 then 3 / 5 else 4 / 5
    else
      if coordinate = 0 then 3 / 5 else -4 / 5

def sphericalVacuaEnclosingOrigin : RationalVacuumSimplex 4 3 where
  vacuumAt := fun domain coordinate =>
    if domain = 0 then
      if coordinate = 0 then 1 else 0
    else if domain = 1 then
      if coordinate = 0 then -3 / 5
      else if coordinate = 1 then 4 / 5
      else 0
    else if domain = 2 then
      if coordinate = 0 then -3 / 5
      else if coordinate = 1 then -12 / 25
      else 16 / 25
    else
      if coordinate = 0 then -3 / 5
      else if coordinate = 1 then -12 / 25
      else -16 / 25

def sphericalVacuaWithinHemisphere : RationalVacuumSimplex 4 3 where
  vacuumAt := fun domain coordinate =>
    if domain = 0 then
      if coordinate = 0 then 1 else 0
    else if domain = 1 then
      if coordinate = 0 then 3 / 5
      else if coordinate = 1 then 4 / 5
      else 0
    else if domain = 2 then
      if coordinate = 0 then 3 / 5
      else if coordinate = 1 then -12 / 25
      else 16 / 25
    else
      if coordinate = 0 then 3 / 5
      else if coordinate = 1 then -12 / 25
      else -16 / 25

theorem actual_circle_vacuum_vectors_distinguish_string_obstruction :
    circularVacuaEnclosingOrigin.vacuaOnUnitManifold = true /\
      circularVacuaWithinSemicircle.vacuaOnUnitManifold = true /\
        circularVacuaEnclosingOrigin.circularVacuumTrapsString = true /\
          circularVacuaWithinSemicircle.circularVacuumTrapsString = false := by
  decide +kernel

theorem actual_sphere_vacuum_vectors_distinguish_monopole_obstruction :
    sphericalVacuaEnclosingOrigin.vacuaOnUnitManifold = true /\
      sphericalVacuaWithinHemisphere.vacuaOnUnitManifold = true /\
        sphericalVacuaEnclosingOrigin.sphericalVacuumTrapsMonopole = true /\
          sphericalVacuaWithinHemisphere.sphericalVacuumTrapsMonopole =
            false := by
  decide +kernel

theorem circle_signed_coefficients_cancel_actual_vacuum_vectors :
    forall coordinate : Fin 2,
      Finset.univ.sum
          (fun domain : Fin 3 =>
            circularVacuaEnclosingOrigin.circleOrientationCoefficient domain *
              circularVacuaEnclosingOrigin.vacuumAt domain coordinate) =
        0 := by
  intro coordinate
  fin_cases coordinate <;> decide +kernel

theorem sphere_signed_coefficients_cancel_actual_vacuum_vectors :
    forall coordinate : Fin 3,
      Finset.univ.sum
          (fun domain : Fin 4 =>
            sphericalVacuaEnclosingOrigin.sphereOrientationCoefficient domain *
              sphericalVacuaEnclosingOrigin.vacuumAt domain coordinate) =
        0 := by
  intro coordinate
  fin_cases coordinate <;> decide +kernel

end RationalVacuumSimplex

end VacuumOrientationChamberEnsemble

structure Kibble1976Types where
  Description : Type u
  Universe : Type u
  SymmetryGroup : Type u
  Subgroup : Type u
  VacuumManifold : Type u
  Phase : Type u
  Temperature : Type u
  Transition : Type u
  Domain : Type u
  OrderParameter : Type u
  Boundary : Type u
  Edge : Type u
  Vertex : Type u
  Path : Type u
  Loop : Type u
  Surface : Type u
  Defect : Type u
  Scale : Type u
  Time : Type u
  Regime : Type u

inductive Kibble1976Theory where
  | cosmicDomainTopology
deriving DecidableEq, Repr

inductive Kibble1976World where
  | selectedHotBigBangUniverse
deriving DecidableEq, Repr

/--
Paper-local physical data and proposition-valued relations. No field stores a
proof of domain formation, a homotopy classification, a production estimate,
or a cosmological conclusion.
-/
structure CosmicDomainFramework (T : Kibble1976Types) where
  description : T.Description
  cosmos : T.Universe
  symmetryGroup : T.SymmetryGroup
  unbrokenSubgroup : T.Subgroup
  vacuumManifold : T.VacuumManifold
  circleVacuumManifold : T.VacuumManifold
  twoSphereVacuumManifold : T.VacuumManifold
  normalPhase : T.Phase
  orderedPhase : T.Phase
  aboveCriticalTemperature : T.Temperature
  belowCriticalTemperature : T.Temperature
  criticalTemperature : T.Temperature
  transition : T.Transition
  domainFamily : T.Domain → Prop
  stringEstimateDomainFamily : T.Domain → Prop
  monopoleEstimateDomainFamily : T.Domain → Prop
  orderParameterIn : T.Domain → T.OrderParameter
  wallLeftDomain : T.Domain
  wallRightDomain : T.Domain
  wallBoundary : T.Boundary
  wallPath : T.Path
  stringEdge : T.Edge
  stringLoop : T.Loop
  monopoleVertex : T.Vertex
  monopoleSurface : T.Surface
  wall : T.Defect
  string : T.Defect
  monopole : T.Defect
  correlationScale : T.Scale
  formationTime : T.Time
  laterTime : T.Time
  formationRegime : T.Regime
  evolutionRegime : T.Regime
  finiteTemperatureSymmetryBreakingReadout :
    FiniteTemperatureSymmetryBreakingReadout

  correlationScaleValueAt : T.Scale → Real
  orderParameterComponentCountValueAt : T.SymmetryGroup → Nat
  scalarMassValueAt : T.Transition → Real
  scalarCouplingValueAt : T.Transition → Real
  gaugeCouplingValueAt : T.Transition → Real
  zeroTemperatureVacuumMagnitudeValueAt : T.Transition → Real
  temperatureValueAt : T.Temperature → Real
  normalPhaseOrderParameterMagnitudeValueAt : T.Transition → Real
  orderParameterMagnitudeValueAt : T.Transition → Real
  thermalEffectivePotentialValueAt : T.Transition → Real → Real → Real
  initialStringVacuumChambersAt :
    (T.Domain → Prop) → T.VacuumManifold → T.Defect → T.Edge →
      VacuumOrientationChamberEnsemble 3
  initialMonopoleVacuumChambersAt :
    (T.Domain → Prop) → T.VacuumManifold → T.Defect → T.Vertex →
      VacuumOrientationChamberEnsemble 4

  descriptionValidAt : T.Description → T.Regime → Prop
  hotBigBangDescriptionAt : T.Universe → T.Regime → Prop
  universeExpandsAndCoolsThroughAt :
    T.Universe → T.Transition → T.Temperature → T.Regime → Prop
  temperatureAboveCriticalAt :
    T.Temperature → T.Temperature → T.Regime → Prop
  temperatureBelowCriticalAt :
    T.Temperature → T.Temperature → T.Regime → Prop
  symmetryRestoredInPhaseAt :
    T.SymmetryGroup → T.Phase → T.Temperature → T.Regime → Prop
  symmetryBrokenToSubgroupInPhaseAt :
    T.SymmetryGroup → T.Subgroup → T.Phase → T.Temperature →
      T.Regime → Prop
  symmetryGroupContinuousAt : T.SymmetryGroup → T.Regime → Prop
  symmetryGroupLeavesLawInvariantAt : T.SymmetryGroup → T.Regime → Prop
  orderParameterIsVacuumStateAt :
    T.OrderParameter → T.VacuumManifold → T.Phase → T.Regime → Prop
  symmetryTransformsVacuumStateAt :
    T.SymmetryGroup → T.OrderParameter → T.OrderParameter → T.Regime → Prop
  isotropySubgroupAt :
    T.Subgroup → T.SymmetryGroup → T.Regime → Prop
  vacuumManifoldIsCosetAt :
    T.VacuumManifold → T.SymmetryGroup → T.Subgroup → T.Regime → Prop
  vacuumManifoldIsCircleAt :
    T.VacuumManifold → T.Regime → Prop
  vacuumManifoldIsTwoSphereAt :
    T.VacuumManifold → T.Regime → Prop
  orderParameterValuesInVacuumManifoldAt :
    T.Phase → T.VacuumManifold → T.Regime → Prop
  phaseTransitionAt :
    T.Universe → T.Transition → T.Phase → T.Phase →
      T.Temperature → T.Regime → Prop

  noVacuumValuePreferredAt :
    T.VacuumManifold → T.Transition → T.Regime → Prop
  randomFluctuationsSelectLocalVacuumAt :
    T.Domain → T.OrderParameter → T.VacuumManifold →
      T.Transition → T.Regime → Prop
  domainBelongsToTransitionAt :
    T.Domain → T.Transition → T.Regime → Prop
  domainsSufficientlySeparatedAt :
    T.Domain → T.Domain → T.Transition → T.Regime → Prop
  orderParameterChoicesUncorrelatedAt :
    T.OrderParameter → T.OrderParameter → T.Transition → T.Regime → Prop
  correlationScaleCalculatedAt :
    T.Scale → T.Transition → T.Regime → Prop
  correlationScaleSetsInitialDomainSizeAt :
    T.Scale → (T.Domain → Prop) → T.Time → T.Regime → Prop
  protodomainStructureFormsAt :
    (T.Domain → Prop) → T.Transition → T.Regime → Prop
  trueGroundStateHasUniformOrderParameterAt :
    T.VacuumManifold → T.Regime → Prop
  domainStructureIsNonequilibriumAt :
    (T.Domain → Prop) → T.Regime → Prop

  domainsMeetOnBoundaryAt :
    T.Domain → T.Domain → T.Boundary → T.Transition → T.Regime → Prop
  continuousPathConnectsDomainValuesAt :
    T.Path → T.Domain → T.Domain → T.VacuumManifold → T.Regime → Prop
  smoothOrderedInterpolationAcrossBoundaryAt :
    T.Path → T.Boundary → T.Transition → T.Regime → Prop
  domainValuesInDistinctConnectedComponentsAt :
    T.Domain → T.Domain → T.VacuumManifold → T.Regime → Prop
  piZeroNontrivialAt : T.VacuumManifold → T.Regime → Prop
  normalPhaseTrappedOnBoundaryAt :
    T.Defect → T.Boundary → T.Transition → T.Regime → Prop
  isDomainWallAt : T.Defect → T.VacuumManifold → T.Regime → Prop

  threeDomainsMeetAlongEdgeAt :
    (T.Domain → Prop) → T.Edge → T.Transition → T.Regime → Prop
  loopInterpolatesAroundEdgeAt :
    T.Loop → (T.Domain → Prop) → T.Edge → T.VacuumManifold →
      T.Regime → Prop
  loopNullHomotopicAt :
    T.Loop → T.VacuumManifold → T.Regime → Prop
  orderedPhaseExtendsAcrossEdgeAt :
    (T.Domain → Prop) → T.Loop → T.Edge → T.Transition →
      T.Regime → Prop
  piOneNontrivialAt : T.VacuumManifold → T.Regime → Prop
  normalPhaseTrappedAlongEdgeAt :
    T.Defect → T.Edge → T.Transition → T.Regime → Prop
  isCosmicStringAt : T.Defect → T.VacuumManifold → T.Regime → Prop

  fourDomainsMeetAtVertexAt :
    (T.Domain → Prop) → T.Vertex → T.Transition → T.Regime → Prop
  surfaceInterpolatesAroundVertexAt :
    T.Surface → (T.Domain → Prop) → T.Vertex →
      T.VacuumManifold → T.Regime → Prop
  surfaceContractibleAt :
    T.Surface → T.VacuumManifold → T.Regime → Prop
  orderedPhaseExtendsAroundVertexAt :
    (T.Domain → Prop) → T.Surface → T.Vertex → T.Transition →
      T.Regime → Prop
  piTwoNontrivialAt : T.VacuumManifold → T.Regime → Prop
  normalPhaseTrappedAtVertexAt :
    T.Defect → T.Vertex → T.Transition → T.Regime → Prop
  isMonopoleAt : T.Defect → T.VacuumManifold → T.Regime → Prop

  shortestPathInterpolationBetweenNeighboringDomainsAt :
    (T.Domain → Prop) → T.VacuumManifold → T.Regime → Prop
  annihilationMechanismsDeterminePresentMonopoleDensityAt :
    T.Defect → T.Regime → Prop
  presentMonopoleDensityCalculatedAt :
    T.Defect → T.Regime → Prop

  wallSurfaceTensionControlsMotionAt :
    T.Defect → T.Regime → Prop
  wallMatterInteractionControlsDampingAt :
    T.Defect → T.Regime → Prop
  wallStructureScaleGrowsAt :
    T.Defect → T.Time → T.Time → T.Regime → Prop
  wallGravityProducesBackgroundAnisotropyAt :
    T.Defect → T.Regime → Prop
  largeScaleDomainWallsObservationallyExcludedAt :
    T.Defect → T.Regime → Prop
  smallInitialBiasCanSelectOnePhaseAt :
    T.Universe → T.Phase → T.Regime → Prop
  unbiasedDiscreteSymmetryModelsDisfavoredAt :
    T.VacuumManifold → T.Regime → Prop
  stringTensionAndMatterControlEvolutionAt :
    T.Defect → T.Regime → Prop
  stringStructureScaleGrowsAt :
    T.Defect → T.Time → T.Time → T.Regime → Prop
  significantPresentStringNumberExpectedAt :
    T.Defect → T.Regime → Prop
  earlyStringNetworkMayAffectCosmologyAt :
    T.Defect → T.Regime → Prop
  detailedStringMechanismEstablishedAt :
    T.Defect → T.Regime → Prop

  lowerHomotopyGroupsTrivialAt :
    T.VacuumManifold → T.Regime → Prop
  finiteUniverseHomeomorphicToThreeSphereAt :
    T.Universe → T.Regime → Prop
  piThreeInvariantMayCharacterizeUniverseAt :
    T.Universe → T.VacuumManifold → T.Regime → Prop
  piThreePhysicalRelevanceEstablishedAt :
    T.Universe → T.VacuumManifold → T.Regime → Prop

  theoryUsesSelectedDefectFormationModelAt :
    Kibble1976Theory →
      CausalDomainDefectFormationModel
        T.Description T.Transition T.Domain T.OrderParameter T.Vertex
          T.Surface T.Defect T.Regime →
      Prop
  selectedDefectFormationModelRepresentsWorldAt :
    CausalDomainDefectFormationModel
        T.Description T.Transition T.Domain T.OrderParameter T.Vertex
          T.Surface T.Defect T.Regime →
      Kibble1976World → Prop
  theoryAcceptsSharedClaimAt :
    Kibble1976Theory →
      CausalDomainDefectFormationModel
        T.Description T.Transition T.Domain T.OrderParameter T.Vertex
          T.Surface T.Defect T.Regime →
      CausalDomainDefectFormationClaim → Prop
  worldRealizesSharedClaimAt :
    Kibble1976World →
      CausalDomainDefectFormationModel
        T.Description T.Transition T.Domain T.OrderParameter T.Vertex
          T.Surface T.Defect T.Regime →
      CausalDomainDefectFormationClaim → Prop

namespace CosmicDomainFramework

variable {T : Kibble1976Types}

/-- The initial string fraction is computed from three actual chamber weights. -/
def initialStringEdgeFractionValueAt
    (framework : CosmicDomainFramework T)
    (domains : T.Domain -> Prop)
    (manifold : T.VacuumManifold)
    (defect : T.Defect)
    (edge : T.Edge) : Real :=
  ((framework.initialStringVacuumChambersAt domains manifold defect edge)
    |>.initialDefectProbability : Rat)

/-- The initial monopole fraction is computed from four actual chamber weights. -/
def initialMonopoleVertexFractionValueAt
    (framework : CosmicDomainFramework T)
    (domains : T.Domain -> Prop)
    (manifold : T.VacuumManifold)
    (defect : T.Defect)
    (vertex : T.Vertex) : Real :=
  ((framework.initialMonopoleVacuumChambersAt domains manifold defect vertex)
    |>.initialDefectProbability : Rat)

/-- The string claim requires the circular vacuum and its evaluated event ratio. -/
def oneInFourInitialEdgesFormStringsAt
    (framework : CosmicDomainFramework T)
    (domains : T.Domain -> Prop)
    (manifold : T.VacuumManifold)
    (defect : T.Defect)
    (edge : T.Edge)
    (regime : T.Regime) : Prop :=
  framework.vacuumManifoldIsCircleAt manifold regime /\
    framework.initialStringEdgeFractionValueAt domains manifold defect edge =
      (1 : Real) / 4

/-- The monopole claim requires the spherical vacuum and its evaluated ratio. -/
def oneInEightInitialVerticesFormMonopolesAt
    (framework : CosmicDomainFramework T)
    (domains : T.Domain -> Prop)
    (manifold : T.VacuumManifold)
    (defect : T.Defect)
    (vertex : T.Vertex)
    (regime : T.Regime) : Prop :=
  framework.vacuumManifoldIsTwoSphereAt manifold regime /\
    framework.initialMonopoleVertexFractionValueAt
        domains manifold defect vertex =
      (1 : Real) / 8

def FiniteTemperaturePhaseSourceFormulaAt
    (framework : CosmicDomainFramework T) : Prop :=
  let readout := framework.finiteTemperatureSymmetryBreakingReadout
  readout.orderParameterComponentCountValue =
      framework.orderParameterComponentCountValueAt framework.symmetryGroup ∧
    readout.scalarCouplingValue =
        framework.scalarCouplingValueAt framework.transition ∧
      readout.gaugeCouplingValue =
          framework.gaugeCouplingValueAt framework.transition ∧
        readout.zeroTemperatureVacuumMagnitudeValue =
            framework.zeroTemperatureVacuumMagnitudeValueAt
              framework.transition ∧
          readout.aboveCriticalTemperatureValue =
              framework.temperatureValueAt
                framework.aboveCriticalTemperature ∧
            readout.belowCriticalTemperatureValue =
                framework.temperatureValueAt
                  framework.belowCriticalTemperature ∧
              readout.criticalTemperatureValue =
                  framework.temperatureValueAt
                    framework.criticalTemperature ∧
                readout.normalPhaseOrderParameterMagnitudeValue =
                    framework.normalPhaseOrderParameterMagnitudeValueAt
                      framework.transition ∧
                  readout.orderedPhaseOrderParameterMagnitudeValue =
                      framework.orderParameterMagnitudeValueAt
                        framework.transition ∧
                    readout.effectivePotentialValueAt =
                        framework.thermalEffectivePotentialValueAt
                          framework.transition ∧
                      readout.SourceFormulaAt

theorem finite_temperature_formula_forces_nonzero_order_parameter
    (framework : CosmicDomainFramework T)
    (formula : framework.FiniteTemperaturePhaseSourceFormulaAt) :
    0 < framework.orderParameterMagnitudeValueAt framework.transition := by
  rcases formula with
    ⟨_, _, _, _, _, _, _, _, orderedValue, _, source⟩
  rw [←orderedValue]
  exact
    framework.finiteTemperatureSymmetryBreakingReadout
      |>.equation_five_forces_nonzero_broken_phase_order_parameter
        source.1 source.2.2.2

def SymmetryBreakingSetup
    (framework : CosmicDomainFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.formationRegime ∧
    framework.hotBigBangDescriptionAt
        framework.cosmos framework.formationRegime ∧
      framework.universeExpandsAndCoolsThroughAt
          framework.cosmos framework.transition
            framework.criticalTemperature framework.formationRegime ∧
        framework.temperatureAboveCriticalAt
            framework.aboveCriticalTemperature framework.criticalTemperature
              framework.formationRegime ∧
          framework.temperatureBelowCriticalAt
              framework.belowCriticalTemperature framework.criticalTemperature
                framework.formationRegime ∧
            framework.symmetryRestoredInPhaseAt
                framework.symmetryGroup framework.normalPhase
                  framework.aboveCriticalTemperature
                    framework.formationRegime ∧
              framework.symmetryBrokenToSubgroupInPhaseAt
                  framework.symmetryGroup framework.unbrokenSubgroup
                    framework.orderedPhase framework.belowCriticalTemperature
                      framework.formationRegime ∧
                framework.isotropySubgroupAt
                    framework.unbrokenSubgroup framework.symmetryGroup
                      framework.formationRegime ∧
                  framework.vacuumManifoldIsCosetAt
                      framework.vacuumManifold framework.symmetryGroup
                        framework.unbrokenSubgroup
                          framework.formationRegime ∧
                    framework.orderParameterValuesInVacuumManifoldAt
                        framework.orderedPhase framework.vacuumManifold
                          framework.formationRegime ∧
                      framework.phaseTransitionAt
                        framework.cosmos framework.transition
                          framework.normalPhase framework.orderedPhase
                            framework.criticalTemperature
                              framework.formationRegime ∧
                        framework.FiniteTemperaturePhaseSourceFormulaAt

theorem finite_temperature_symmetry_breaking_establishes_vacuum_manifold_setup
    (framework : CosmicDomainFramework T)
    (valid :
      framework.descriptionValidAt
        framework.description framework.formationRegime)
    (hotBigBang :
      framework.hotBigBangDescriptionAt
        framework.cosmos framework.formationRegime)
    (cooling :
      framework.universeExpandsAndCoolsThroughAt
        framework.cosmos framework.transition framework.criticalTemperature
          framework.formationRegime)
    (above :
      framework.temperatureAboveCriticalAt
        framework.aboveCriticalTemperature framework.criticalTemperature
          framework.formationRegime)
    (below :
      framework.temperatureBelowCriticalAt
        framework.belowCriticalTemperature framework.criticalTemperature
          framework.formationRegime)
    (restored :
      framework.symmetryRestoredInPhaseAt
        framework.symmetryGroup framework.normalPhase
          framework.aboveCriticalTemperature framework.formationRegime)
    (broken :
      framework.symmetryBrokenToSubgroupInPhaseAt
        framework.symmetryGroup framework.unbrokenSubgroup
          framework.orderedPhase framework.belowCriticalTemperature
            framework.formationRegime)
    (isotropy :
      framework.isotropySubgroupAt
        framework.unbrokenSubgroup framework.symmetryGroup
          framework.formationRegime)
    (coset :
      framework.vacuumManifoldIsCosetAt
        framework.vacuumManifold framework.symmetryGroup
          framework.unbrokenSubgroup framework.formationRegime)
    (orderParameter :
      framework.orderParameterValuesInVacuumManifoldAt
        framework.orderedPhase framework.vacuumManifold
          framework.formationRegime)
    (transition :
      framework.phaseTransitionAt
        framework.cosmos framework.transition framework.normalPhase
          framework.orderedPhase framework.criticalTemperature
            framework.formationRegime)
    (thermalFormula : framework.FiniteTemperaturePhaseSourceFormulaAt) :
    framework.SymmetryBreakingSetup :=
  ⟨valid, hotBigBang, cooling, above, below, restored, broken, isotropy,
    coset, orderParameter, transition, thermalFormula⟩

theorem symmetry_setup_retains_printed_thermal_potential_formulas
    (framework : CosmicDomainFramework T)
    (setup : framework.SymmetryBreakingSetup) :
    framework.FiniteTemperaturePhaseSourceFormulaAt := by
  rcases setup with
    ⟨_, _, _, _, _, _, _, _, _, _, _, thermalFormula⟩
  exact thermalFormula

/--
Kibble's exact continuous law symmetry acts on actual vacuum order-parameter
states in the low-temperature phase. The adapter neither classifies a gauge
transformation as physical nor infers a Goldstone mode.
-/
def toCosmologicalVacuumBreakingContext
    (framework : CosmicDomainFramework T) :
    BreakingContext T.SymmetryGroup T.OrderParameter T.Phase T.Defect where
  continuousSymmetry := fun symmetry =>
    framework.symmetryGroupContinuousAt symmetry framework.formationRegime
  exactLawSymmetry := fun symmetry =>
    framework.symmetryGroupLeavesLawInvariantAt
      symmetry framework.formationRegime
  stateInPhase := fun state phase =>
    framework.orderParameterIsVacuumStateAt
      state framework.vacuumManifold phase framework.formationRegime
  symmetryActs := fun symmetry source target =>
    framework.symmetryTransformsVacuumStateAt
      symmetry source target framework.formationRegime
  gaplessMode := fun _ _ _ => False

/-- The paper-local bridge from subgroup breaking to an inhabited vacuum orbit. -/
def SelectedVacuumOrbitRealizationBridge
    (framework : CosmicDomainFramework T) : Prop :=
  framework.symmetryBrokenToSubgroupInPhaseAt
      framework.symmetryGroup framework.unbrokenSubgroup
        framework.orderedPhase framework.belowCriticalTemperature
          framework.formationRegime →
    framework.symmetryGroupContinuousAt
        framework.symmetryGroup framework.formationRegime ∧
      framework.symmetryGroupLeavesLawInvariantAt
          framework.symmetryGroup framework.formationRegime ∧
        ∃ source target,
          framework.orderParameterIsVacuumStateAt
              source framework.vacuumManifold framework.orderedPhase
                framework.formationRegime ∧
            framework.orderParameterIsVacuumStateAt
                target framework.vacuumManifold framework.orderedPhase
                  framework.formationRegime ∧
              framework.symmetryTransformsVacuumStateAt
                  framework.symmetryGroup source target
                    framework.formationRegime ∧
                target ≠ source

/--
The actual thermal transition realizes an inhabited broken vacuum orbit while
retaining the restored high-temperature phase, coset manifold, and cooling
transition as separate source-level propositions.
-/
theorem cosmological_transition_realizes_continuous_vacuum_orbit_breaking
    (framework : CosmicDomainFramework T)
    (setup : framework.SymmetryBreakingSetup)
    (vacuumOrbit : framework.SelectedVacuumOrbitRealizationBridge) :
    (framework.toCosmologicalVacuumBreakingContext
        |>.SpontaneouslyBrokenIn
          framework.symmetryGroup framework.orderedPhase) ∧
      framework.symmetryRestoredInPhaseAt
          framework.symmetryGroup framework.normalPhase
            framework.aboveCriticalTemperature framework.formationRegime ∧
        framework.vacuumManifoldIsCosetAt
            framework.vacuumManifold framework.symmetryGroup
              framework.unbrokenSubgroup framework.formationRegime ∧
          framework.phaseTransitionAt
            framework.cosmos framework.transition framework.normalPhase
              framework.orderedPhase framework.criticalTemperature
                framework.formationRegime := by
  rcases setup with
    ⟨_valid, _hot, _cooling, _above, _below, restored, broken,
      _isotropy, coset, _values, transition, _thermalFormula⟩
  rcases vacuumOrbit broken with
    ⟨continuous, exact, source, target, sourceVacuum, targetVacuum,
      acts, distinct⟩
  exact
    ⟨⟨continuous, exact, source, target, sourceVacuum, targetVacuum,
      acts, distinct⟩, restored, coset, transition⟩

theorem the_cosmological_vacuum_orbit_retains_law_specific_state_selection
    (framework : CosmicDomainFramework T)
    (setup : framework.SymmetryBreakingSetup)
    (vacuumOrbit : framework.SelectedVacuumOrbitRealizationBridge) :
    (framework.toCosmologicalVacuumBreakingContext.continuousSymmetry
        framework.symmetryGroup) ∧
      ∃ state,
        (framework.toCosmologicalVacuumBreakingContext.toUnclassifiedSymmetryContext
          |>.LawSymmetricSelectedMovedStateAt () framework.symmetryGroup state
            framework.orderedPhase) :=
  (phase_breaking_iff_continuous_exact_symmetry_with_selected_state
    framework.toCosmologicalVacuumBreakingContext framework.symmetryGroup
      framework.orderedPhase).mp
    (framework.cosmological_transition_realizes_continuous_vacuum_orbit_breaking
      setup vacuumOrbit).1

def IndependentProtodomainFamilyAt
    (framework : CosmicDomainFramework T)
    (family : T.Domain → Prop)
    (manifold : T.VacuumManifold) : Prop :=
  (∃ left right,
      family left ∧
        family right ∧
          left ≠ right) ∧
    (∀ domain,
      family domain →
        framework.domainBelongsToTransitionAt
            domain framework.transition framework.formationRegime ∧
          framework.randomFluctuationsSelectLocalVacuumAt
            domain (framework.orderParameterIn domain)
              manifold framework.transition
                framework.formationRegime) ∧
      ∀ left right,
        family left →
          family right →
            left ≠ right →
              framework.domainsSufficientlySeparatedAt
                  left right framework.transition
                    framework.formationRegime ∧
                framework.orderParameterChoicesUncorrelatedAt
                  (framework.orderParameterIn left)
                  (framework.orderParameterIn right)
                      framework.transition framework.formationRegime

def IndependentProtodomainFamily
    (framework : CosmicDomainFramework T) : Prop :=
  framework.IndependentProtodomainFamilyAt
    framework.domainFamily framework.vacuumManifold

/--
Journal p. 1389 equation (7): the scalar correlation length is the inverse
Higgs-scalar mass, and that mass is the scalar coupling times the order
parameter magnitude. The finite-temperature calculation that selects the
formation point remains imported physics; the printed relation does not.
-/
def OriginalCorrelationLengthFormulaAt
    (framework : CosmicDomainFramework T) : Prop :=
  0 < framework.correlationScaleValueAt framework.correlationScale ∧
    0 < framework.scalarCouplingValueAt framework.transition ∧
      0 ≤ framework.orderParameterMagnitudeValueAt framework.transition ∧
        1 / framework.correlationScaleValueAt framework.correlationScale =
          framework.scalarMassValueAt framework.transition ∧
          framework.scalarMassValueAt framework.transition =
            framework.scalarCouplingValueAt framework.transition *
              framework.orderParameterMagnitudeValueAt framework.transition

def ProtodomainFormationCalculation
    (framework : CosmicDomainFramework T) : Prop :=
  framework.SymmetryBreakingSetup →
    framework.FiniteTemperaturePhaseSourceFormulaAt →
    framework.noVacuumValuePreferredAt
        framework.vacuumManifold framework.transition
          framework.formationRegime ∧
      framework.IndependentProtodomainFamily ∧
        framework.correlationScaleCalculatedAt
            framework.correlationScale framework.transition
              framework.formationRegime ∧
          framework.correlationScaleSetsInitialDomainSizeAt
              framework.correlationScale framework.domainFamily
                framework.formationTime framework.formationRegime ∧
            framework.protodomainStructureFormsAt
                framework.domainFamily framework.transition
                  framework.formationRegime ∧
              framework.trueGroundStateHasUniformOrderParameterAt
                  framework.vacuumManifold framework.formationRegime ∧
                framework.domainStructureIsNonequilibriumAt
                  framework.domainFamily framework.formationRegime ∧
                  framework.OriginalCorrelationLengthFormulaAt ∧
                    framework.FiniteTemperaturePhaseSourceFormulaAt

def EstablishedProtodomainFormation
    (framework : CosmicDomainFramework T) : Prop :=
  framework.SymmetryBreakingSetup ∧
    framework.noVacuumValuePreferredAt
        framework.vacuumManifold framework.transition
          framework.formationRegime ∧
      framework.IndependentProtodomainFamily ∧
        framework.correlationScaleCalculatedAt
            framework.correlationScale framework.transition
              framework.formationRegime ∧
          framework.correlationScaleSetsInitialDomainSizeAt
              framework.correlationScale framework.domainFamily
                framework.formationTime framework.formationRegime ∧
            framework.protodomainStructureFormsAt
                framework.domainFamily framework.transition
                  framework.formationRegime ∧
              framework.trueGroundStateHasUniformOrderParameterAt
                  framework.vacuumManifold framework.formationRegime ∧
                framework.domainStructureIsNonequilibriumAt
                  framework.domainFamily framework.formationRegime ∧
                  framework.OriginalCorrelationLengthFormulaAt ∧
                    framework.FiniteTemperaturePhaseSourceFormulaAt

theorem independent_random_vacuum_choices_form_nonequilibrium_protodomains
    (framework : CosmicDomainFramework T)
    (setup : framework.SymmetryBreakingSetup)
    (thermalFormula : framework.FiniteTemperaturePhaseSourceFormulaAt)
    (calculation : framework.ProtodomainFormationCalculation) :
    framework.EstablishedProtodomainFormation :=
  ⟨setup, calculation setup thermalFormula⟩

/--
The protodomain route retains Kibble's equation-(7) correlation-length
relation, not only a named correlation-scale calculation.
-/
theorem protodomain_formation_calculation_retains_original_correlation_length_formula
    (framework : CosmicDomainFramework T)
    (setup : framework.SymmetryBreakingSetup)
    (thermalFormula : framework.FiniteTemperaturePhaseSourceFormulaAt)
    (calculation : framework.ProtodomainFormationCalculation) :
    framework.OriginalCorrelationLengthFormulaAt := by
  rcases calculation setup thermalFormula with
    ⟨_, _, _, _, _, _, _, formula, _thermalFormula⟩
  exact formula

theorem established_protodomain_formation_retains_original_correlation_length_formula
    (framework : CosmicDomainFramework T)
    (protodomains : framework.EstablishedProtodomainFormation) :
    framework.OriginalCorrelationLengthFormulaAt := by
  rcases protodomains with
    ⟨_, _, _, _, _, _, _, _, formula, _thermalFormula⟩
  exact formula

def WallTopologyCalculation
    (framework : CosmicDomainFramework T) : Prop :=
  framework.EstablishedProtodomainFormation →
    framework.domainsMeetOnBoundaryAt
        framework.wallLeftDomain framework.wallRightDomain
          framework.wallBoundary framework.transition
            framework.formationRegime →
      (framework.continuousPathConnectsDomainValuesAt
          framework.wallPath framework.wallLeftDomain
            framework.wallRightDomain framework.vacuumManifold
              framework.formationRegime →
        framework.smoothOrderedInterpolationAcrossBoundaryAt
          framework.wallPath framework.wallBoundary framework.transition
            framework.formationRegime) ∧
        (framework.piZeroNontrivialAt
            framework.vacuumManifold framework.formationRegime →
          framework.domainValuesInDistinctConnectedComponentsAt
              framework.wallLeftDomain framework.wallRightDomain
                framework.vacuumManifold framework.formationRegime →
            ¬framework.smoothOrderedInterpolationAcrossBoundaryAt
                framework.wallPath framework.wallBoundary
                  framework.transition framework.formationRegime ∧
              framework.normalPhaseTrappedOnBoundaryAt
                  framework.wall framework.wallBoundary
                    framework.transition framework.formationRegime ∧
                framework.isDomainWallAt
                  framework.wall framework.vacuumManifold
                    framework.formationRegime)

def WallObstructionSetup
    (framework : CosmicDomainFramework T) : Prop :=
  framework.domainsMeetOnBoundaryAt
      framework.wallLeftDomain framework.wallRightDomain
        framework.wallBoundary framework.transition
          framework.formationRegime ∧
    framework.piZeroNontrivialAt
        framework.vacuumManifold framework.formationRegime ∧
      framework.domainValuesInDistinctConnectedComponentsAt
        framework.wallLeftDomain framework.wallRightDomain
          framework.vacuumManifold framework.formationRegime

def EstablishedWallFormation
    (framework : CosmicDomainFramework T) : Prop :=
  framework.EstablishedProtodomainFormation ∧
    framework.domainsMeetOnBoundaryAt
        framework.wallLeftDomain framework.wallRightDomain
          framework.wallBoundary framework.transition
            framework.formationRegime ∧
      framework.piZeroNontrivialAt
          framework.vacuumManifold framework.formationRegime ∧
        framework.domainValuesInDistinctConnectedComponentsAt
            framework.wallLeftDomain framework.wallRightDomain
              framework.vacuumManifold framework.formationRegime ∧
          ¬framework.smoothOrderedInterpolationAcrossBoundaryAt
              framework.wallPath framework.wallBoundary
                framework.transition framework.formationRegime ∧
            framework.normalPhaseTrappedOnBoundaryAt
                framework.wall framework.wallBoundary
                  framework.transition framework.formationRegime ∧
              framework.isDomainWallAt
                framework.wall framework.vacuumManifold
                  framework.formationRegime

theorem continuous_path_smooths_two_domain_boundary
    (framework : CosmicDomainFramework T)
    (protodomains : framework.EstablishedProtodomainFormation)
    (meeting :
      framework.domainsMeetOnBoundaryAt
        framework.wallLeftDomain framework.wallRightDomain
          framework.wallBoundary framework.transition
            framework.formationRegime)
    (path :
      framework.continuousPathConnectsDomainValuesAt
        framework.wallPath framework.wallLeftDomain
          framework.wallRightDomain framework.vacuumManifold
            framework.formationRegime)
    (calculation : framework.WallTopologyCalculation) :
    framework.smoothOrderedInterpolationAcrossBoundaryAt
      framework.wallPath framework.wallBoundary framework.transition
        framework.formationRegime :=
  (calculation protodomains meeting).1 path

theorem disconnected_vacuum_components_trap_domain_wall
    (framework : CosmicDomainFramework T)
    (protodomains : framework.EstablishedProtodomainFormation)
    (meeting :
      framework.domainsMeetOnBoundaryAt
        framework.wallLeftDomain framework.wallRightDomain
          framework.wallBoundary framework.transition
            framework.formationRegime)
    (piZero :
      framework.piZeroNontrivialAt
        framework.vacuumManifold framework.formationRegime)
    (distinctComponents :
      framework.domainValuesInDistinctConnectedComponentsAt
        framework.wallLeftDomain framework.wallRightDomain
          framework.vacuumManifold framework.formationRegime)
    (calculation : framework.WallTopologyCalculation) :
    framework.EstablishedWallFormation := by
  have trapped :=
    (calculation protodomains meeting).2 piZero distinctComponents
  exact
    ⟨protodomains, meeting, piZero, distinctComponents,
      trapped.1, trapped.2.1, trapped.2.2⟩

def StringTopologyCalculation
    (framework : CosmicDomainFramework T) : Prop :=
  framework.EstablishedProtodomainFormation →
    framework.threeDomainsMeetAlongEdgeAt
        framework.domainFamily framework.stringEdge framework.transition
          framework.formationRegime →
      framework.loopInterpolatesAroundEdgeAt
          framework.stringLoop framework.domainFamily framework.stringEdge
            framework.vacuumManifold framework.formationRegime →
        (framework.loopNullHomotopicAt
            framework.stringLoop framework.vacuumManifold
              framework.formationRegime →
          framework.orderedPhaseExtendsAcrossEdgeAt
            framework.domainFamily framework.stringLoop framework.stringEdge
              framework.transition framework.formationRegime) ∧
          (framework.piOneNontrivialAt
              framework.vacuumManifold framework.formationRegime →
            ¬framework.loopNullHomotopicAt
                framework.stringLoop framework.vacuumManifold
                  framework.formationRegime →
              ¬framework.orderedPhaseExtendsAcrossEdgeAt
                  framework.domainFamily framework.stringLoop
                    framework.stringEdge framework.transition
                      framework.formationRegime ∧
                framework.normalPhaseTrappedAlongEdgeAt
                    framework.string framework.stringEdge
                      framework.transition framework.formationRegime ∧
                  framework.isCosmicStringAt
                    framework.string framework.vacuumManifold
                      framework.formationRegime)

def StringObstructionSetup
    (framework : CosmicDomainFramework T) : Prop :=
  framework.threeDomainsMeetAlongEdgeAt
      framework.domainFamily framework.stringEdge framework.transition
        framework.formationRegime ∧
    framework.loopInterpolatesAroundEdgeAt
        framework.stringLoop framework.domainFamily framework.stringEdge
          framework.vacuumManifold framework.formationRegime ∧
      framework.piOneNontrivialAt
          framework.vacuumManifold framework.formationRegime ∧
        ¬framework.loopNullHomotopicAt
          framework.stringLoop framework.vacuumManifold
            framework.formationRegime

def EstablishedStringFormation
    (framework : CosmicDomainFramework T) : Prop :=
  framework.EstablishedProtodomainFormation ∧
    framework.threeDomainsMeetAlongEdgeAt
        framework.domainFamily framework.stringEdge framework.transition
          framework.formationRegime ∧
      framework.loopInterpolatesAroundEdgeAt
          framework.stringLoop framework.domainFamily framework.stringEdge
            framework.vacuumManifold framework.formationRegime ∧
        framework.piOneNontrivialAt
            framework.vacuumManifold framework.formationRegime ∧
          ¬framework.loopNullHomotopicAt
              framework.stringLoop framework.vacuumManifold
                framework.formationRegime ∧
            ¬framework.orderedPhaseExtendsAcrossEdgeAt
                framework.domainFamily framework.stringLoop
                  framework.stringEdge framework.transition
                    framework.formationRegime ∧
              framework.normalPhaseTrappedAlongEdgeAt
                  framework.string framework.stringEdge
                    framework.transition framework.formationRegime ∧
                framework.isCosmicStringAt
                  framework.string framework.vacuumManifold
                    framework.formationRegime

theorem null_homotopic_loop_allows_three_domain_fusion
    (framework : CosmicDomainFramework T)
    (protodomains : framework.EstablishedProtodomainFormation)
    (meeting :
      framework.threeDomainsMeetAlongEdgeAt
        framework.domainFamily framework.stringEdge framework.transition
          framework.formationRegime)
    (loop :
      framework.loopInterpolatesAroundEdgeAt
        framework.stringLoop framework.domainFamily framework.stringEdge
          framework.vacuumManifold framework.formationRegime)
    (nullHomotopic :
      framework.loopNullHomotopicAt
        framework.stringLoop framework.vacuumManifold
          framework.formationRegime)
    (calculation : framework.StringTopologyCalculation) :
    framework.orderedPhaseExtendsAcrossEdgeAt
      framework.domainFamily framework.stringLoop framework.stringEdge
        framework.transition framework.formationRegime :=
  (calculation protodomains meeting loop).1 nullHomotopic

theorem noncontractible_loop_traps_cosmic_string
    (framework : CosmicDomainFramework T)
    (protodomains : framework.EstablishedProtodomainFormation)
    (meeting :
      framework.threeDomainsMeetAlongEdgeAt
        framework.domainFamily framework.stringEdge framework.transition
          framework.formationRegime)
    (loop :
      framework.loopInterpolatesAroundEdgeAt
        framework.stringLoop framework.domainFamily framework.stringEdge
          framework.vacuumManifold framework.formationRegime)
    (piOne :
      framework.piOneNontrivialAt
        framework.vacuumManifold framework.formationRegime)
    (noncontractible :
      ¬framework.loopNullHomotopicAt
        framework.stringLoop framework.vacuumManifold
          framework.formationRegime)
    (calculation : framework.StringTopologyCalculation) :
    framework.EstablishedStringFormation := by
  have trapped :=
    (calculation protodomains meeting loop).2 piOne noncontractible
  exact
    ⟨protodomains, meeting, loop, piOne, noncontractible,
      trapped.1, trapped.2.1, trapped.2.2⟩

def MonopoleTopologyCalculation
    (framework : CosmicDomainFramework T) : Prop :=
  framework.EstablishedProtodomainFormation →
    framework.fourDomainsMeetAtVertexAt
        framework.domainFamily framework.monopoleVertex
          framework.transition framework.formationRegime →
      framework.surfaceInterpolatesAroundVertexAt
          framework.monopoleSurface framework.domainFamily
            framework.monopoleVertex framework.vacuumManifold
              framework.formationRegime →
        (framework.surfaceContractibleAt
            framework.monopoleSurface framework.vacuumManifold
              framework.formationRegime →
          framework.orderedPhaseExtendsAroundVertexAt
            framework.domainFamily framework.monopoleSurface
              framework.monopoleVertex framework.transition
                framework.formationRegime) ∧
          (framework.piTwoNontrivialAt
              framework.vacuumManifold framework.formationRegime →
            ¬framework.surfaceContractibleAt
                framework.monopoleSurface framework.vacuumManifold
                  framework.formationRegime →
              ¬framework.orderedPhaseExtendsAroundVertexAt
                  framework.domainFamily framework.monopoleSurface
                    framework.monopoleVertex framework.transition
                      framework.formationRegime ∧
                framework.normalPhaseTrappedAtVertexAt
                    framework.monopole framework.monopoleVertex
                      framework.transition framework.formationRegime ∧
                  framework.isMonopoleAt
                    framework.monopole framework.vacuumManifold
                      framework.formationRegime)

def MonopoleObstructionSetup
    (framework : CosmicDomainFramework T) : Prop :=
  framework.fourDomainsMeetAtVertexAt
      framework.domainFamily framework.monopoleVertex
        framework.transition framework.formationRegime ∧
    framework.surfaceInterpolatesAroundVertexAt
        framework.monopoleSurface framework.domainFamily
          framework.monopoleVertex framework.vacuumManifold
            framework.formationRegime ∧
      framework.piTwoNontrivialAt
          framework.vacuumManifold framework.formationRegime ∧
        ¬framework.surfaceContractibleAt
          framework.monopoleSurface framework.vacuumManifold
            framework.formationRegime

def EstablishedMonopoleFormation
    (framework : CosmicDomainFramework T) : Prop :=
  framework.EstablishedProtodomainFormation ∧
    framework.fourDomainsMeetAtVertexAt
        framework.domainFamily framework.monopoleVertex
          framework.transition framework.formationRegime ∧
      framework.surfaceInterpolatesAroundVertexAt
          framework.monopoleSurface framework.domainFamily
            framework.monopoleVertex framework.vacuumManifold
              framework.formationRegime ∧
        framework.piTwoNontrivialAt
            framework.vacuumManifold framework.formationRegime ∧
          ¬framework.surfaceContractibleAt
              framework.monopoleSurface framework.vacuumManifold
                framework.formationRegime ∧
            ¬framework.orderedPhaseExtendsAroundVertexAt
                framework.domainFamily framework.monopoleSurface
                  framework.monopoleVertex framework.transition
                    framework.formationRegime ∧
              framework.normalPhaseTrappedAtVertexAt
                  framework.monopole framework.monopoleVertex
                    framework.transition framework.formationRegime ∧
                framework.isMonopoleAt
                  framework.monopole framework.vacuumManifold
                    framework.formationRegime

/--
The paper-local input boundary for grounding Kibble's selected monopole
model: a valid hot-big-bang description, the selected ordered transition,
and an inhabited independent family of protodomains with locally selected
vacua. Four-domain meeting, nonextendibility, topological obstruction,
trapping, and monopole identification are deliberately absent.
-/
def SelectedIndependentMonopoleFormationSetup
    (framework : CosmicDomainFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.formationRegime ∧
    framework.phaseTransitionAt
        framework.cosmos framework.transition framework.normalPhase
          framework.orderedPhase framework.criticalTemperature
            framework.formationRegime ∧
      framework.IndependentProtodomainFamily

theorem established_protodomain_formation_exposes_selected_independent_setup
    (framework : CosmicDomainFramework T)
    (protodomains : framework.EstablishedProtodomainFormation) :
    framework.SelectedIndependentMonopoleFormationSetup := by
  rcases protodomains with
    ⟨symmetryBreaking, _noPreferred, independent, _scale, _setsScale,
      _forms, _uniform, _nonequilibrium, _correlationFormula,
      _thermalFormula⟩
  rcases symmetryBreaking with
    ⟨valid, _hotBigBang, _cooling, _above, _below, _restored, _broken,
      _isotropy, _coset, _orderParameter, transition,
      _thermalSymmetryFormula⟩
  exact ⟨valid, transition, independent⟩

theorem established_monopole_formation_exposes_selected_independent_setup
    (framework : CosmicDomainFramework T)
    (monopoleFormation : framework.EstablishedMonopoleFormation) :
    framework.SelectedIndependentMonopoleFormationSetup :=
  framework.established_protodomain_formation_exposes_selected_independent_setup
    monopoleFormation.1

theorem contractible_surface_allows_four_domain_fusion
    (framework : CosmicDomainFramework T)
    (protodomains : framework.EstablishedProtodomainFormation)
    (meeting :
      framework.fourDomainsMeetAtVertexAt
        framework.domainFamily framework.monopoleVertex
          framework.transition framework.formationRegime)
    (surface :
      framework.surfaceInterpolatesAroundVertexAt
        framework.monopoleSurface framework.domainFamily
          framework.monopoleVertex framework.vacuumManifold
            framework.formationRegime)
    (contractible :
      framework.surfaceContractibleAt
        framework.monopoleSurface framework.vacuumManifold
          framework.formationRegime)
    (calculation : framework.MonopoleTopologyCalculation) :
    framework.orderedPhaseExtendsAroundVertexAt
      framework.domainFamily framework.monopoleSurface
        framework.monopoleVertex framework.transition
          framework.formationRegime :=
  (calculation protodomains meeting surface).1 contractible

theorem noncontractible_surface_traps_monopole
    (framework : CosmicDomainFramework T)
    (protodomains : framework.EstablishedProtodomainFormation)
    (meeting :
      framework.fourDomainsMeetAtVertexAt
        framework.domainFamily framework.monopoleVertex
          framework.transition framework.formationRegime)
    (surface :
      framework.surfaceInterpolatesAroundVertexAt
        framework.monopoleSurface framework.domainFamily
          framework.monopoleVertex framework.vacuumManifold
            framework.formationRegime)
    (piTwo :
      framework.piTwoNontrivialAt
        framework.vacuumManifold framework.formationRegime)
    (noncontractible :
      ¬framework.surfaceContractibleAt
        framework.monopoleSurface framework.vacuumManifold
          framework.formationRegime)
    (calculation : framework.MonopoleTopologyCalculation) :
    framework.EstablishedMonopoleFormation := by
  have trapped :=
    (calculation protodomains meeting surface).2 piTwo noncontractible
  exact
    ⟨protodomains, meeting, surface, piTwo, noncontractible,
      trapped.1, trapped.2.1, trapped.2.2⟩

/--
The circular-manifold reduction retains three independent unbiased domain
orientations and separately assumes the shortest-path obstruction criterion.
-/
def StringProductionChamberAssumptionsAt
    (framework : CosmicDomainFramework T) : Prop :=
  let ensemble :=
    framework.initialStringVacuumChambersAt
      framework.stringEstimateDomainFamily framework.circleVacuumManifold
        framework.string framework.stringEdge
  ensemble.IndependentVacuumChoicesAt /\
    ensemble.UnbiasedVacuumChoicesAt /\
      ensemble.ShortestPathOrientationObstructionAt

/--
The two-sphere reduction retains four independent unbiased domain orientations
and its own, separately assumed shortest-path obstruction criterion.
-/
def MonopoleProductionChamberAssumptionsAt
    (framework : CosmicDomainFramework T) : Prop :=
  let ensemble :=
    framework.initialMonopoleVacuumChambersAt
      framework.monopoleEstimateDomainFamily framework.twoSphereVacuumManifold
        framework.monopole framework.monopoleVertex
  ensemble.IndependentVacuumChoicesAt /\
    ensemble.UnbiasedVacuumChoicesAt /\
      ensemble.ShortestPathOrientationObstructionAt

def ProductionEstimateAssumptions
    (framework : CosmicDomainFramework T) : Prop :=
  framework.vacuumManifoldIsCircleAt
      framework.circleVacuumManifold framework.formationRegime ∧
    framework.vacuumManifoldIsTwoSphereAt
        framework.twoSphereVacuumManifold framework.formationRegime ∧
      framework.IndependentProtodomainFamilyAt
          framework.stringEstimateDomainFamily
            framework.circleVacuumManifold ∧
        framework.IndependentProtodomainFamilyAt
            framework.monopoleEstimateDomainFamily
              framework.twoSphereVacuumManifold ∧
          framework.shortestPathInterpolationBetweenNeighboringDomainsAt
              framework.stringEstimateDomainFamily
                framework.circleVacuumManifold
                  framework.formationRegime ∧
            framework.shortestPathInterpolationBetweenNeighboringDomainsAt
              framework.monopoleEstimateDomainFamily
                framework.twoSphereVacuumManifold
                  framework.formationRegime /\
              framework.StringProductionChamberAssumptionsAt /\
                framework.MonopoleProductionChamberAssumptionsAt

/--
Journal pp. 1392-1393: under uncorrelated choices and shortest-path
interpolation, one quarter of initial circle-manifold edges form strings and
one eighth of initial two-sphere-manifold vertices form monopoles.
-/
def OriginalInitialProductionFractionFormulaAt
    (framework : CosmicDomainFramework T) : Prop :=
  framework.initialStringEdgeFractionValueAt
      framework.stringEstimateDomainFamily framework.circleVacuumManifold
        framework.string framework.stringEdge =
    (1 : Real) / 4 ∧
    framework.initialMonopoleVertexFractionValueAt
        framework.monopoleEstimateDomainFamily framework.twoSphereVacuumManifold
          framework.monopole framework.monopoleVertex =
      (1 : Real) / 8

/--
The source fractions follow from actual event sums once the independent
geometric chamber-reduction assumptions have been explicitly supplied.
-/
theorem independent_shortest_path_chambers_compute_original_defect_fractions
    (framework : CosmicDomainFramework T)
    (assumptions : framework.ProductionEstimateAssumptions) :
    framework.OriginalInitialProductionFractionFormulaAt := by
  rcases assumptions with
    ⟨_, _, _, _, _, _, stringAssumptions, monopoleAssumptions⟩
  rcases stringAssumptions with
    ⟨stringIndependent, stringUnbiased, stringShortestPath⟩
  rcases monopoleAssumptions with
    ⟨monopoleIndependent, monopoleUnbiased, monopoleShortestPath⟩
  have stringEnsemble :=
    VacuumOrientationChamberEnsemble.independent_unbiased_shortest_path_ensemble_is_canonical
        (framework.initialStringVacuumChambersAt
          framework.stringEstimateDomainFamily framework.circleVacuumManifold
            framework.string framework.stringEdge)
          stringIndependent stringUnbiased stringShortestPath
  have monopoleEnsemble :=
    VacuumOrientationChamberEnsemble.independent_unbiased_shortest_path_ensemble_is_canonical
        (framework.initialMonopoleVacuumChambersAt
          framework.monopoleEstimateDomainFamily
            framework.twoSphereVacuumManifold
              framework.monopole framework.monopoleVertex)
          monopoleIndependent monopoleUnbiased monopoleShortestPath
  constructor
  · unfold initialStringEdgeFractionValueAt
    rw [stringEnsemble,
      VacuumOrientationChamberEnsemble.unbiased_three_domain_chambers_compute_one_quarter.2.2]
    norm_num
  · unfold initialMonopoleVertexFractionValueAt
    rw [monopoleEnsemble,
      VacuumOrientationChamberEnsemble.unbiased_four_domain_chambers_compute_one_eighth.2.2]
    norm_num

/-- Both named production claims are now consequences of evaluated events. -/
theorem source_chamber_assumptions_establish_actual_defect_production_claims
    (framework : CosmicDomainFramework T)
    (assumptions : framework.ProductionEstimateAssumptions) :
    framework.oneInFourInitialEdgesFormStringsAt
        framework.stringEstimateDomainFamily framework.circleVacuumManifold
          framework.string framework.stringEdge framework.formationRegime /\
      framework.oneInEightInitialVerticesFormMonopolesAt
        framework.monopoleEstimateDomainFamily framework.twoSphereVacuumManifold
          framework.monopole framework.monopoleVertex framework.formationRegime := by
  have fractions :=
    framework.independent_shortest_path_chambers_compute_original_defect_fractions
      assumptions
  exact ⟨⟨assumptions.1, fractions.1⟩,
    ⟨assumptions.2.1, fractions.2⟩⟩

/--
The shared technical framework's physical Kibble readouts now agree with the
independently evaluated three-domain and four-domain source ensembles.
-/
theorem actual_vacuum_chamber_sums_realize_shared_physical_defect_fractions :
    ((VacuumOrientationChamberEnsemble.initialDefectProbability
          (VacuumOrientationChamberEnsemble.unbiasedShortestPathEnsemble 3) :
        Rat) : Real) =
        (CausalDomainDefectFormationContext.Countermodels.physicalKibbleStringReadout).initialDefectFractionValue /\
      ((VacuumOrientationChamberEnsemble.initialDefectProbability
            (VacuumOrientationChamberEnsemble.unbiasedShortestPathEnsemble 4) :
          Rat) : Real) =
          (CausalDomainDefectFormationContext.Countermodels.physicalKibbleMonopoleReadout).initialDefectFractionValue := by
  constructor
  · rw [VacuumOrientationChamberEnsemble.unbiased_three_domain_chambers_compute_one_quarter.2.2]
    norm_num [CausalDomainDefectFormationContext.Countermodels.physicalKibbleStringReadout]
  · rw [VacuumOrientationChamberEnsemble.unbiased_four_domain_chambers_compute_one_eighth.2.2]
    norm_num [CausalDomainDefectFormationContext.Countermodels.physicalKibbleMonopoleReadout]

def ProductionEstimateCalculation
    (framework : CosmicDomainFramework T) : Prop :=
  framework.EstablishedStringFormation →
    framework.EstablishedMonopoleFormation →
      framework.ProductionEstimateAssumptions →
        framework.oneInFourInitialEdgesFormStringsAt
            framework.stringEstimateDomainFamily
              framework.circleVacuumManifold
                framework.string framework.stringEdge
              framework.formationRegime ∧
          framework.oneInEightInitialVerticesFormMonopolesAt
              framework.monopoleEstimateDomainFamily
                framework.twoSphereVacuumManifold
                  framework.monopole framework.monopoleVertex
                framework.formationRegime ∧
            framework.annihilationMechanismsDeterminePresentMonopoleDensityAt
                framework.monopole framework.evolutionRegime ∧
              ¬framework.presentMonopoleDensityCalculatedAt
                framework.monopole framework.evolutionRegime ∧
                framework.OriginalInitialProductionFractionFormulaAt

def EstablishedProductionEstimates
    (framework : CosmicDomainFramework T) : Prop :=
  framework.EstablishedStringFormation ∧
    framework.EstablishedMonopoleFormation ∧
      framework.ProductionEstimateAssumptions ∧
        framework.oneInFourInitialEdgesFormStringsAt
            framework.stringEstimateDomainFamily
              framework.circleVacuumManifold
                framework.string framework.stringEdge
              framework.formationRegime ∧
          framework.oneInEightInitialVerticesFormMonopolesAt
              framework.monopoleEstimateDomainFamily
                framework.twoSphereVacuumManifold
                  framework.monopole framework.monopoleVertex
                framework.formationRegime ∧
            framework.annihilationMechanismsDeterminePresentMonopoleDensityAt
                framework.monopole framework.evolutionRegime ∧
              ¬framework.presentMonopoleDensityCalculatedAt
                framework.monopole framework.evolutionRegime ∧
                framework.OriginalInitialProductionFractionFormulaAt

theorem shortest_path_rule_yields_qualified_initial_defect_estimates
    (framework : CosmicDomainFramework T)
    (stringFormation : framework.EstablishedStringFormation)
    (monopoleFormation : framework.EstablishedMonopoleFormation)
    (assumptions : framework.ProductionEstimateAssumptions)
    (calculation : framework.ProductionEstimateCalculation) :
    framework.EstablishedProductionEstimates :=
  ⟨stringFormation, monopoleFormation, assumptions,
    calculation stringFormation monopoleFormation assumptions⟩

theorem production_estimate_calculation_retains_original_fraction_formulas
    (framework : CosmicDomainFramework T)
    (stringFormation : framework.EstablishedStringFormation)
    (monopoleFormation : framework.EstablishedMonopoleFormation)
    (assumptions : framework.ProductionEstimateAssumptions)
    (calculation : framework.ProductionEstimateCalculation) :
    framework.OriginalInitialProductionFractionFormulaAt := by
  rcases calculation stringFormation monopoleFormation assumptions with
    ⟨_, _, _, _, formulas⟩
  exact formulas

theorem established_production_estimates_retain_original_fraction_formulas
    (framework : CosmicDomainFramework T)
    (estimates : framework.EstablishedProductionEstimates) :
    framework.OriginalInitialProductionFractionFormulaAt := by
  rcases estimates with
    ⟨_, _, _, _, _, _, _, formulas⟩
  exact formulas

def EvolutionAssessmentCalculation
    (framework : CosmicDomainFramework T) : Prop :=
  framework.EstablishedWallFormation →
    framework.EstablishedStringFormation →
      framework.wallSurfaceTensionControlsMotionAt
          framework.wall framework.evolutionRegime ∧
        framework.wallMatterInteractionControlsDampingAt
            framework.wall framework.evolutionRegime ∧
          framework.wallStructureScaleGrowsAt
              framework.wall framework.formationTime framework.laterTime
                framework.evolutionRegime ∧
            framework.wallGravityProducesBackgroundAnisotropyAt
                framework.wall framework.evolutionRegime ∧
              framework.largeScaleDomainWallsObservationallyExcludedAt
                  framework.wall framework.evolutionRegime ∧
                framework.smallInitialBiasCanSelectOnePhaseAt
                    framework.cosmos framework.orderedPhase
                      framework.evolutionRegime ∧
                  framework.unbiasedDiscreteSymmetryModelsDisfavoredAt
                      framework.vacuumManifold framework.evolutionRegime ∧
                    framework.stringTensionAndMatterControlEvolutionAt
                        framework.string framework.evolutionRegime ∧
                      framework.stringStructureScaleGrowsAt
                          framework.string framework.formationTime
                            framework.laterTime
                              framework.evolutionRegime ∧
                        ¬framework.significantPresentStringNumberExpectedAt
                            framework.string framework.evolutionRegime ∧
                          framework.earlyStringNetworkMayAffectCosmologyAt
                              framework.string framework.evolutionRegime ∧
                            ¬framework.detailedStringMechanismEstablishedAt
                              framework.string framework.evolutionRegime

def EstablishedEvolutionAssessment
    (framework : CosmicDomainFramework T) : Prop :=
  framework.EstablishedWallFormation ∧
    framework.EstablishedStringFormation ∧
      framework.wallSurfaceTensionControlsMotionAt
          framework.wall framework.evolutionRegime ∧
        framework.wallMatterInteractionControlsDampingAt
            framework.wall framework.evolutionRegime ∧
          framework.wallStructureScaleGrowsAt
              framework.wall framework.formationTime framework.laterTime
                framework.evolutionRegime ∧
            framework.wallGravityProducesBackgroundAnisotropyAt
                framework.wall framework.evolutionRegime ∧
              framework.largeScaleDomainWallsObservationallyExcludedAt
                  framework.wall framework.evolutionRegime ∧
                framework.smallInitialBiasCanSelectOnePhaseAt
                    framework.cosmos framework.orderedPhase
                      framework.evolutionRegime ∧
                  framework.unbiasedDiscreteSymmetryModelsDisfavoredAt
                      framework.vacuumManifold framework.evolutionRegime ∧
                    framework.stringTensionAndMatterControlEvolutionAt
                        framework.string framework.evolutionRegime ∧
                      framework.stringStructureScaleGrowsAt
                          framework.string framework.formationTime
                            framework.laterTime
                              framework.evolutionRegime ∧
                        ¬framework.significantPresentStringNumberExpectedAt
                            framework.string framework.evolutionRegime ∧
                          framework.earlyStringNetworkMayAffectCosmologyAt
                              framework.string framework.evolutionRegime ∧
                            ¬framework.detailedStringMechanismEstablishedAt
                              framework.string framework.evolutionRegime

theorem tension_matter_and_gravity_yield_qualified_wall_string_assessment
    (framework : CosmicDomainFramework T)
    (walls : framework.EstablishedWallFormation)
    (strings : framework.EstablishedStringFormation)
    (calculation : framework.EvolutionAssessmentCalculation) :
    framework.EstablishedEvolutionAssessment :=
  ⟨walls, strings, calculation walls strings⟩

def ScopeAssessmentCalculation
    (framework : CosmicDomainFramework T) : Prop :=
  framework.EstablishedProductionEstimates →
    framework.EstablishedEvolutionAssessment →
      (framework.lowerHomotopyGroupsTrivialAt
          framework.vacuumManifold framework.formationRegime →
        framework.finiteUniverseHomeomorphicToThreeSphereAt
            framework.cosmos framework.formationRegime →
          framework.piThreeInvariantMayCharacterizeUniverseAt
            framework.cosmos framework.vacuumManifold
              framework.formationRegime) ∧
        ¬framework.piThreePhysicalRelevanceEstablishedAt
            framework.cosmos framework.vacuumManifold
              framework.formationRegime ∧
          ¬framework.presentMonopoleDensityCalculatedAt
              framework.monopole framework.evolutionRegime ∧
            ¬framework.detailedStringMechanismEstablishedAt
              framework.string framework.evolutionRegime

def EstablishedScopeAssessment
    (framework : CosmicDomainFramework T) : Prop :=
  framework.EstablishedProductionEstimates ∧
    framework.EstablishedEvolutionAssessment ∧
      (framework.lowerHomotopyGroupsTrivialAt
          framework.vacuumManifold framework.formationRegime →
        framework.finiteUniverseHomeomorphicToThreeSphereAt
            framework.cosmos framework.formationRegime →
          framework.piThreeInvariantMayCharacterizeUniverseAt
            framework.cosmos framework.vacuumManifold
              framework.formationRegime) ∧
        ¬framework.piThreePhysicalRelevanceEstablishedAt
            framework.cosmos framework.vacuumManifold
              framework.formationRegime ∧
          ¬framework.presentMonopoleDensityCalculatedAt
              framework.monopole framework.evolutionRegime ∧
            ¬framework.detailedStringMechanismEstablishedAt
              framework.string framework.evolutionRegime

theorem final_scope_retains_annihilation_string_and_pi_three_obligations
    (framework : CosmicDomainFramework T)
    (production : framework.EstablishedProductionEstimates)
    (evolution : framework.EstablishedEvolutionAssessment)
    (calculation : framework.ScopeAssessmentCalculation) :
    framework.EstablishedScopeAssessment :=
  ⟨production, evolution, calculation production evolution⟩

def CompleteScopedResult
    (framework : CosmicDomainFramework T) : Prop :=
  framework.SymmetryBreakingSetup ∧
    framework.EstablishedProtodomainFormation ∧
      framework.EstablishedWallFormation ∧
        framework.EstablishedStringFormation ∧
          framework.EstablishedMonopoleFormation ∧
            framework.EstablishedProductionEstimates ∧
              framework.EstablishedEvolutionAssessment ∧
                framework.EstablishedScopeAssessment

theorem independent_routes_establish_complete_kibble_1976_result
    (framework : CosmicDomainFramework T)
    (setup : framework.SymmetryBreakingSetup)
    (protodomains : framework.EstablishedProtodomainFormation)
    (walls : framework.EstablishedWallFormation)
    (strings : framework.EstablishedStringFormation)
    (monopoles : framework.EstablishedMonopoleFormation)
    (production : framework.EstablishedProductionEstimates)
    (evolution : framework.EstablishedEvolutionAssessment)
    (scope : framework.EstablishedScopeAssessment) :
    framework.CompleteScopedResult :=
  ⟨setup, protodomains, walls, strings, monopoles, production, evolution,
    scope⟩

/--
Raw source premises interpreting Kibble's monopole-formation token. The
independent protodomain result, four-domain geometry, noncontractible surface,
and topology calculation remain separate contracts; no terminal shared
formation result or explanation is stored.
-/
def KibbleDefectFormationDerivationObtains
    (framework : CosmicDomainFramework T) :
    KibbleDefectFormationDerivation -> Prop
  | .protodomainsAndNoncontractibleFourDomainSurface =>
      framework.EstablishedProtodomainFormation ∧
        framework.fourDomainsMeetAtVertexAt
            framework.domainFamily framework.monopoleVertex
              framework.transition framework.formationRegime ∧
          framework.surfaceInterpolatesAroundVertexAt
              framework.monopoleSurface framework.domainFamily
                framework.monopoleVertex framework.vacuumManifold
                  framework.formationRegime ∧
            framework.piTwoNontrivialAt
                framework.vacuumManifold framework.formationRegime ∧
              ¬framework.surfaceContractibleAt
                  framework.monopoleSurface framework.vacuumManifold
                    framework.formationRegime ∧
                framework.MonopoleTopologyCalculation

def toCausalDomainDefectFormationContext
    (framework : CosmicDomainFramework T) :
    CausalDomainDefectFormationContext
      T.Description T.Transition T.Domain T.OrderParameter T.Vertex
        T.Surface T.Defect T.Regime where
  selectedDescription := framework.description
  selectedTransition := framework.transition
  selectedDomainFamily := framework.domainFamily
  selectedLocalOrderParameter := framework.orderParameterIn
  selectedAssembly := framework.monopoleVertex
  selectedObstruction := framework.monopoleSurface
  selectedDefect := framework.monopole
  selectedRegime := framework.formationRegime
  descriptionValidAt := framework.descriptionValidAt
  orderedTransitionSelectedAt := fun transition regime =>
    framework.phaseTransitionAt
      framework.cosmos transition framework.normalPhase
        framework.orderedPhase framework.criticalTemperature regime
  domainBelongsToTransitionAt := framework.domainBelongsToTransitionAt
  domainsSufficientlySeparatedAt :=
    framework.domainsSufficientlySeparatedAt
  localOrderParameterAssignmentSelectedAt :=
    fun assignment family transition regime =>
      assignment = framework.orderParameterIn ∧
        ∀ domain,
          family domain →
            framework.randomFluctuationsSelectLocalVacuumAt
              domain (assignment domain) framework.vacuumManifold
                transition regime
  orderParameterChoicesUncorrelatedAt :=
    framework.orderParameterChoicesUncorrelatedAt
  domainsCollectivelyAssembleAt :=
    fun family assignment vertex transition regime =>
      assignment = framework.orderParameterIn ∧
        framework.fourDomainsMeetAtVertexAt
          family vertex transition regime
  globalOrderParameterExtensionExistsAt :=
    fun family assignment vertex transition regime =>
      assignment = framework.orderParameterIn ∧
        framework.orderedPhaseExtendsAroundVertexAt
          family framework.monopoleSurface vertex transition regime
  topologicalObstructionAt :=
    fun surface family assignment vertex _transition regime =>
      assignment = framework.orderParameterIn ∧
        framework.surfaceInterpolatesAroundVertexAt
            surface family vertex framework.vacuumManifold regime ∧
          ¬framework.surfaceContractibleAt
            surface framework.vacuumManifold regime
  assemblyProducesDefectAt :=
    fun _family assignment vertex _surface defect transition regime =>
      assignment = framework.orderParameterIn ∧
        framework.normalPhaseTrappedAtVertexAt
            defect vertex transition regime ∧
          framework.isMonopoleAt
            defect framework.vacuumManifold regime

def sharedDefectFormationModel
    (framework : CosmicDomainFramework T) :
    CausalDomainDefectFormationModel
      T.Description T.Transition T.Domain T.OrderParameter T.Vertex
        T.Surface T.Defect T.Regime :=
  framework.toCausalDomainDefectFormationContext.selectedModel

theorem defect_formation_model_retains_paper_semantics
    (framework : CosmicDomainFramework T) :
    framework.toCausalDomainDefectFormationContext
      |>.SelectedDefectFormationSemanticsAt
        framework.sharedDefectFormationModel :=
  rfl

theorem paper_inputs_make_shared_selected_defect_formation_setup
    (framework : CosmicDomainFramework T)
    (setup : framework.SelectedIndependentMonopoleFormationSetup) :
    framework.toCausalDomainDefectFormationContext
      |>.SelectedDefectFormationSetupAt
        framework.sharedDefectFormationModel := by
  rcases setup with ⟨valid, transition, independent⟩
  rcases independent with ⟨nontrivial, domains, choices⟩
  exact
      ⟨framework.defect_formation_model_retains_paper_semantics,
      ⟨valid, transition, nontrivial,
        (fun domain inFamily => (domains domain inFamily).1),
        ⟨rfl, fun domain inFamily => (domains domain inFamily).2⟩,
        choices⟩⟩

/--
The original pp. 1391-1393 source inputs execute the shared route directly.
No paper-level or shared terminal formation result is consumed.
-/
theorem monopole_source_inputs_make_shared_defect_formation_applicable
    (framework : CosmicDomainFramework T)
    (protodomains : framework.EstablishedProtodomainFormation)
    (meeting :
      framework.fourDomainsMeetAtVertexAt
        framework.domainFamily framework.monopoleVertex
          framework.transition framework.formationRegime)
    (surface :
      framework.surfaceInterpolatesAroundVertexAt
        framework.monopoleSurface framework.domainFamily
          framework.monopoleVertex framework.vacuumManifold
            framework.formationRegime)
    (piTwo :
      framework.piTwoNontrivialAt
        framework.vacuumManifold framework.formationRegime)
    (noncontractible :
      ¬framework.surfaceContractibleAt
        framework.monopoleSurface framework.vacuumManifold
          framework.formationRegime)
    (calculation : framework.MonopoleTopologyCalculation) :
    framework.toCausalDomainDefectFormationContext
      |>.DefectFormationRouteApplicableAt
        framework.sharedDefectFormationModel := by
  let shared := framework.toCausalDomainDefectFormationContext
  have selectedSetup :
      shared.SelectedDefectFormationSetupAt
        framework.sharedDefectFormationModel :=
    framework.paper_inputs_make_shared_selected_defect_formation_setup
      (framework
        |>.established_protodomain_formation_exposes_selected_independent_setup
          protodomains)
  have outputs :=
    (calculation protodomains meeting surface).2 piTwo noncontractible
  have sharedAssembly :
      shared.CollectiveAssemblyAt framework.sharedDefectFormationModel :=
    ⟨rfl, meeting⟩
  have sharedCalculation :
      shared.TopologicalObstructionCalculationAt
        framework.sharedDefectFormationModel := by
    intro _setup _assembly
    exact
      ⟨(fun extension => outputs.1 extension.2),
        ⟨rfl, surface, noncontractible⟩⟩
  have sharedInterpretation :
      shared.DefectInterpretationAt framework.sharedDefectFormationModel := by
    intro _setup _assembly _obstruction
    exact ⟨rfl, outputs.2.1, outputs.2.2⟩
  exact
    shared.setup_assembly_calculation_and_interpretation_make_route_applicable
      selectedSetup.1 selectedSetup.2 sharedAssembly sharedCalculation
        sharedInterpretation

/--
Interpret Kibble's exact selected protodomain model only after the independent
local-vacuum setup is available. Collective meeting, obstruction, trapping,
and monopole formation remain in the separate technical route.
-/
def toCausalDomainDefectFormationInterpretation
    (framework : CosmicDomainFramework T) :
    CausalDomainDefectFormationInterpretation
      Kibble1976Theory Kibble1976World
        T.Description T.Transition T.Domain T.OrderParameter T.Vertex
          T.Surface T.Defect T.Regime where
  theoryUsesDefectFormationModel :=
    framework.theoryUsesSelectedDefectFormationModelAt
  defectFormationModelRepresentsWorld :=
    framework.selectedDefectFormationModelRepresentsWorldAt
  theoryClaim := framework.theoryAcceptsSharedClaimAt
  physicalClaim := framework.worldRealizesSharedClaimAt

theorem monopole_route_makes_shared_defect_formation_applicable
    (framework : CosmicDomainFramework T)
    (monopoleFormation : framework.EstablishedMonopoleFormation) :
    framework.toCausalDomainDefectFormationContext
      |>.DefectFormationRouteApplicableAt
        framework.sharedDefectFormationModel := by
  have localSetup :=
    framework
      |>.established_monopole_formation_exposes_selected_independent_setup
        monopoleFormation
  have selectedSetup :=
    framework.paper_inputs_make_shared_selected_defect_formation_setup
      localSetup
  rcases monopoleFormation with
    ⟨protodomains, meeting, surface, _piTwo, noncontractible,
      noExtension, trapped, monopole⟩
  let shared := framework.toCausalDomainDefectFormationContext
  have sharedAssembly :
      shared.CollectiveAssemblyAt
        framework.sharedDefectFormationModel :=
    ⟨rfl, meeting⟩
  have sharedCalculation :
      shared.TopologicalObstructionCalculationAt
        framework.sharedDefectFormationModel := by
    intro _ _
    exact
      ⟨(fun extension => noExtension extension.2),
        ⟨rfl, surface, noncontractible⟩⟩
  have sharedInterpretation :
      shared.DefectInterpretationAt
        framework.sharedDefectFormationModel := by
    intro _ _ _
    exact ⟨rfl, trapped, monopole⟩
  exact
    shared.setup_assembly_calculation_and_interpretation_make_route_applicable
      selectedSetup.1 selectedSetup.2 sharedAssembly sharedCalculation
        sharedInterpretation

theorem monopole_route_realizes_shared_causal_domain_defect_formation
    (framework : CosmicDomainFramework T)
    (monopoleFormation : framework.EstablishedMonopoleFormation) :
    framework.toCausalDomainDefectFormationContext
      |>.EstablishedCausalDomainDefectFormationAt
        framework.sharedDefectFormationModel :=
  framework.toCausalDomainDefectFormationContext
    |>.applicable_route_establishes_causal_domain_defect_formation
      (framework
        |>.monopole_route_makes_shared_defect_formation_applicable
          monopoleFormation)

theorem
    monopole_route_exhibits_nonvacuous_shared_causal_domain_defect_formation
    (framework : CosmicDomainFramework T)
    (monopoleFormation : framework.EstablishedMonopoleFormation) :
    framework.toCausalDomainDefectFormationContext
      |>.NonvacuousCausalDomainDefectFormationAt
        framework.sharedDefectFormationModel :=
  framework.toCausalDomainDefectFormationContext
    |>.established_formation_exhibits_nonvacuous_causal_domain_defect_formation
      (framework
        |>.monopole_route_realizes_shared_causal_domain_defect_formation
          monopoleFormation)

/--
Kibble's complete protodomain, vertex, noncontractible-surface, and monopole
interpretation route realizes the shared structural explanation. The
topological obstruction alone is not used as a physical-defect conclusion.
-/
theorem monopole_route_realizes_structural_defect_formation_explanation
    (framework : CosmicDomainFramework T)
    (monopoleFormation : framework.EstablishedMonopoleFormation) :
    framework.toCausalDomainDefectFormationContext
      |>.DirectStructuralDefectFormationExplanationAt
        framework.sharedDefectFormationModel :=
  framework.toCausalDomainDefectFormationContext
    |>.applicable_route_realizes_structural_defect_formation_explanation
      (framework
        |>.monopole_route_makes_shared_defect_formation_applicable
          monopoleFormation)

/-
Source: original Journal of Physics A pp. 1391-1393. Random protodomain
values around a four-cell vertex define a surface in the vacuum manifold; a
noncontractible surface prevents extension through the vertex and traps the
normal phase interpreted as a monopole.
-/
theorem
    kibble_source_inputs_realize_source_structural_defect_formation_explanation
    (framework : CosmicDomainFramework T)
    (protodomains : framework.EstablishedProtodomainFormation)
    (meeting :
      framework.fourDomainsMeetAtVertexAt
        framework.domainFamily framework.monopoleVertex
          framework.transition framework.formationRegime)
    (surface :
      framework.surfaceInterpolatesAroundVertexAt
        framework.monopoleSurface framework.domainFamily
          framework.monopoleVertex framework.vacuumManifold
            framework.formationRegime)
    (piTwo :
      framework.piTwoNontrivialAt
        framework.vacuumManifold framework.formationRegime)
    (noncontractible :
      ¬framework.surfaceContractibleAt
        framework.monopoleSurface framework.vacuumManifold
          framework.formationRegime)
    (calculation : framework.MonopoleTopologyCalculation) :
    framework.toCausalDomainDefectFormationContext
      |>.SourceStructuralCausalDomainDefectFormationExplanationAt
        framework.sharedDefectFormationModel
          .protodomainsAndNoncontractibleFourDomainSurface
            framework.KibbleDefectFormationDerivationObtains := by
  have applicable :=
    framework.monopole_source_inputs_make_shared_defect_formation_applicable
      protodomains meeting surface piTwo noncontractible calculation
  exact
    framework.toCausalDomainDefectFormationContext
      |>.source_derivation_and_applicable_route_realize_source_structural_defect_formation_explanation
        .protodomainsAndNoncontractibleFourDomainSurface
        framework.KibbleDefectFormationDerivationObtains
        ⟨protodomains, meeting, surface, piTwo, noncontractible,
          calculation⟩
        applicable

theorem established_kibble_defect_formation_realizes_every_shared_claim
    (framework : CosmicDomainFramework T)
    (established :
      framework.toCausalDomainDefectFormationContext
        |>.EstablishedCausalDomainDefectFormationAt
          framework.sharedDefectFormationModel) :
    ∀ claim,
      framework.toCausalDomainDefectFormationContext
        |>.SharedClaimHoldsAt
          framework.sharedDefectFormationModel claim :=
  framework.toCausalDomainDefectFormationContext
    |>.established_formation_realizes_every_shared_claim
      framework.sharedDefectFormationModel established

/--
Ground Kibble's selected domain model from exact retained semantics,
independent domains, and explicit paper-local theory/world bridges. No
collective vertex, topological calculation, or monopole conclusion is used.
-/
theorem kibble_defect_model_inputs_establish_grounding
    (framework : CosmicDomainFramework T)
    (setup : framework.SelectedIndependentMonopoleFormationSetup)
    (theoryUse :
      framework.theoryUsesSelectedDefectFormationModelAt
        .cosmicDomainTopology framework.sharedDefectFormationModel)
    (worldRepresentation :
      framework.selectedDefectFormationModelRepresentsWorldAt
        framework.sharedDefectFormationModel
          .selectedHotBigBangUniverse)
    (theoryTransfer :
      ∀ claim,
        (framework.toCausalDomainDefectFormationContext
          |>.SharedClaimHoldsAt
            framework.sharedDefectFormationModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .cosmicDomainTopology framework.sharedDefectFormationModel
              claim)
    (worldTransfer :
      ∀ claim,
        (framework.toCausalDomainDefectFormationContext
          |>.SharedClaimHoldsAt
            framework.sharedDefectFormationModel claim) →
          framework.worldRealizesSharedClaimAt
            .selectedHotBigBangUniverse
              framework.sharedDefectFormationModel claim) :
    framework.toCausalDomainDefectFormationContext
      |>.TheoryModelGroundingAt
        framework.toCausalDomainDefectFormationInterpretation
          .cosmicDomainTopology .selectedHotBigBangUniverse
            framework.sharedDefectFormationModel := by
  apply
    framework.toCausalDomainDefectFormationContext
      |>.theory_model_inputs_establish_grounding
        framework.toCausalDomainDefectFormationInterpretation
          .cosmicDomainTopology .selectedHotBigBangUniverse
            framework.sharedDefectFormationModel
  · exact framework.defect_formation_model_retains_paper_semantics
  · exact
      framework.paper_inputs_make_shared_selected_defect_formation_setup
        setup
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem monopole_route_establishes_grounded_shared_defect_formation
    (framework : CosmicDomainFramework T)
    (monopoleFormation : framework.EstablishedMonopoleFormation)
    (theoryUse :
      framework.theoryUsesSelectedDefectFormationModelAt
        .cosmicDomainTopology framework.sharedDefectFormationModel)
    (worldRepresentation :
      framework.selectedDefectFormationModelRepresentsWorldAt
        framework.sharedDefectFormationModel
          .selectedHotBigBangUniverse)
    (theoryTransfer :
      ∀ claim,
        (framework.toCausalDomainDefectFormationContext
          |>.SharedClaimHoldsAt
            framework.sharedDefectFormationModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .cosmicDomainTopology framework.sharedDefectFormationModel
              claim)
    (worldTransfer :
      ∀ claim,
        (framework.toCausalDomainDefectFormationContext
          |>.SharedClaimHoldsAt
            framework.sharedDefectFormationModel claim) →
          framework.worldRealizesSharedClaimAt
            .selectedHotBigBangUniverse
              framework.sharedDefectFormationModel claim) :
    framework.toCausalDomainDefectFormationContext
      |>.TheoryModelGroundedCausalDomainDefectFormationAt
        framework.toCausalDomainDefectFormationInterpretation
          .cosmicDomainTopology .selectedHotBigBangUniverse
            framework.sharedDefectFormationModel := by
  have established :=
    framework
      |>.monopole_route_realizes_shared_causal_domain_defect_formation
        monopoleFormation
  exact
    framework.toCausalDomainDefectFormationContext
      |>.established_formation_and_grounding_establish_grounded_result
        framework.toCausalDomainDefectFormationInterpretation
          established
            (framework
              |>.kibble_defect_model_inputs_establish_grounding
                (framework
                  |>.established_monopole_formation_exposes_selected_independent_setup
                    monopoleFormation)
                  theoryUse worldRepresentation
                  theoryTransfer worldTransfer)

theorem grounded_kibble_defect_formation_transfers_every_shared_claim
    (framework : CosmicDomainFramework T)
    (grounded :
      framework.toCausalDomainDefectFormationContext
        |>.TheoryModelGroundedCausalDomainDefectFormationAt
          framework.toCausalDomainDefectFormationInterpretation
            .cosmicDomainTopology .selectedHotBigBangUniverse
              framework.sharedDefectFormationModel) :
    ∀ claim,
      (framework.toCausalDomainDefectFormationContext
        |>.toTheoryModelContext
          framework.toCausalDomainDefectFormationInterpretation
        |>.theoryEntails
          (CausalDomainDefectFormationContext.defectFormationTheoryAt
            Kibble1976Theory.cosmicDomainTopology
              framework.sharedDefectFormationModel)
          claim ()) ∧
        (framework.toCausalDomainDefectFormationContext
          |>.toTheoryModelContext
            framework.toCausalDomainDefectFormationInterpretation
          |>.trueIn
            (CausalDomainDefectFormationContext.defectFormationWorldAt
              Kibble1976World.selectedHotBigBangUniverse
                framework.sharedDefectFormationModel)
            claim ()) :=
  framework.toCausalDomainDefectFormationContext
    |>.grounded_formation_transfers_every_claim_to_theory_and_world
      grounded

namespace Countermodels

structure ReducedDomainFormationReadout where
  degenerateVacuumCount : Nat
  orderParameterMagnitudeUnits : Nat
  correlationLengthUnits : Nat
  independentlyOrientedDomainCount : Nat

def ReducedDomainFormationReadout.HasBrokenSymmetry
    (readout : ReducedDomainFormationReadout) : Prop :=
  1 < readout.degenerateVacuumCount ∧
    0 < readout.orderParameterMagnitudeUnits

def ReducedDomainFormationReadout.FormsProtodomains
    (readout : ReducedDomainFormationReadout) : Prop :=
  readout.HasBrokenSymmetry ∧
    0 < readout.correlationLengthUnits ∧
      2 ≤ readout.independentlyOrientedDomainCount

def uniformlySelectedVacuum : ReducedDomainFormationReadout where
  degenerateVacuumCount := 2
  orderParameterMagnitudeUnits := 1
  correlationLengthUnits := 1
  independentlyOrientedDomainCount := 1

theorem symmetry_breaking_alone_does_not_form_protodomains :
    uniformlySelectedVacuum.HasBrokenSymmetry ∧
      ¬uniformlySelectedVacuum.FormsProtodomains := by
  simp [ReducedDomainFormationReadout.HasBrokenSymmetry,
    ReducedDomainFormationReadout.FormsProtodomains,
    uniformlySelectedVacuum]

structure LoopProfile where
  vacuumPiOneGenerators : Nat
  selectedLoopWindingMagnitude : Nat

def LoopProfile.FormsString (profile : LoopProfile) : Prop :=
  0 < profile.vacuumPiOneGenerators ∧
    0 < profile.selectedLoopWindingMagnitude

def trivialSelectedLoop : LoopProfile where
  vacuumPiOneGenerators := 1
  selectedLoopWindingMagnitude := 0

theorem nontrivial_pi_one_without_selected_noncontractible_loop_does_not_form_string :
    0 < trivialSelectedLoop.vacuumPiOneGenerators ∧
      ¬trivialSelectedLoop.FormsString := by
  simp [LoopProfile.FormsString, trivialSelectedLoop]

structure VertexProfile where
  vacuumPiTwoGenerators : Nat
  domainsAtSelectedVertex : Nat
  selectedSurfaceChargeMagnitude : Nat

def VertexProfile.FormsMonopole (profile : VertexProfile) : Prop :=
  0 < profile.vacuumPiTwoGenerators ∧
    4 ≤ profile.domainsAtSelectedVertex ∧
      0 < profile.selectedSurfaceChargeMagnitude

def noCollectiveVertex : VertexProfile where
  vacuumPiTwoGenerators := 1
  domainsAtSelectedVertex := 3
  selectedSurfaceChargeMagnitude := 1

theorem nontrivial_pi_two_without_collective_vertex_does_not_form_monopole :
    0 < noCollectiveVertex.vacuumPiTwoGenerators ∧
      ¬noCollectiveVertex.FormsMonopole := by
  simp [VertexProfile.FormsMonopole, noCollectiveVertex]

structure MonopoleDensityHistory where
  initialVertexCount : Nat
  initialMonopoleCount : Nat
  annihilatedMonopoleCount : Nat
  presentMonopoleCount : Nat

def MonopoleDensityHistory.HasOneInEightInitialEstimate
    (history : MonopoleDensityHistory) : Prop :=
  0 < history.initialMonopoleCount ∧
    history.initialVertexCount = 8 * history.initialMonopoleCount

def MonopoleDensityHistory.ConservesMonopoleCount
    (history : MonopoleDensityHistory) : Prop :=
  history.presentMonopoleCount + history.annihilatedMonopoleCount =
    history.initialMonopoleCount

def monopolesWithoutAnnihilation : MonopoleDensityHistory where
  initialVertexCount := 8
  initialMonopoleCount := 1
  annihilatedMonopoleCount := 0
  presentMonopoleCount := 1

def monopolesAfterCompleteAnnihilation : MonopoleDensityHistory where
  initialVertexCount := 8
  initialMonopoleCount := 1
  annihilatedMonopoleCount := 1
  presentMonopoleCount := 0

theorem initial_monopole_estimate_does_not_determine_present_density :
    monopolesWithoutAnnihilation.HasOneInEightInitialEstimate ∧
      monopolesAfterCompleteAnnihilation.HasOneInEightInitialEstimate ∧
      monopolesWithoutAnnihilation.ConservesMonopoleCount ∧
      monopolesAfterCompleteAnnihilation.ConservesMonopoleCount ∧
      monopolesWithoutAnnihilation.presentMonopoleCount ≠
        monopolesAfterCompleteAnnihilation.presentMonopoleCount := by
  norm_num [MonopoleDensityHistory.HasOneInEightInitialEstimate,
    MonopoleDensityHistory.ConservesMonopoleCount,
    monopolesWithoutAnnihilation, monopolesAfterCompleteAnnihilation]

structure ReducedStringNetworkReadout where
  earlyStringCount : Nat
  stringTensionUnits : Nat
  matterInteractionChannels : Nat
  analyzedInhomogeneityMechanisms : Nat

def ReducedStringNetworkReadout.MayAffectEarlyUniverse
    (readout : ReducedStringNetworkReadout) : Prop :=
  0 < readout.earlyStringCount ∧
    0 < readout.stringTensionUnits ∧
      0 < readout.matterInteractionChannels

def ReducedStringNetworkReadout.HasDetailedEffectiveMechanism
    (readout : ReducedStringNetworkReadout) : Prop :=
  readout.MayAffectEarlyUniverse ∧
    0 < readout.analyzedInhomogeneityMechanisms

def interactingButUnanalyzedStringNetwork : ReducedStringNetworkReadout where
  earlyStringCount := 100
  stringTensionUnits := 1
  matterInteractionChannels := 1
  analyzedInhomogeneityMechanisms := 0

theorem possible_early_string_effect_does_not_establish_its_mechanism :
    interactingButUnanalyzedStringNetwork.MayAffectEarlyUniverse ∧
      ¬interactingButUnanalyzedStringNetwork.HasDetailedEffectiveMechanism := by
  simp [ReducedStringNetworkReadout.MayAffectEarlyUniverse,
    ReducedStringNetworkReadout.HasDetailedEffectiveMechanism,
    interactingButUnanalyzedStringNetwork]

end Countermodels

end CosmicDomainFramework

end PhysicsLogic.Papers.Kibble1976
