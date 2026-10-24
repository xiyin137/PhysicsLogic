import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Tactic

/-!
# Spin-Orbit Shell Closure

Mayer 1949 and Haxel-Jensen-Suess 1949 independently use the same narrow
nuclear-structure inference. A selected one-nucleon shell description starts
from a central-field level scheme. A paper-local calculation introduces strong
spin-orbit splitting, separates the `j = l + 1/2` and `j = l - 1/2` partners,
and lowers the higher-`j` partner into the preceding shell relative to the
central-field ordering. A separate
multiplicity and filling calculation produces a calculated closure pattern.
The calculated and observed enhanced-stability patterns remain distinct data.
A paper-local comparison relates them, and a further interpretive bridge
supports the conclusion that spin-orbit splitting accounts for the observed
closures.

The proof-free shell model retains the six selected physical indices and all
twelve proposition-valued relation families used by this route. It stores no
proof of shell-model validity, splitting, filling, empirical agreement, or
physical interpretation.

The neutral shared route does not promote a detailed potential, a microscopic
spin-orbit force, source-specific isotope assignments, isomerism, or many-body
exactness into common hypotheses. Source-qualified countermodels separately
retain the two original constructions, evidence boundaries, and limitations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSpecies uScheme uPattern uRegime uTheory uWorld uDerivation

/--
Shared doubled-total-angular-momentum form of the spin-one-half
spin-orbit partner rule used independently by Mayer 1949 and
Haxel-Jensen-Suess 1949. The first branch is `j = l - 1/2`; the second is
`j = l + 1/2`. Storing `2j` as a natural number keeps the physical rule
visible without importing rational-valued spectroscopy conventions.
-/
def SpinHalfOrbitalPartnerRule
    (twiceJ orbitalAngularMomentum : Nat) : Prop :=
  twiceJ + 1 = 2 * orbitalAngularMomentum ∨
    twiceJ = 2 * orbitalAngularMomentum + 1

namespace SpinHalfOrbitalPartnerRule

/-- The higher-j spin-orbit partner satisfies the shared doubled-j rule. -/
theorem higher_partner_satisfies_rule
    (orbitalAngularMomentum : Nat) :
    SpinHalfOrbitalPartnerRule
      (2 * orbitalAngularMomentum + 1) orbitalAngularMomentum := by
  right
  rfl

/--
For positive orbital angular momentum, the lower-j partner also satisfies
the shared doubled-j rule.
-/
theorem lower_partner_satisfies_rule
    (orbitalAngularMomentum : Nat)
    (positive : 0 < orbitalAngularMomentum) :
    SpinHalfOrbitalPartnerRule
      (2 * orbitalAngularMomentum - 1) orbitalAngularMomentum := by
  left
  omega

namespace Countermodels

structure NamedSpinOrbitPartner where
  twiceJ : Nat
  orbitalAngularMomentum : Nat
  stateCount : Nat

def HasNamedSpinOrbitPartner
    (partner : NamedSpinOrbitPartner) : Prop :=
  partner.twiceJ + 1 = partner.stateCount

def wrongNamedSpinOrbitPartner : NamedSpinOrbitPartner where
  twiceJ := 0
  orbitalAngularMomentum := 2
  stateCount := 1

/--
A listed spin-orbit multiplicity can satisfy `2j + 1` while the listed
orbital and total angular momenta still violate the shared
`j = l plus-or-minus 1/2` relation.
-/
theorem named_spin_orbit_partner_does_not_supply_shared_quantum_number_rule :
    HasNamedSpinOrbitPartner wrongNamedSpinOrbitPartner /\
      Not
        (SpinHalfOrbitalPartnerRule wrongNamedSpinOrbitPartner.twiceJ
          wrongNamedSpinOrbitPartner.orbitalAngularMomentum) := by
  constructor
  · norm_num [HasNamedSpinOrbitPartner, wrongNamedSpinOrbitPartner]
  · norm_num [SpinHalfOrbitalPartnerRule, wrongNamedSpinOrbitPartner]

end Countermodels

end SpinHalfOrbitalPartnerRule

namespace SpinHalfCentralField

/-- Angular eigenvalue of L.S with hbar squared absorbed in the coupling.
The factor is [j(j+1)-l(l+1)-s(s+1)]/2 at s=1/2. -/
noncomputable def angularFactor (orbitalL twiceJ : Nat) : Real :=
  ((twiceJ : Real) * (twiceJ + 2) / 4 -
    (orbitalL : Real) * (orbitalL + 1) - 3 / 4) / 2

noncomputable def levelEnergy (centralEnergy coefficient : Real)
    (orbitalL twiceJ : Nat) : Real :=
  centralEnergy + coefficient * angularFactor orbitalL twiceJ

theorem higher_j_angular_factor (orbitalL : Nat) :
    angularFactor orbitalL (2 * orbitalL + 1) = (orbitalL : Real) / 2 := by
  unfold angularFactor
  push_cast
  ring

theorem lower_j_angular_factor (orbitalL : Nat) (positive : 0 < orbitalL) :
    angularFactor orbitalL (2 * orbitalL - 1) = -((orbitalL : Real) + 1) / 2 := by
  have lowerBound : 1 ≤ 2 * orbitalL := by omega
  unfold angularFactor
  rw [Nat.cast_sub lowerBound]
  push_cast
  ring

/-- A fixed central-field orbital and its spin-one-half interaction.
No energies, occupations, or ordering results are stored independently. -/
structure Doublet where
  orbitalL : Nat
  centralEnergy : Real
  coefficient : Real

namespace Doublet

def higherTwiceJ (data : Doublet) : Nat := 2 * data.orbitalL + 1

def lowerTwiceJ (data : Doublet) : Nat := 2 * data.orbitalL - 1

noncomputable def higherEnergy (data : Doublet) : Real :=
  levelEnergy data.centralEnergy data.coefficient data.orbitalL data.higherTwiceJ

noncomputable def lowerEnergy (data : Doublet) : Real :=
  levelEnergy data.centralEnergy data.coefficient data.orbitalL data.lowerTwiceJ

def higherCapacity (data : Doublet) : Nat := data.higherTwiceJ + 1

/-- There is no lower-j branch when l=0. -/
def lowerCapacity (data : Doublet) : Nat :=
  if 0 < data.orbitalL then data.lowerTwiceJ + 1 else 0

/-- The two branch labels represent physical states only for positive l. -/
def PhysicalPartners (data : Doublet) : Prop :=
  0 < data.orbitalL ∧
    SpinHalfOrbitalPartnerRule data.higherTwiceJ data.orbitalL ∧
      SpinHalfOrbitalPartnerRule data.lowerTwiceJ data.orbitalL ∧
        data.lowerTwiceJ < data.higherTwiceJ

def NonvacuousSpinOrbitDoublet (data : Doublet) : Prop :=
  data.PhysicalPartners ∧ data.higherEnergy ≠ data.lowerEnergy ∧
    data.lowerEnergy - data.higherEnergy =
      -data.coefficient * (2 * (data.orbitalL : Real) + 1) / 2

theorem positive_l_realizes_distinct_physical_partners
    (data : Doublet) (positive : 0 < data.orbitalL) : data.PhysicalPartners := by
  refine ⟨positive, SpinHalfOrbitalPartnerRule.higher_partner_satisfies_rule _,
    SpinHalfOrbitalPartnerRule.lower_partner_satisfies_rule _ positive, ?_⟩
  simp only [lowerTwiceJ, higherTwiceJ]
  omega

theorem higher_energy_formula (data : Doublet) :
    data.higherEnergy = data.centralEnergy + data.coefficient * data.orbitalL / 2 := by
  unfold higherEnergy levelEnergy higherTwiceJ
  rw [higher_j_angular_factor]
  ring

theorem lower_energy_formula (data : Doublet) (positive : 0 < data.orbitalL) :
    data.lowerEnergy =
      data.centralEnergy - data.coefficient * ((data.orbitalL : Real) + 1) / 2 := by
  unfold lowerEnergy levelEnergy lowerTwiceJ
  rw [lower_j_angular_factor _ positive]
  ring

theorem energy_gap_is_set_by_the_same_interaction
    (data : Doublet) (positive : 0 < data.orbitalL) :
    data.lowerEnergy - data.higherEnergy =
      -data.coefficient * (2 * (data.orbitalL : Real) + 1) / 2 := by
  rw [data.higher_energy_formula, data.lower_energy_formula positive]
  ring

theorem higher_j_is_lower_iff_negative_coupling
    (data : Doublet) (positive : 0 < data.orbitalL) :
    data.higherEnergy < data.lowerEnergy ↔ data.coefficient < 0 := by
  have gap := data.energy_gap_is_set_by_the_same_interaction positive
  have factor : 0 < 2 * (data.orbitalL : Real) + 1 := by positivity
  constructor
  · intro order
    by_contra notNegative
    have nonnegative : 0 ≤ data.coefficient := le_of_not_gt notNegative
    nlinarith
  · intro negative
    nlinarith

theorem nonzero_coupling_realizes_nonvacuous_doublet
    (data : Doublet) (positive : 0 < data.orbitalL)
    (nonzero : data.coefficient ≠ 0) : data.NonvacuousSpinOrbitDoublet := by
  refine ⟨data.positive_l_realizes_distinct_physical_partners positive, ?_,
    data.energy_gap_is_set_by_the_same_interaction positive⟩
  intro same
  have gap := data.energy_gap_is_set_by_the_same_interaction positive
  have factor : 0 < 2 * (data.orbitalL : Real) + 1 := by positivity
  have zeroProduct : data.coefficient * (2 * (data.orbitalL : Real) + 1) = 0 := by
    rw [same] at gap
    linarith
  exact nonzero ((mul_eq_zero.mp zeroProduct).resolve_right (ne_of_gt factor))

theorem nuclear_order_realizes_nonvacuous_doublet
    (data : Doublet) (positive : 0 < data.orbitalL)
    (order : data.higherEnergy < data.lowerEnergy) :
    data.NonvacuousSpinOrbitDoublet :=
  data.nonzero_coupling_realizes_nonvacuous_doublet positive
    (ne_of_lt ((data.higher_j_is_lower_iff_negative_coupling positive).mp order))

theorem capacities_count_the_same_two_spin_branches
    (data : Doublet) (positive : 0 < data.orbitalL) :
    data.higherCapacity = 2 * data.orbitalL + 2 ∧
      data.lowerCapacity = 2 * data.orbitalL ∧
        data.higherCapacity + data.lowerCapacity = 2 * (2 * data.orbitalL + 1) := by
  have higher : data.higherCapacity = 2 * data.orbitalL + 2 := by
    simp [higherCapacity, higherTwiceJ, Nat.add_assoc]
  have lower : data.lowerCapacity = 2 * data.orbitalL := by
    simp only [lowerCapacity, positive, if_true]
    exact Nat.sub_add_cancel (by omega : 1 ≤ 2 * data.orbitalL)
  refine ⟨higher, lower, ?_⟩
  rw [higher, lower]
  omega

theorem degeneracy_weighted_energy_has_unchanged_centroid
    (data : Doublet) (positive : 0 < data.orbitalL) :
    (data.higherCapacity : Real) * data.higherEnergy +
      (data.lowerCapacity : Real) * data.lowerEnergy =
        (data.higherCapacity + data.lowerCapacity : Nat) * data.centralEnergy := by
  obtain ⟨higher, lower, _⟩ := data.capacities_count_the_same_two_spin_branches positive
  rw [higher, lower, data.higher_energy_formula, data.lower_energy_formula positive]
  push_cast
  ring

/-- Zero-temperature filling of the actual split levels at a chemical
potential. It does not include any other central-field orbital. -/
noncomputable def occupiedStateCount (data : Doublet) (chemicalPotential : Real) : Nat :=
  (if data.higherEnergy < chemicalPotential then data.higherCapacity else 0) +
    (if data.lowerEnergy < chemicalPotential then data.lowerCapacity else 0)

theorem chemical_potential_in_nuclear_gap_fills_only_higher_j
    (data : Doublet) (chemicalPotential : Real)
    (aboveHigher : data.higherEnergy < chemicalPotential)
    (belowLower : chemicalPotential < data.lowerEnergy) :
    data.occupiedStateCount chemicalPotential = data.higherCapacity := by
  simp [occupiedStateCount, aboveHigher, not_lt_of_ge (le_of_lt belowLower)]

theorem chemical_potential_in_reversed_gap_fills_only_lower_j
    (data : Doublet) (chemicalPotential : Real)
    (aboveLower : data.lowerEnergy < chemicalPotential)
    (belowHigher : chemicalPotential < data.higherEnergy) :
    data.occupiedStateCount chemicalPotential = data.lowerCapacity := by
  simp [occupiedStateCount, aboveLower, not_lt_of_ge (le_of_lt belowHigher)]

def shiftEnergyOrigin (data : Doublet) (shift : Real) : Doublet :=
  { data with centralEnergy := data.centralEnergy + shift }

theorem energy_origin_shift_translates_both_levels (data : Doublet) (shift : Real) :
    (data.shiftEnergyOrigin shift).higherEnergy = data.higherEnergy + shift ∧
      (data.shiftEnergyOrigin shift).lowerEnergy = data.lowerEnergy + shift := by
  constructor <;>
    simp only [higherEnergy, lowerEnergy, higherTwiceJ, lowerTwiceJ,
      shiftEnergyOrigin, levelEnergy] <;> ring

theorem shifting_energy_and_chemical_potential_preserves_occupation
    (data : Doublet) (shift chemicalPotential : Real) :
    (data.shiftEnergyOrigin shift).occupiedStateCount (chemicalPotential + shift) =
      data.occupiedStateCount chemicalPotential := by
  obtain ⟨higher, lower⟩ := data.energy_origin_shift_translates_both_levels shift
  unfold occupiedStateCount
  rw [higher, lower]
  simp [higherCapacity, lowerCapacity, higherTwiceJ, lowerTwiceJ, shiftEnergyOrigin]

theorem s_orbital_has_no_spin_orbit_shift (data : Doublet) (sOrbital : data.orbitalL = 0) :
    data.higherEnergy = data.centralEnergy ∧ ¬data.PhysicalPartners := by
  constructor
  · rw [data.higher_energy_formula, sOrbital]
    simp
  · intro partners
    simpa [sOrbital] using partners.1

theorem s_orbital_occupation_counts_only_the_physical_two_states
    (data : Doublet) (sOrbital : data.orbitalL = 0) (chemicalPotential : Real) :
    data.occupiedStateCount chemicalPotential =
      if data.centralEnergy < chemicalPotential then 2 else 0 := by
  have higher := (data.s_orbital_has_no_spin_orbit_shift sOrbital).1
  simp [occupiedStateCount, higher, higherCapacity, higherTwiceJ,
    lowerCapacity, sOrbital]

end Doublet

/-- Even under the spin-one-half angular rule, a spin readout need not
determine the orbital angular momentum or its spatial parity. -/
theorem equal_total_spin_can_have_distinct_orbital_angular_momenta_and_parities :
    SpinHalfOrbitalPartnerRule 5 2 ∧ SpinHalfOrbitalPartnerRule 5 3 ∧
      (2 : Nat) ≠ 3 ∧ (-1 : Int) ^ 2 ≠ (-1 : Int) ^ 3 := by
  norm_num [SpinHalfOrbitalPartnerRule]

end SpinHalfCentralField

/--
The selected spin-orbit reorganization used as the activity witness in the
mechanistic-explanation projection. Its source and reorganized schemes remain
separately represented, and the nucleon species remains explicit.
-/
structure SpinOrbitReorganization
    (Species : Type uSpecies) (Scheme : Type uScheme) where
  species : Species
  centralScheme : Scheme
  spinOrbitScheme : Scheme

/--
Proof-free ordinary structure for the shared shell-closure explanation. It
retains the selected central and spin-orbit schemes together with the
relations used by the reorganization and filling calculation. Observed
stability, empirical matching, and the interpretive account are excluded:
they belong to the explained phenomenon. Paper provenance is also excluded
from this ordinary physical constraint.
-/
structure SpinOrbitShellClosureConstraint
    (Species : Type uSpecies)
    (Scheme : Type uScheme)
    (Pattern : Type uPattern)
    (Regime : Type uRegime) where
  species : Species
  centralScheme : Scheme
  spinOrbitScheme : Scheme
  calculatedClosurePattern : Pattern
  regime : Regime
  validAt : Species → Regime → Prop
  independentParticleShellDescriptionAt : Species → Regime → Prop
  centralFieldLevelSchemeAt : Scheme → Species → Regime → Prop
  spinOrbitCouplingIncludedAt : Scheme → Species → Regime → Prop
  spinOrbitPartnersSplitAt : Scheme → Scheme → Species → Regime → Prop
  higherJPartnersReorderedIntoPrecedingShellAt :
    Scheme → Scheme → Species → Regime → Prop
  splitLevelMultiplicitiesCalculatedAt : Scheme → Species → Regime → Prop
  shellFillingCalculatedAt : Scheme → Pattern → Species → Regime → Prop
  calculatedClosurePatternAt : Pattern → Species → Regime → Prop

/--
Source-sensitive refinement of the ordinary shell-closure constraint. It adds
one typed paper-local derivation and a proposition-valued realization relation
without making provenance part of ordinary physical explanation.
-/
structure SpinOrbitShellClosureSourceConstraint
    (Species : Type uSpecies)
    (Scheme : Type uScheme)
    (Pattern : Type uPattern)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  shellClosureConstraint :
    SpinOrbitShellClosureConstraint Species Scheme Pattern Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The observed shell-closure phenomenon kept distinct from its source
calculation. It records the selected calculated and observed patterns and the
relations needed for empirical agreement and the qualified spin-orbit
account, but contains no central-field calculation or derivation token.
-/
structure ObservedSpinOrbitShellClosurePhenomenon
    (Species : Type uSpecies)
    (Scheme : Type uScheme)
    (Pattern : Type uPattern)
    (Regime : Type uRegime) where
  species : Species
  spinOrbitScheme : Scheme
  calculatedClosurePattern : Pattern
  observedClosurePattern : Pattern
  regime : Regime
  observedEnhancedStabilityPatternAt : Pattern → Species → Regime → Prop
  calculatedClosurePatternAt : Pattern → Species → Regime → Prop
  calculatedPatternMatchesObservedAt :
    Pattern → Pattern → Species → Regime → Prop
  spinOrbitSplittingAccountsForObservedClosuresAt :
    Scheme → Pattern → Pattern → Species → Regime → Prop

/--
Proof-free data selected from one shell-closure calculation. Besides the six
physical indices, the model retains exactly the proposition-valued relations
used by the shared route.
-/
structure SpinOrbitShellClosureModel
    (Species : Type uSpecies)
    (Scheme : Type uScheme)
    (Pattern : Type uPattern)
    (Regime : Type uRegime) where
  species : Species
  centralScheme : Scheme
  spinOrbitScheme : Scheme
  calculatedClosurePattern : Pattern
  observedClosurePattern : Pattern
  regime : Regime
  validAt : Species → Regime → Prop
  independentParticleShellDescriptionAt :
    Species → Regime → Prop
  centralFieldLevelSchemeAt :
    Scheme → Species → Regime → Prop
  observedEnhancedStabilityPatternAt :
    Pattern → Species → Regime → Prop
  spinOrbitCouplingIncludedAt :
    Scheme → Species → Regime → Prop
  spinOrbitPartnersSplitAt :
    Scheme → Scheme → Species → Regime → Prop
  higherJPartnersReorderedIntoPrecedingShellAt :
    Scheme → Scheme → Species → Regime → Prop
  splitLevelMultiplicitiesCalculatedAt :
    Scheme → Species → Regime → Prop
  shellFillingCalculatedAt :
    Scheme → Pattern → Species → Regime → Prop
  calculatedClosurePatternAt :
    Pattern → Species → Regime → Prop
  calculatedPatternMatchesObservedAt :
    Pattern → Pattern → Species → Regime → Prop
  spinOrbitSplittingAccountsForObservedClosuresAt :
    Scheme → Scheme → Pattern → Pattern → Species → Regime → Prop

structure SpinOrbitShellClosureTheory
    (Theory : Type uTheory)
    (Species : Type uSpecies)
    (Scheme : Type uScheme)
    (Pattern : Type uPattern)
    (Regime : Type uRegime) where
  theory : Theory
  model : SpinOrbitShellClosureModel Species Scheme Pattern Regime

structure SpinOrbitShellClosureWorld
    (World : Type uWorld)
    (Species : Type uSpecies)
    (Scheme : Type uScheme)
    (Pattern : Type uPattern)
    (Regime : Type uRegime) where
  world : World
  model : SpinOrbitShellClosureModel Species Scheme Pattern Regime

inductive SpinOrbitShellClosureClaim where
  | selectedSpinOrbitShellClosureSemantics
  | selectedSpinOrbitShellClosureSetup
  | selectedShellModelSetup
  | observedClosurePattern
  | spinOrbitCalculation
  | spinOrbitPartnersSplit
  | higherJPartnersReorderedIntoPrecedingShell
  | fillingCalculation
  | multiplicitiesCalculated
  | shellFillingCalculated
  | calculatedClosurePattern
  | empiricalComparison
  | calculatedPatternMatchesObservation
  | spinOrbitInterpretation
  | spinOrbitMechanismAccountsForObservedClosures
  | routeApplicable
  | establishedSpinOrbitShellClosure
deriving DecidableEq, Repr

structure SpinOrbitShellClosureInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Species : Type uSpecies)
    (Scheme : Type uScheme)
    (Pattern : Type uPattern)
    (Regime : Type uRegime) where
  theoryUsesShellClosureModel :
    Theory →
      SpinOrbitShellClosureModel Species Scheme Pattern Regime →
      Prop
  shellClosureModelRepresentsWorld :
    SpinOrbitShellClosureModel Species Scheme Pattern Regime →
      World → Prop
  theoryClaim :
    Theory →
      SpinOrbitShellClosureModel Species Scheme Pattern Regime →
      SpinOrbitShellClosureClaim → Prop
  physicalClaim :
    World →
      SpinOrbitShellClosureModel Species Scheme Pattern Regime →
      SpinOrbitShellClosureClaim → Prop

/--
Shared relational semantics for the repeated spin-orbit shell-closure
inference. The central-field and spin-orbit schemes and the selected closure
patterns receive their physical meanings only in paper-local adapters.
-/
structure SpinOrbitShellClosureContext
    (Species : Type uSpecies)
    (Scheme : Type uScheme)
    (Pattern : Type uPattern)
    (Regime : Type uRegime) where
  selectedSpecies : Species
  selectedCentralScheme : Scheme
  selectedSpinOrbitScheme : Scheme
  selectedCalculatedClosurePattern : Pattern
  selectedObservedClosurePattern : Pattern
  selectedRegime : Regime
  validity : ValidityContext Species Regime
  independentParticleShellDescriptionAt :
    Species → Regime → Prop
  centralFieldLevelSchemeAt :
    Scheme → Species → Regime → Prop
  observedEnhancedStabilityPatternAt :
    Pattern → Species → Regime → Prop
  spinOrbitCouplingIncludedAt :
    Scheme → Species → Regime → Prop
  spinOrbitPartnersSplitAt :
    Scheme → Scheme → Species → Regime → Prop
  higherJPartnersReorderedIntoPrecedingShellAt :
    Scheme → Scheme → Species → Regime → Prop
  splitLevelMultiplicitiesCalculatedAt :
    Scheme → Species → Regime → Prop
  shellFillingCalculatedAt :
    Scheme → Pattern → Species → Regime → Prop
  calculatedClosurePatternAt :
    Pattern → Species → Regime → Prop
  calculatedPatternMatchesObservedAt :
    Pattern → Pattern → Species → Regime → Prop
  spinOrbitSplittingAccountsForObservedClosuresAt :
    Scheme → Scheme → Pattern → Pattern → Species → Regime → Prop

namespace SpinOrbitShellClosureModel

variable
  {Species : Type uSpecies}
  {Scheme : Type uScheme}
  {Pattern : Type uPattern}
  {Regime : Type uRegime}

def ShellModelSetup
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model.validAt model.species model.regime ∧
    model.independentParticleShellDescriptionAt model.species model.regime ∧
      model.centralFieldLevelSchemeAt
        model.centralScheme model.species model.regime

def SpinOrbitCalculation
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model.ShellModelSetup →
    model.spinOrbitCouplingIncludedAt
        model.spinOrbitScheme model.species model.regime ∧
      model.spinOrbitPartnersSplitAt
          model.centralScheme model.spinOrbitScheme model.species
            model.regime ∧
        model.higherJPartnersReorderedIntoPrecedingShellAt
          model.centralScheme model.spinOrbitScheme model.species model.regime

def FillingCalculation
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model.ShellModelSetup →
    model.spinOrbitPartnersSplitAt
        model.centralScheme model.spinOrbitScheme model.species
          model.regime →
      model.higherJPartnersReorderedIntoPrecedingShellAt
          model.centralScheme model.spinOrbitScheme model.species model.regime →
        model.splitLevelMultiplicitiesCalculatedAt
            model.spinOrbitScheme model.species model.regime ∧
          model.shellFillingCalculatedAt
              model.spinOrbitScheme model.calculatedClosurePattern
                model.species model.regime ∧
            model.calculatedClosurePatternAt
              model.calculatedClosurePattern model.species model.regime

def EmpiricalComparison
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model.observedEnhancedStabilityPatternAt
      model.observedClosurePattern model.species model.regime →
    model.calculatedClosurePatternAt
        model.calculatedClosurePattern model.species model.regime →
      model.calculatedPatternMatchesObservedAt
        model.calculatedClosurePattern model.observedClosurePattern
          model.species model.regime

def SpinOrbitInterpretation
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model.calculatedClosurePatternAt
      model.calculatedClosurePattern model.species model.regime →
    model.observedEnhancedStabilityPatternAt
        model.observedClosurePattern model.species model.regime →
      model.calculatedPatternMatchesObservedAt
          model.calculatedClosurePattern model.observedClosurePattern
            model.species model.regime →
        model.spinOrbitSplittingAccountsForObservedClosuresAt
          model.centralScheme model.spinOrbitScheme
            model.calculatedClosurePattern model.observedClosurePattern
              model.species model.regime

def TechnicalRouteApplicable
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model.ShellModelSetup ∧
    model.observedEnhancedStabilityPatternAt
        model.observedClosurePattern model.species model.regime ∧
      model.SpinOrbitCalculation ∧
        model.FillingCalculation ∧
          model.EmpiricalComparison ∧
            model.SpinOrbitInterpretation

/--
The complete inhabited shell-closure route at one selected model.

This direct proposition is stronger than the implication-valued calculation,
comparison, and interpretation contracts: an absent shell-model setup or
observed pattern cannot make it true. It records only the shared stopping
point earned by Mayer and Haxel-Jensen-Suess: the selected central scheme,
spin-orbit scheme, calculated pattern, observed pattern, and all twelve
route-used relations. It does not determine a detailed nuclear interaction or
promote either paper's controlled particle model into an exact many-body
derivation.
-/
def NonvacuousSpinOrbitShellClosureAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model.validAt model.species model.regime ∧
    model.independentParticleShellDescriptionAt model.species model.regime ∧
      model.centralFieldLevelSchemeAt
          model.centralScheme model.species model.regime ∧
        model.observedEnhancedStabilityPatternAt
            model.observedClosurePattern model.species model.regime ∧
          model.spinOrbitCouplingIncludedAt
              model.spinOrbitScheme model.species model.regime ∧
            model.spinOrbitPartnersSplitAt
                model.centralScheme model.spinOrbitScheme model.species
                  model.regime ∧
              model.higherJPartnersReorderedIntoPrecedingShellAt
                  model.centralScheme model.spinOrbitScheme model.species
                    model.regime ∧
                model.splitLevelMultiplicitiesCalculatedAt
                    model.spinOrbitScheme model.species model.regime ∧
                  model.shellFillingCalculatedAt
                      model.spinOrbitScheme model.calculatedClosurePattern
                        model.species model.regime ∧
                    model.calculatedClosurePatternAt
                        model.calculatedClosurePattern model.species
                          model.regime ∧
                      model.calculatedPatternMatchesObservedAt
                          model.calculatedClosurePattern
                            model.observedClosurePattern model.species
                              model.regime ∧
                        model.spinOrbitSplittingAccountsForObservedClosuresAt
                          model.centralScheme model.spinOrbitScheme
                            model.calculatedClosurePattern
                              model.observedClosurePattern model.species
                                model.regime

/-- The exact spin-orbit reorganization retained by this calculation model. -/
def selectedSpinOrbitReorganization
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) :
    SpinOrbitReorganization Species Scheme where
  species := model.species
  centralScheme := model.centralScheme
  spinOrbitScheme := model.spinOrbitScheme

/-- The ordinary shell-closure constraint selected from one model. -/
def selectedSpinOrbitShellClosureConstraint
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) :
    SpinOrbitShellClosureConstraint Species Scheme Pattern Regime where
  species := model.species
  centralScheme := model.centralScheme
  spinOrbitScheme := model.spinOrbitScheme
  calculatedClosurePattern := model.calculatedClosurePattern
  regime := model.regime
  validAt := model.validAt
  independentParticleShellDescriptionAt :=
    model.independentParticleShellDescriptionAt
  centralFieldLevelSchemeAt := model.centralFieldLevelSchemeAt
  spinOrbitCouplingIncludedAt := model.spinOrbitCouplingIncludedAt
  spinOrbitPartnersSplitAt := model.spinOrbitPartnersSplitAt
  higherJPartnersReorderedIntoPrecedingShellAt :=
    model.higherJPartnersReorderedIntoPrecedingShellAt
  splitLevelMultiplicitiesCalculatedAt :=
    model.splitLevelMultiplicitiesCalculatedAt
  shellFillingCalculatedAt := model.shellFillingCalculatedAt
  calculatedClosurePatternAt := model.calculatedClosurePatternAt

/-- The source-sensitive shell-closure constraint selected from one model. -/
def selectedSpinOrbitShellClosureSourceConstraint
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    SpinOrbitShellClosureSourceConstraint
      Species Scheme Pattern Regime Derivation where
  shellClosureConstraint := model.selectedSpinOrbitShellClosureConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The empirically interpreted closure phenomenon selected by the model. -/
def selectedObservedSpinOrbitShellClosurePhenomenon
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) :
    ObservedSpinOrbitShellClosurePhenomenon
      Species Scheme Pattern Regime where
  species := model.species
  spinOrbitScheme := model.spinOrbitScheme
  calculatedClosurePattern := model.calculatedClosurePattern
  observedClosurePattern := model.observedClosurePattern
  regime := model.regime
  observedEnhancedStabilityPatternAt :=
    model.observedEnhancedStabilityPatternAt
  calculatedClosurePatternAt := model.calculatedClosurePatternAt
  calculatedPatternMatchesObservedAt :=
    model.calculatedPatternMatchesObservedAt
  spinOrbitSplittingAccountsForObservedClosuresAt :=
    fun scheme calculated observed species regime =>
      model.spinOrbitSplittingAccountsForObservedClosuresAt
        model.centralScheme scheme calculated observed species regime

/-- Direct occurrence of the selected observed closure phenomenon. -/
def SelectedObservedSpinOrbitShellClosurePhenomenonAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model.observedEnhancedStabilityPatternAt
      model.observedClosurePattern model.species model.regime ∧
    model.calculatedClosurePatternAt
        model.calculatedClosurePattern model.species model.regime ∧
      model.calculatedPatternMatchesObservedAt
          model.calculatedClosurePattern model.observedClosurePattern
            model.species model.regime ∧
        model.spinOrbitSplittingAccountsForObservedClosuresAt
          model.centralScheme model.spinOrbitScheme
            model.calculatedClosurePattern model.observedClosurePattern
              model.species model.regime

/--
Mechanistic-explanation semantics for the selected shell-closure route.
Nucleons are the components, the typed spin-orbit reorganization is the
activity, and the reorganized level scheme is the organization. Empirical
prediction and the physical account of the observed closures remain distinct
relations. Prediction here means calculated-pattern agreement in the selected
model; it does not assert that the papers made a historically novel forecast.
-/
def toMechanisticExplanationContext
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) :
    MechanisticExplanationContext
      Species (SpinOrbitReorganization Species Scheme) Scheme Pattern Regime where
  componentIn := fun species organization regime =>
    species = model.species ∧
      organization = model.spinOrbitScheme ∧
        regime = model.regime ∧
          model.validAt species regime ∧
            model.independentParticleShellDescriptionAt species regime ∧
              model.centralFieldLevelSchemeAt
                model.centralScheme species regime
  activityOf := fun activity species regime =>
    activity = model.selectedSpinOrbitReorganization ∧
      species = model.species ∧
        regime = model.regime ∧
          model.spinOrbitCouplingIncludedAt
              model.spinOrbitScheme species regime ∧
            model.spinOrbitPartnersSplitAt
                model.centralScheme model.spinOrbitScheme species regime ∧
              model.higherJPartnersReorderedIntoPrecedingShellAt
                model.centralScheme model.spinOrbitScheme species regime
  organizedAs := fun organization regime =>
    organization = model.spinOrbitScheme ∧
      regime = model.regime ∧
        model.splitLevelMultiplicitiesCalculatedAt
            organization model.species regime ∧
          model.shellFillingCalculatedAt
              organization model.calculatedClosurePattern
                model.species regime ∧
            model.calculatedClosurePatternAt
              model.calculatedClosurePattern model.species regime
  organizationProduces := fun organization phenomenon regime =>
    organization = model.spinOrbitScheme ∧
      phenomenon = model.observedClosurePattern ∧
        regime = model.regime ∧
          model.spinOrbitSplittingAccountsForObservedClosuresAt
            model.centralScheme organization model.calculatedClosurePattern
              phenomenon model.species regime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = model.observedClosurePattern ∧
      regime = model.regime ∧
        model.observedEnhancedStabilityPatternAt
            phenomenon model.species regime ∧
          model.calculatedClosurePatternAt
              model.calculatedClosurePattern model.species regime ∧
            model.calculatedPatternMatchesObservedAt
              model.calculatedClosurePattern phenomenon model.species regime

/--
The complete spin-orbit shell-closure result realizes a nonvacuous
mechanistic explanation of the selected observed closure pattern.
-/
def DirectMechanisticSpinOrbitExplanationAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model.toMechanisticExplanationContext.MechanisticallyExplains
    model.observedClosurePattern model.regime

theorem nonvacuous_shell_closure_realizes_mechanistic_explanation
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime)
    (result : model.NonvacuousSpinOrbitShellClosureAt) :
    model.DirectMechanisticSpinOrbitExplanationAt := by
  rcases result with
    ⟨valid, independentParticle, centralField, observed, coupling,
      partnersSplit, higherJReordered, multiplicities, filling, calculated,
      matchesObservation, accountsForObserved⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.species, model.selectedSpinOrbitReorganization,
        model.spinOrbitScheme, ?_, ?_, ?_, ?_⟩
    · exact
        ⟨rfl, rfl, rfl, valid, independentParticle, centralField⟩
    · exact
        ⟨rfl, rfl, rfl, coupling, partnersSplit, higherJReordered⟩
    · exact ⟨rfl, rfl, multiplicities, filling, calculated⟩
    · exact ⟨rfl, rfl, rfl, accountsForObserved⟩
  · exact ⟨rfl, rfl, observed, calculated, matchesObservation⟩

end SpinOrbitShellClosureModel

namespace SpinOrbitShellClosureContext

variable
  {Species : Type uSpecies}
  {Scheme : Type uScheme}
  {Pattern : Type uPattern}
  {Regime : Type uRegime}
  (context :
    SpinOrbitShellClosureContext Species Scheme Pattern Regime)

def modelAt
    (species : Species)
    (centralScheme spinOrbitScheme : Scheme)
    (calculatedClosurePattern observedClosurePattern : Pattern)
    (regime : Regime) :
    SpinOrbitShellClosureModel Species Scheme Pattern Regime where
  species := species
  centralScheme := centralScheme
  spinOrbitScheme := spinOrbitScheme
  calculatedClosurePattern := calculatedClosurePattern
  observedClosurePattern := observedClosurePattern
  regime := regime
  validAt := context.validity.validAt
  independentParticleShellDescriptionAt :=
    context.independentParticleShellDescriptionAt
  centralFieldLevelSchemeAt := context.centralFieldLevelSchemeAt
  observedEnhancedStabilityPatternAt :=
    context.observedEnhancedStabilityPatternAt
  spinOrbitCouplingIncludedAt := context.spinOrbitCouplingIncludedAt
  spinOrbitPartnersSplitAt := context.spinOrbitPartnersSplitAt
  higherJPartnersReorderedIntoPrecedingShellAt :=
    context.higherJPartnersReorderedIntoPrecedingShellAt
  splitLevelMultiplicitiesCalculatedAt :=
    context.splitLevelMultiplicitiesCalculatedAt
  shellFillingCalculatedAt := context.shellFillingCalculatedAt
  calculatedClosurePatternAt := context.calculatedClosurePatternAt
  calculatedPatternMatchesObservedAt :=
    context.calculatedPatternMatchesObservedAt
  spinOrbitSplittingAccountsForObservedClosuresAt :=
    context.spinOrbitSplittingAccountsForObservedClosuresAt

/--
The unique shell-closure model fixed by the context's six selected physical
values and twelve route-defining relation families.
-/
def selectedModel :
    SpinOrbitShellClosureModel Species Scheme Pattern Regime :=
  context.modelAt context.selectedSpecies context.selectedCentralScheme
    context.selectedSpinOrbitScheme context.selectedCalculatedClosurePattern
      context.selectedObservedClosurePattern context.selectedRegime

/--
Exact selected semantics is equality with the context-owned model, not a model
reconstructed from the candidate's own six indices.
-/
def SelectedSpinOrbitShellClosureSemanticsAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model = context.selectedModel

def ShellModelSetupAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model.ShellModelSetup

/--
The exact pre-output shell-model setup used for theory/model/world grounding.
It combines the context-owned model with validity, the independent-particle
description, and the selected central-field scheme, but assumes no observed
closure pattern, spin-orbit calculation, filling, empirical comparison, or
interpretive output.
-/
def SelectedSpinOrbitShellClosureSetupAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  context.SelectedSpinOrbitShellClosureSemanticsAt model ∧
    ShellModelSetupAt model

def SpinOrbitCalculationAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model.SpinOrbitCalculation

def FillingCalculationAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model.FillingCalculation

def EmpiricalComparisonAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model.EmpiricalComparison

def SpinOrbitInterpretationAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  model.SpinOrbitInterpretation

def SpinOrbitShellClosureRouteApplicableAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  context.SelectedSpinOrbitShellClosureSemanticsAt model ∧
    model.TechnicalRouteApplicable

def EstablishedSpinOrbitShellClosureAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  context.SelectedSpinOrbitShellClosureSemanticsAt model ∧
    model.validAt model.species model.regime ∧
      model.independentParticleShellDescriptionAt model.species model.regime ∧
        model.centralFieldLevelSchemeAt
            model.centralScheme model.species model.regime ∧
          model.observedEnhancedStabilityPatternAt
              model.observedClosurePattern model.species model.regime ∧
            model.spinOrbitCouplingIncludedAt
                model.spinOrbitScheme model.species model.regime ∧
              model.spinOrbitPartnersSplitAt
                  model.centralScheme model.spinOrbitScheme model.species
                    model.regime ∧
                model.higherJPartnersReorderedIntoPrecedingShellAt
                    model.centralScheme model.spinOrbitScheme model.species
                      model.regime ∧
                  model.splitLevelMultiplicitiesCalculatedAt
                      model.spinOrbitScheme model.species model.regime ∧
                    model.shellFillingCalculatedAt
                        model.spinOrbitScheme model.calculatedClosurePattern
                          model.species model.regime ∧
                      model.calculatedClosurePatternAt
                          model.calculatedClosurePattern model.species
                            model.regime ∧
                        model.calculatedPatternMatchesObservedAt
                            model.calculatedClosurePattern
                              model.observedClosurePattern model.species
                                model.regime ∧
                          model.spinOrbitSplittingAccountsForObservedClosuresAt
                            model.centralScheme model.spinOrbitScheme
                              model.calculatedClosurePattern
                                model.observedClosurePattern model.species
                                  model.regime

/-!
This ordinary structural explanation captures only the repeated physical
dependency: an exactly selected central-field shell model is reorganized by
strong spin-orbit splitting, its split levels are counted and filled, and
separate empirical and interpretive bridges relate the calculated pattern to
the observed closures. Paper-local provenance is retained separately below.
-/
def toStructuralExplanationContext
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) :
    StructuralExplanationContext
      (SpinOrbitShellClosureModel Species Scheme Pattern Regime)
      (SpinOrbitShellClosureConstraint Species Scheme Pattern Regime)
      (ObservedSpinOrbitShellClosurePhenomenon
        Species Scheme Pattern Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedSpinOrbitShellClosureConstraint ∧
        regime = model.regime ∧
          context.SpinOrbitShellClosureRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedObservedSpinOrbitShellClosurePhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedObservedSpinOrbitShellClosurePhenomenonAt

/--
Ordinary structural explanation of the selected empirically interpreted
shell-closure phenomenon.
-/
def DirectStructuralSpinOrbitShellClosureExplanationAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedObservedSpinOrbitShellClosurePhenomenon model.regime

/--
Source-sensitive structural semantics for one typed paper-local shell
derivation. The source constraint wraps the ordinary constraint and requires
its route plus a realized derivation token.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (SpinOrbitShellClosureModel Species Scheme Pattern Regime)
      (SpinOrbitShellClosureSourceConstraint
        Species Scheme Pattern Regime Derivation)
      (ObservedSpinOrbitShellClosurePhenomenon
        Species Scheme Pattern Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedSpinOrbitShellClosureSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedSpinOrbitShellClosureConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def DirectSourceStructuralSpinOrbitShellClosureExplanationAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedObservedSpinOrbitShellClosurePhenomenon model.regime

theorem established_closure_iff_selected_semantics_and_nonvacuous
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime} :
    context.EstablishedSpinOrbitShellClosureAt model ↔
      context.SelectedSpinOrbitShellClosureSemanticsAt model ∧
        model.NonvacuousSpinOrbitShellClosureAt := by
  rfl

def ClaimHoldsAt
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) :
    SpinOrbitShellClosureClaim → Prop
  | .selectedSpinOrbitShellClosureSemantics =>
      context.SelectedSpinOrbitShellClosureSemanticsAt model
  | .selectedSpinOrbitShellClosureSetup =>
      context.SelectedSpinOrbitShellClosureSetupAt model
  | .selectedShellModelSetup =>
      model.ShellModelSetup
  | .observedClosurePattern =>
      model.observedEnhancedStabilityPatternAt
        model.observedClosurePattern model.species model.regime
  | .spinOrbitCalculation =>
      model.SpinOrbitCalculation
  | .spinOrbitPartnersSplit =>
      model.spinOrbitPartnersSplitAt
        model.centralScheme model.spinOrbitScheme model.species model.regime
  | .higherJPartnersReorderedIntoPrecedingShell =>
      model.higherJPartnersReorderedIntoPrecedingShellAt
        model.centralScheme model.spinOrbitScheme model.species model.regime
  | .fillingCalculation =>
      model.FillingCalculation
  | .multiplicitiesCalculated =>
      model.splitLevelMultiplicitiesCalculatedAt
        model.spinOrbitScheme model.species model.regime
  | .shellFillingCalculated =>
      model.shellFillingCalculatedAt
        model.spinOrbitScheme model.calculatedClosurePattern
          model.species model.regime
  | .calculatedClosurePattern =>
      model.calculatedClosurePatternAt
        model.calculatedClosurePattern model.species model.regime
  | .empiricalComparison =>
      model.EmpiricalComparison
  | .calculatedPatternMatchesObservation =>
      model.calculatedPatternMatchesObservedAt
        model.calculatedClosurePattern model.observedClosurePattern
          model.species model.regime
  | .spinOrbitInterpretation =>
      model.SpinOrbitInterpretation
  | .spinOrbitMechanismAccountsForObservedClosures =>
      model.spinOrbitSplittingAccountsForObservedClosuresAt
        model.centralScheme model.spinOrbitScheme
          model.calculatedClosurePattern model.observedClosurePattern
            model.species model.regime
  | .routeApplicable =>
      context.SpinOrbitShellClosureRouteApplicableAt model
  | .establishedSpinOrbitShellClosure =>
      context.EstablishedSpinOrbitShellClosureAt model

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) :
    SpinOrbitShellClosureTheory Theory Species Scheme Pattern Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) :
    SpinOrbitShellClosureWorld World Species Scheme Pattern Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpinOrbitShellClosureInterpretation
        Theory World Species Scheme Pattern Regime) :
    TheoryModelContext
      (SpinOrbitShellClosureWorld World Species Scheme Pattern Regime)
      (SpinOrbitShellClosureTheory Theory Species Scheme Pattern Regime)
      (SpinOrbitShellClosureModel Species Scheme Pattern Regime)
      SpinOrbitShellClosureClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedSpinOrbitShellClosureSetupAt model ∧
        interpretation.theoryUsesShellClosureModel theory.theory model
  represents model world _scope :=
    model = world.model ∧
      context.SelectedSpinOrbitShellClosureSetupAt model ∧
        interpretation.shellClosureModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedSpinOrbitShellClosureSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesShellClosureModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.shellClosureModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpinOrbitShellClosureInterpretation
        Theory World Species Scheme Pattern Regime)
    (theory : Theory)
    (world : World)
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (theoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (worldAt world model) ())

def TheoryModelGroundedSpinOrbitShellClosureAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpinOrbitShellClosureInterpretation
        Theory World Species Scheme Pattern Regime)
    (theory : Theory)
    (world : World)
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime) : Prop :=
  context.EstablishedSpinOrbitShellClosureAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem applicable_route_establishes_spin_orbit_shell_closure
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (applicable :
      context.SpinOrbitShellClosureRouteApplicableAt model) :
    context.EstablishedSpinOrbitShellClosureAt model := by
  rcases applicable with
    ⟨selected, setup, observed, spinOrbitCalculation,
      fillingCalculation, empiricalComparison, spinOrbitInterpretation⟩
  rcases spinOrbitCalculation setup with
    ⟨coupling, partnersSplit, higherJReordered⟩
  rcases fillingCalculation setup partnersSplit higherJReordered with
    ⟨multiplicities, filling, closures⟩
  have matchesObservation := empiricalComparison observed closures
  have explains :=
    spinOrbitInterpretation closures observed matchesObservation
  exact
    ⟨selected, setup.1, setup.2.1, setup.2.2, observed, coupling,
      partnersSplit, higherJReordered, multiplicities, filling, closures,
      matchesObservation, explains⟩

/--
The applicable route directly exhibits the phenomenon used by the structural
explanation. This proof applies the calculation, comparison, and
interpretation contracts in order; it does not pass through the packaged
established endpoint.
-/
theorem applicable_route_exhibits_observed_spin_orbit_shell_closure
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (applicable :
      context.SpinOrbitShellClosureRouteApplicableAt model) :
    model.SelectedObservedSpinOrbitShellClosurePhenomenonAt := by
  rcases applicable with
    ⟨_selected, setup, observed, spinOrbitCalculation,
      fillingCalculation, empiricalComparison, spinOrbitInterpretation⟩
  rcases spinOrbitCalculation setup with
    ⟨_coupling, partnersSplit, higherJReordered⟩
  rcases fillingCalculation setup partnersSplit higherJReordered with
    ⟨_multiplicities, _filling, closures⟩
  have matchesObservation := empiricalComparison observed closures
  have accountsForObserved :=
    spinOrbitInterpretation closures observed matchesObservation
  exact ⟨observed, closures, matchesObservation, accountsForObserved⟩

/--
The applicable shared route yields ordinary structural explanation without
consuming either the established or nonvacuous output bundle.
-/
theorem applicable_route_realizes_structural_spin_orbit_shell_closure_explanation
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (applicable :
      context.SpinOrbitShellClosureRouteApplicableAt model) :
    context.DirectStructuralSpinOrbitShellClosureExplanationAt model := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model model.selectedSpinOrbitShellClosureConstraint
      model.selectedObservedSpinOrbitShellClosurePhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context.applicable_route_exhibits_observed_spin_orbit_shell_closure
          candidateRoute⟩

/--
An independently realized paper-local derivation plus the applicable shared
route yields source-sensitive explanation without consuming either endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_spin_orbit_shell_closure_explanation
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.SpinOrbitShellClosureRouteApplicableAt model) :
    context.DirectSourceStructuralSpinOrbitShellClosureExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (model.selectedSpinOrbitShellClosureSourceConstraint
        sourceDerivation derivationObtains)
      model.selectedObservedSpinOrbitShellClosurePhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        _sourceRealized, _sameCandidate, _ordinaryConstraint,
          _ordinaryRegime, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context.applicable_route_exhibits_observed_spin_orbit_shell_closure
          candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_spin_orbit_shell_closure_explanation_exposes_derivation
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralSpinOrbitShellClosureExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_spin_orbit_shell_closure_explanation_entails_ordinary_explanation
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralSpinOrbitShellClosureExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralSpinOrbitShellClosureExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies :
      (context.toStructuralExplanationContext model).satisfies
        model model.selectedSpinOrbitShellClosureConstraint model.regime :=
    satisfies.2.2.2.2
  exact
    context
      |>.applicable_route_realizes_structural_spin_orbit_shell_closure_explanation
        ordinarySatisfies.2.2.2

/-- Ordinary structural explanation entails the selected closure phenomenon. -/
theorem structural_explanation_entails_observed_spin_orbit_shell_closure
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (explanation :
      context.DirectStructuralSpinOrbitShellClosureExplanationAt model) :
    model.SelectedObservedSpinOrbitShellClosurePhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedObservedSpinOrbitShellClosurePhenomenon
        model.regime explanation
  exact obtains.2.2.2

theorem established_closure_exhibits_nonvacuous_spin_orbit_shell_closure
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (established : context.EstablishedSpinOrbitShellClosureAt model) :
    model.NonvacuousSpinOrbitShellClosureAt := by
  rcases established with
    ⟨_selected, valid, independentParticle, centralField, observed,
      coupling, partnersSplit, higherJReordered, multiplicities, filling,
      closures, matchesObservation, explains⟩
  exact
    ⟨valid, independentParticle, centralField, observed, coupling, partnersSplit,
      higherJReordered, multiplicities, filling, closures,
      matchesObservation, explains⟩

theorem established_closure_realizes_mechanistic_explanation
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (established : context.EstablishedSpinOrbitShellClosureAt model) :
    model.DirectMechanisticSpinOrbitExplanationAt :=
  model.nonvacuous_shell_closure_realizes_mechanistic_explanation
    (context.established_closure_exhibits_nonvacuous_spin_orbit_shell_closure
      established)

theorem established_closure_exposes_selected_shell_semantics
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (established : context.EstablishedSpinOrbitShellClosureAt model) :
    context.SelectedSpinOrbitShellClosureSemanticsAt model :=
  established.1

theorem established_closure_exposes_selected_setup
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (established : context.EstablishedSpinOrbitShellClosureAt model) :
    context.SelectedSpinOrbitShellClosureSetupAt model :=
  ⟨established.1, ⟨established.2.1, established.2.2.1,
    established.2.2.2.1⟩⟩

theorem established_closure_exposes_complete_route
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (established : context.EstablishedSpinOrbitShellClosureAt model) :
    context.SpinOrbitShellClosureRouteApplicableAt model := by
  rcases established with
    ⟨selected, valid, independentParticle, centralField, observed,
      coupling, partnersSplit, higherJReordered, multiplicities, filling,
      closures, matchesObservation, explains⟩
  have setup : model.ShellModelSetup :=
    ⟨valid, independentParticle, centralField⟩
  exact
    ⟨selected, setup, observed,
      fun _setup => ⟨coupling, partnersSplit, higherJReordered⟩,
      fun _setup _partnersSplit _higherJReordered =>
        ⟨multiplicities, filling, closures⟩,
      fun _observed _closures => matchesObservation,
      fun _closures _observed _matchesObservation => explains⟩

theorem established_closure_exposes_spin_orbit_outputs
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (established : context.EstablishedSpinOrbitShellClosureAt model) :
    model.spinOrbitCouplingIncludedAt
        model.spinOrbitScheme model.species model.regime ∧
      model.spinOrbitPartnersSplitAt
          model.centralScheme model.spinOrbitScheme model.species
            model.regime ∧
        model.higherJPartnersReorderedIntoPrecedingShellAt
          model.centralScheme model.spinOrbitScheme model.species
          model.regime := by
  rcases established with
    ⟨_selected, _valid, _independentParticle, _centralField, _observed,
      coupling, partnersSplit, higherJReordered, _multiplicities, _filling,
      _closures, _matchesObservation, _explains⟩
  exact ⟨coupling, partnersSplit, higherJReordered⟩

theorem established_closure_exposes_filling_and_comparison
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (established : context.EstablishedSpinOrbitShellClosureAt model) :
    model.splitLevelMultiplicitiesCalculatedAt
        model.spinOrbitScheme model.species model.regime ∧
      model.shellFillingCalculatedAt
          model.spinOrbitScheme model.calculatedClosurePattern
            model.species model.regime ∧
        model.calculatedClosurePatternAt
            model.calculatedClosurePattern model.species model.regime ∧
          model.calculatedPatternMatchesObservedAt
              model.calculatedClosurePattern model.observedClosurePattern
                model.species model.regime ∧
            model.spinOrbitSplittingAccountsForObservedClosuresAt
              model.centralScheme model.spinOrbitScheme
                model.calculatedClosurePattern model.observedClosurePattern
                  model.species model.regime := by
  rcases established with
    ⟨_selected, _valid, _independentParticle, _centralField, _observed,
      _coupling, _partnersSplit, _higherJReordered, multiplicities, filling,
      closures, matchesObservation, explains⟩
  exact ⟨multiplicities, filling, closures, matchesObservation, explains⟩

theorem established_closure_exposes_distinct_pattern_roles
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (established : context.EstablishedSpinOrbitShellClosureAt model) :
    model.calculatedClosurePatternAt
        model.calculatedClosurePattern model.species model.regime ∧
      model.observedEnhancedStabilityPatternAt
          model.observedClosurePattern model.species model.regime ∧
        model.calculatedPatternMatchesObservedAt
          model.calculatedClosurePattern model.observedClosurePattern
            model.species model.regime := by
  rcases established with
    ⟨_selected, _valid, _independentParticle, _centralField, observed,
      _coupling, _partnersSplit, _higherJReordered, _multiplicities, _filling,
      closures, matchesObservation, _explains⟩
  exact ⟨closures, observed, matchesObservation⟩

theorem established_closure_exposes_explanatory_conclusion
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (established : context.EstablishedSpinOrbitShellClosureAt model) :
    model.spinOrbitSplittingAccountsForObservedClosuresAt
      model.centralScheme model.spinOrbitScheme
        model.calculatedClosurePattern model.observedClosurePattern
          model.species model.regime := by
  rcases established with
    ⟨_selected, _valid, _independentParticle, _centralField, _observed,
      _coupling, _partnersSplit, _higherJReordered, _multiplicities, _filling,
      _closures, _matchesObservation, explains⟩
  exact explains

theorem established_closure_realizes_every_shared_claim
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (established : context.EstablishedSpinOrbitShellClosureAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  have route := context.established_closure_exposes_complete_route established
  rcases established with
    ⟨selected, valid, independentParticle, centralField, observed,
      coupling, partnersSplit, higherJReordered, multiplicities, filling,
      closures, matchesObservation, explains⟩
  rcases route with
    ⟨_selected, setup, _observed, spinOrbitCalculation,
      fillingCalculation, empiricalComparison, spinOrbitInterpretation⟩
  cases claim with
  | selectedSpinOrbitShellClosureSemantics => exact selected
  | selectedSpinOrbitShellClosureSetup => exact ⟨selected, setup⟩
  | selectedShellModelSetup => exact setup
  | observedClosurePattern => exact observed
  | spinOrbitCalculation => exact spinOrbitCalculation
  | spinOrbitPartnersSplit => exact partnersSplit
  | higherJPartnersReorderedIntoPrecedingShell => exact higherJReordered
  | fillingCalculation => exact fillingCalculation
  | multiplicitiesCalculated => exact multiplicities
  | shellFillingCalculated => exact filling
  | calculatedClosurePattern => exact closures
  | empiricalComparison => exact empiricalComparison
  | calculatedPatternMatchesObservation => exact matchesObservation
  | spinOrbitInterpretation => exact spinOrbitInterpretation
  | spinOrbitMechanismAccountsForObservedClosures => exact explains
  | routeApplicable =>
      exact
        ⟨selected, setup, observed, spinOrbitCalculation,
          fillingCalculation, empiricalComparison, spinOrbitInterpretation⟩
  | establishedSpinOrbitShellClosure =>
      exact
        ⟨selected, valid, independentParticle, centralField, observed,
          coupling, partnersSplit, higherJReordered, multiplicities,
          filling, closures, matchesObservation, explains⟩

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpinOrbitShellClosureInterpretation
        Theory World Species Scheme Pattern Regime)
    (theory : Theory)
    (world : World)
    (model : SpinOrbitShellClosureModel Species Scheme Pattern Regime)
    (selectedSetup :
      context.SelectedSpinOrbitShellClosureSetupAt model)
    (theoryUses :
      interpretation.theoryUsesShellClosureModel theory model)
    (represents :
      interpretation.shellClosureModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (theoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (worldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_spin_orbit_shell_closure_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpinOrbitShellClosureInterpretation
        Theory World Species Scheme Pattern Regime)
    {theory : Theory}
    {world : World}
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedSpinOrbitShellClosureSetupAt model :=
  grounding.1.1.2.1

theorem established_closure_and_grounding_establish_grounded_closure
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpinOrbitShellClosureInterpretation
        Theory World Species Scheme Pattern Regime)
    {theory : Theory}
    {world : World}
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (established : context.EstablishedSpinOrbitShellClosureAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedSpinOrbitShellClosureAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_closure_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpinOrbitShellClosureInterpretation
        Theory World Species Scheme Pattern Regime)
    {theory : Theory}
    {world : World}
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (grounded :
      context.TheoryModelGroundedSpinOrbitShellClosureAt
        interpretation theory world model) :
    context.SpinOrbitShellClosureRouteApplicableAt model :=
  context.established_closure_exposes_complete_route grounded.1

theorem grounded_closure_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpinOrbitShellClosureInterpretation
        Theory World Species Scheme Pattern Regime)
    {theory : Theory}
    {world : World}
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (grounded :
      context.TheoryModelGroundedSpinOrbitShellClosureAt
        interpretation theory world model) :
    context.SelectedSpinOrbitShellClosureSetupAt model :=
  context.theory_model_grounding_exposes_selected_spin_orbit_shell_closure_setup
    interpretation grounded.2

theorem grounded_closure_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpinOrbitShellClosureInterpretation
        Theory World Species Scheme Pattern Regime)
    {theory : Theory}
    {world : World}
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (grounded :
      context.TheoryModelGroundedSpinOrbitShellClosureAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_closure_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpinOrbitShellClosureInterpretation
        Theory World Species Scheme Pattern Regime)
    {theory : Theory}
    {world : World}
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (grounded :
      context.TheoryModelGroundedSpinOrbitShellClosureAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (theoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (worldAt world model) claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_closure_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

theorem central_field_setup_does_not_supply_spin_orbit_splitting
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (setup : model.ShellModelSetup)
    (notSplit :
      ¬model.spinOrbitPartnersSplitAt
        model.centralScheme model.spinOrbitScheme model.species model.regime) :
    ¬(model.ShellModelSetup →
      model.spinOrbitPartnersSplitAt
        model.centralScheme model.spinOrbitScheme
          model.species model.regime) := by
  intro implication
  exact notSplit (implication setup)

theorem spin_orbit_splitting_does_not_supply_shell_filling
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (split :
      model.spinOrbitPartnersSplitAt
        model.centralScheme model.spinOrbitScheme model.species model.regime)
    (notFilled :
      ¬model.shellFillingCalculatedAt
        model.spinOrbitScheme model.calculatedClosurePattern
          model.species model.regime) :
    ¬(model.spinOrbitPartnersSplitAt
          model.centralScheme model.spinOrbitScheme
            model.species model.regime →
        model.shellFillingCalculatedAt
          model.spinOrbitScheme model.calculatedClosurePattern
            model.species model.regime) := by
  intro implication
  exact notFilled (implication split)

inductive ReorderingSpecies where
  | neutron
  | control
  | excluded
deriving DecidableEq

inductive ReorderingScheme where
  | central
  | split
  | controlCentral
  | controlSplit
deriving DecidableEq

inductive ReorderingPattern where
  | calculated
  | observed
  | controlCalculated
  | controlObserved
deriving DecidableEq

inductive ReorderingRegime where
  | selected
  | control
deriving DecidableEq

def splitWithoutHigherJReordering :
    SpinOrbitShellClosureContext
      ReorderingSpecies ReorderingScheme ReorderingPattern ReorderingRegime
    where
  selectedSpecies := .neutron
  selectedCentralScheme := .central
  selectedSpinOrbitScheme := .split
  selectedCalculatedClosurePattern := .calculated
  selectedObservedClosurePattern := .observed
  selectedRegime := .selected
  validity.validAt
    | .neutron, .selected => True
    | .control, .control => True
    | _, _ => False
  independentParticleShellDescriptionAt
    | .neutron, .selected => True
    | .control, .control => True
    | _, _ => False
  centralFieldLevelSchemeAt
    | .central, .neutron, .selected => True
    | .controlCentral, .control, .control => True
    | _, _, _ => False
  observedEnhancedStabilityPatternAt
    | .observed, .neutron, .selected => True
    | .controlObserved, .control, .control => True
    | _, _, _ => False
  spinOrbitCouplingIncludedAt
    | .split, .neutron, .selected => True
    | .controlSplit, .control, .control => True
    | _, _, _ => False
  spinOrbitPartnersSplitAt
    | .central, .split, .neutron, .selected => True
    | .controlCentral, .controlSplit, .control, .control => True
    | _, _, _, _ => False
  higherJPartnersReorderedIntoPrecedingShellAt
    | .controlCentral, .controlSplit, .control, .control => True
    | _, _, _, _ => False
  splitLevelMultiplicitiesCalculatedAt
    | .split, .neutron, .selected => True
    | .controlSplit, .control, .control => True
    | _, _, _ => False
  shellFillingCalculatedAt
    | .split, .calculated, .neutron, .selected => True
    | .controlSplit, .controlCalculated, .control, .control => True
    | _, _, _, _ => False
  calculatedClosurePatternAt
    | .calculated, .neutron, .selected => True
    | .controlCalculated, .control, .control => True
    | _, _, _ => False
  calculatedPatternMatchesObservedAt
    | .calculated, .observed, .neutron, .selected => True
    | .controlCalculated, .controlObserved, .control, .control => True
    | _, _, _, _ => False
  spinOrbitSplittingAccountsForObservedClosuresAt :=
    fun centralScheme spinOrbitScheme calculatedPattern observedPattern
        species regime =>
      match centralScheme, spinOrbitScheme, calculatedPattern, observedPattern,
          species, regime with
      | .central, .split, .calculated, .observed, .neutron, .selected => True
      | .controlCentral, .controlSplit, .controlCalculated,
          .controlObserved, .control, .control => True
      | _, _, _, _, _, _ => False

def splitWithoutHigherJReorderingModel :
    SpinOrbitShellClosureModel
      ReorderingSpecies ReorderingScheme ReorderingPattern ReorderingRegime :=
  splitWithoutHigherJReordering.selectedModel

def successfulControlReordering :
    SpinOrbitShellClosureContext
      ReorderingSpecies ReorderingScheme ReorderingPattern ReorderingRegime :=
  { splitWithoutHigherJReordering with
    selectedSpecies := .control
    selectedCentralScheme := .controlCentral
    selectedSpinOrbitScheme := .controlSplit
    selectedCalculatedClosurePattern := .controlCalculated
    selectedObservedClosurePattern := .controlObserved
    selectedRegime := .control }

def successfulControlReorderingModel :
    SpinOrbitShellClosureModel
      ReorderingSpecies ReorderingScheme ReorderingPattern ReorderingRegime :=
  successfulControlReordering.selectedModel

/--
Ordinary partner splitting is compatible with the wrong sign or ordering.
Without the higher-`j` partners being lowered into the preceding shell, even
otherwise favorable declarations cannot make the shared route applicable.
-/
theorem partner_splitting_without_correct_high_j_reordering_does_not_apply_route :
    splitWithoutHigherJReorderingModel.spinOrbitPartnersSplitAt
        splitWithoutHigherJReorderingModel.centralScheme
          splitWithoutHigherJReorderingModel.spinOrbitScheme
            splitWithoutHigherJReorderingModel.species
              splitWithoutHigherJReorderingModel.regime ∧
      (¬splitWithoutHigherJReorderingModel.higherJPartnersReorderedIntoPrecedingShellAt
          splitWithoutHigherJReorderingModel.centralScheme
            splitWithoutHigherJReorderingModel.spinOrbitScheme
              splitWithoutHigherJReorderingModel.species
                splitWithoutHigherJReorderingModel.regime) ∧
        (¬splitWithoutHigherJReordering.SpinOrbitShellClosureRouteApplicableAt
            splitWithoutHigherJReorderingModel) := by
  refine ⟨trivial, ?_, ?_⟩
  · simp [splitWithoutHigherJReorderingModel,
      splitWithoutHigherJReordering, selectedModel, modelAt]
  · intro applicable
    have reordered :=
      (applicable.2.2.2.1 applicable.2.1).2.2
    exact reordered

theorem shell_reordering_distinguishes_species_schemes_patterns_and_control_routes :
    splitWithoutHigherJReorderingModel.centralScheme ≠
        splitWithoutHigherJReorderingModel.spinOrbitScheme ∧
      splitWithoutHigherJReorderingModel.calculatedClosurePattern ≠
          splitWithoutHigherJReorderingModel.observedClosurePattern ∧
        splitWithoutHigherJReorderingModel.spinOrbitPartnersSplitAt
            .central .split .neutron .selected ∧
          ¬splitWithoutHigherJReorderingModel.higherJPartnersReorderedIntoPrecedingShellAt
                .central .split .neutron .selected ∧
            splitWithoutHigherJReorderingModel.higherJPartnersReorderedIntoPrecedingShellAt
                  .controlCentral .controlSplit .control .control ∧
              successfulControlReordering.EstablishedSpinOrbitShellClosureAt
                    successfulControlReorderingModel ∧
                successfulControlReorderingModel.centralScheme ≠
                  successfulControlReorderingModel.spinOrbitScheme := by
  simp [splitWithoutHigherJReorderingModel,
    splitWithoutHigherJReordering, successfulControlReordering,
    successfulControlReorderingModel,
    SpinOrbitShellClosureContext.EstablishedSpinOrbitShellClosureAt,
    SpinOrbitShellClosureContext.SelectedSpinOrbitShellClosureSemanticsAt,
    selectedModel, modelAt]

theorem calculated_closures_need_not_match_observed_magic_numbers
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (calculated :
      model.calculatedClosurePatternAt
        model.calculatedClosurePattern model.species model.regime)
    (observed :
      model.observedEnhancedStabilityPatternAt
        model.observedClosurePattern model.species model.regime)
    (notMatched :
      ¬model.calculatedPatternMatchesObservedAt
        model.calculatedClosurePattern model.observedClosurePattern
          model.species model.regime) :
    ¬(model.calculatedClosurePatternAt
          model.calculatedClosurePattern model.species model.regime ∧
        model.observedEnhancedStabilityPatternAt
          model.observedClosurePattern model.species model.regime →
      model.calculatedPatternMatchesObservedAt
        model.calculatedClosurePattern model.observedClosurePattern
          model.species model.regime) := by
  intro implication
  exact notMatched (implication ⟨calculated, observed⟩)

theorem empirical_match_does_not_supply_spin_orbit_explanation
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (matched :
      model.calculatedPatternMatchesObservedAt
        model.calculatedClosurePattern model.observedClosurePattern
          model.species model.regime)
    (notExplained :
      ¬model.spinOrbitSplittingAccountsForObservedClosuresAt
        model.centralScheme model.spinOrbitScheme
          model.calculatedClosurePattern model.observedClosurePattern
            model.species model.regime) :
    ¬(model.calculatedPatternMatchesObservedAt
          model.calculatedClosurePattern model.observedClosurePattern
            model.species model.regime →
        model.spinOrbitSplittingAccountsForObservedClosuresAt
          model.centralScheme model.spinOrbitScheme
            model.calculatedClosurePattern model.observedClosurePattern
              model.species model.regime) := by
  intro implication
  exact notExplained (implication matched)

/--
A complete shell calculation and successful empirical comparison do not by
themselves realize a mechanistic explanation. The separate physical-account
bridge remains false in this finite model.
-/
def empiricalPredictionWithoutMechanisticAccount :
    SpinOrbitShellClosureModel Unit Unit Unit Unit where
  species := ()
  centralScheme := ()
  spinOrbitScheme := ()
  calculatedClosurePattern := ()
  observedClosurePattern := ()
  regime := ()
  validAt := fun _ _ => True
  independentParticleShellDescriptionAt := fun _ _ => True
  centralFieldLevelSchemeAt := fun _ _ _ => True
  observedEnhancedStabilityPatternAt := fun _ _ _ => True
  spinOrbitCouplingIncludedAt := fun _ _ _ => True
  spinOrbitPartnersSplitAt := fun _ _ _ _ => True
  higherJPartnersReorderedIntoPrecedingShellAt := fun _ _ _ _ => True
  splitLevelMultiplicitiesCalculatedAt := fun _ _ _ => True
  shellFillingCalculatedAt := fun _ _ _ _ => True
  calculatedClosurePatternAt := fun _ _ _ => True
  calculatedPatternMatchesObservedAt := fun _ _ _ _ => True
  spinOrbitSplittingAccountsForObservedClosuresAt :=
    fun _ _ _ _ _ _ => False

theorem empirical_prediction_without_mechanistic_account_does_not_realize_mechanistic_explanation :
    (empiricalPredictionWithoutMechanisticAccount
        |>.toMechanisticExplanationContext
        |>.predictsPhenomenon () ()) ∧
      ¬(empiricalPredictionWithoutMechanisticAccount
        |>.DirectMechanisticSpinOrbitExplanationAt) := by
  constructor
  · exact ⟨rfl, rfl, trivial, trivial, trivial⟩
  · intro explanation
    obtain
      ⟨⟨_component, _activity, _organization, _componentIn, _activityOf,
          _organizedAs, produces⟩, _prediction⟩ := explanation
    exact produces.2.2.2

/-! The numerical potential scales below are finite countermodel witnesses,
not potential parameters or measured energies asserted by either source. -/

structure ReducedNuclearInteraction where
  centralPotentialDepthValue : Real
  radiusScaleValue : Real
  surfaceProfileExponent : Nat
  spinOrbitStrengthValue : Real
  markedOrbitalAngularMomentum : Nat
  markedTwiceJ : Nat
  markedStateCount : Nat
  calculatedHigherClosures : List Nat

def hasAdmissibleNuclearInteraction
    (interaction : ReducedNuclearInteraction) : Prop :=
  0 < interaction.centralPotentialDepthValue ∧
    0 < interaction.radiusScaleValue ∧
      0 < interaction.surfaceProfileExponent ∧
        0 < interaction.spinOrbitStrengthValue ∧
          SpinHalfOrbitalPartnerRule interaction.markedTwiceJ
            interaction.markedOrbitalAngularMomentum ∧
            interaction.markedStateCount = interaction.markedTwiceJ + 1

def squareWellLikeNuclearInteraction : ReducedNuclearInteraction where
  centralPotentialDepthValue := 1
  radiusScaleValue := 1
  surfaceProfileExponent := 10
  spinOrbitStrengthValue := 1
  markedOrbitalAngularMomentum := 3
  markedTwiceJ := 7
  markedStateCount := 8
  calculatedHigherClosures := [28, 50, 82, 126]

def anharmonicOscillatorLikeNuclearInteraction :
    ReducedNuclearInteraction where
  centralPotentialDepthValue := 2
  radiusScaleValue := 1
  surfaceProfileExponent := 2
  spinOrbitStrengthValue := 1
  markedOrbitalAngularMomentum := 3
  markedTwiceJ := 7
  markedStateCount := 8
  calculatedHigherClosures := [28, 50, 82, 126]

def observedHigherClosurePattern : List Nat :=
  [28, 50, 82, 126]

def calculatedHigherClosurePattern
    (interaction : ReducedNuclearInteraction) : List Nat :=
  interaction.calculatedHigherClosures

def interactionMatchesObservedClosures
    (interaction : ReducedNuclearInteraction) : Prop :=
  hasAdmissibleNuclearInteraction interaction ∧
    calculatedHigherClosurePattern interaction = observedHigherClosurePattern

def closurePatternDeterminesInteraction : Prop :=
  ∀ first second,
    interactionMatchesObservedClosures first →
      interactionMatchesObservedClosures second → first = second

/--
Two admissible, physically distinct finite interaction readouts reproduce
the common higher-closure data. Their depth and radial profiles differ even
though both retain the same checked `f7/2` spin-orbit state count.
-/
theorem physically_distinct_interactions_realize_the_shared_higher_closures :
    interactionMatchesObservedClosures squareWellLikeNuclearInteraction ∧
      interactionMatchesObservedClosures
          anharmonicOscillatorLikeNuclearInteraction ∧
        squareWellLikeNuclearInteraction.centralPotentialDepthValue ≠
            anharmonicOscillatorLikeNuclearInteraction.centralPotentialDepthValue ∧
          squareWellLikeNuclearInteraction.surfaceProfileExponent ≠
            anharmonicOscillatorLikeNuclearInteraction.surfaceProfileExponent := by
  norm_num [interactionMatchesObservedClosures,
    hasAdmissibleNuclearInteraction, calculatedHigherClosurePattern,
    observedHigherClosurePattern, squareWellLikeNuclearInteraction,
    anharmonicOscillatorLikeNuclearInteraction, SpinHalfOrbitalPartnerRule]

/--
Agreement with the common four measured higher closures does not identify a
unique potential: two admissible interactions retain different physical
depths and radial profiles while realizing the same closure data.
-/
theorem empirical_match_does_not_determine_the_detailed_nuclear_interaction :
    (interactionMatchesObservedClosures squareWellLikeNuclearInteraction ∧
      interactionMatchesObservedClosures
        anharmonicOscillatorLikeNuclearInteraction) ∧
      ¬closurePatternDeterminesInteraction := by
  obtain ⟨squareMatch, oscillatorMatch, differentDepth, _differentProfile⟩ :=
    physically_distinct_interactions_realize_the_shared_higher_closures
  refine ⟨⟨squareMatch, oscillatorMatch⟩, ?_⟩
  intro determines
  have identified :=
    determines squareWellLikeNuclearInteraction
      anharmonicOscillatorLikeNuclearInteraction squareMatch oscillatorMatch
  exact differentDepth
    (congrArg ReducedNuclearInteraction.centralPotentialDepthValue identified)

def vacuousShellCalculations :
    SpinOrbitShellClosureContext Unit Unit Unit Unit where
  selectedSpecies := ()
  selectedCentralScheme := ()
  selectedSpinOrbitScheme := ()
  selectedCalculatedClosurePattern := ()
  selectedObservedClosurePattern := ()
  selectedRegime := ()
  validity.validAt := fun _ _ => False
  independentParticleShellDescriptionAt := fun _ _ => True
  centralFieldLevelSchemeAt := fun _ _ _ => True
  observedEnhancedStabilityPatternAt := fun _ _ _ => False
  spinOrbitCouplingIncludedAt := fun _ _ _ => False
  spinOrbitPartnersSplitAt := fun _ _ _ _ => False
  higherJPartnersReorderedIntoPrecedingShellAt := fun _ _ _ _ => False
  splitLevelMultiplicitiesCalculatedAt := fun _ _ _ => False
  shellFillingCalculatedAt := fun _ _ _ _ => False
  calculatedClosurePatternAt := fun _ _ _ => False
  calculatedPatternMatchesObservedAt := fun _ _ _ _ => False
  spinOrbitSplittingAccountsForObservedClosuresAt :=
    fun _ _ _ _ _ _ => False

def vacuousShellCalculationModel :
    SpinOrbitShellClosureModel Unit Unit Unit Unit :=
  vacuousShellCalculations.selectedModel

theorem
    implication_valued_shell_calculations_without_setup_do_not_exhibit_nonvacuous_spin_orbit_shell_closure :
    vacuousShellCalculationModel.SpinOrbitCalculation ∧
      vacuousShellCalculationModel.FillingCalculation ∧
        vacuousShellCalculationModel.EmpiricalComparison ∧
          vacuousShellCalculationModel.SpinOrbitInterpretation ∧
            ¬vacuousShellCalculationModel.NonvacuousSpinOrbitShellClosureAt := by
  simp [SpinOrbitShellClosureModel.SpinOrbitCalculation,
    SpinOrbitShellClosureModel.FillingCalculation,
    SpinOrbitShellClosureModel.EmpiricalComparison,
    SpinOrbitShellClosureModel.SpinOrbitInterpretation,
    SpinOrbitShellClosureModel.ShellModelSetup,
    SpinOrbitShellClosureModel.NonvacuousSpinOrbitShellClosureAt,
    vacuousShellCalculationModel, vacuousShellCalculations, selectedModel,
    modelAt]

theorem completed_closure_route_does_not_supply_theory_model_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SpinOrbitShellClosureInterpretation
        Theory World Species Scheme Pattern Regime)
    {theory : Theory}
    {world : World}
    {model : SpinOrbitShellClosureModel Species Scheme Pattern Regime}
    (established : context.EstablishedSpinOrbitShellClosureAt model)
    (notGrounded :
      ¬context.TheoryModelGroundingAt
        interpretation theory world model) :
    ¬(context.EstablishedSpinOrbitShellClosureAt model →
        context.TheoryModelGroundingAt
          interpretation theory world model) := by
  intro implication
  exact notGrounded (implication established)

def claimsDeclaredWithoutShellModel :
    SpinOrbitShellClosureContext Unit Unit Unit Unit where
  selectedSpecies := ()
  selectedCentralScheme := ()
  selectedSpinOrbitScheme := ()
  selectedCalculatedClosurePattern := ()
  selectedObservedClosurePattern := ()
  selectedRegime := ()
  validity.validAt := fun _ _ => True
  independentParticleShellDescriptionAt := fun _ _ => False
  centralFieldLevelSchemeAt := fun _ _ _ => True
  observedEnhancedStabilityPatternAt := fun _ _ _ => True
  spinOrbitCouplingIncludedAt := fun _ _ _ => True
  spinOrbitPartnersSplitAt := fun _ _ _ _ => True
  higherJPartnersReorderedIntoPrecedingShellAt := fun _ _ _ _ => True
  splitLevelMultiplicitiesCalculatedAt := fun _ _ _ => True
  shellFillingCalculatedAt := fun _ _ _ _ => True
  calculatedClosurePatternAt := fun _ _ _ => True
  calculatedPatternMatchesObservedAt := fun _ _ _ _ => True
  spinOrbitSplittingAccountsForObservedClosuresAt :=
    fun _ _ _ _ _ _ => True

def allShellClosureClaimsDeclaredTrue :
    SpinOrbitShellClosureInterpretation
      Unit Unit Unit Unit Unit Unit where
  theoryUsesShellClosureModel := fun _ _ => True
  shellClosureModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def setupWithoutSpinOrbitCalculation :
    SpinOrbitShellClosureContext Unit Unit Unit Unit where
  selectedSpecies := ()
  selectedCentralScheme := ()
  selectedSpinOrbitScheme := ()
  selectedCalculatedClosurePattern := ()
  selectedObservedClosurePattern := ()
  selectedRegime := ()
  validity.validAt := fun _ _ => True
  independentParticleShellDescriptionAt := fun _ _ => True
  centralFieldLevelSchemeAt := fun _ _ _ => True
  observedEnhancedStabilityPatternAt := fun _ _ _ => True
  spinOrbitCouplingIncludedAt := fun _ _ _ => False
  spinOrbitPartnersSplitAt := fun _ _ _ _ => True
  higherJPartnersReorderedIntoPrecedingShellAt := fun _ _ _ _ => True
  splitLevelMultiplicitiesCalculatedAt := fun _ _ _ => True
  shellFillingCalculatedAt := fun _ _ _ _ => True
  calculatedClosurePatternAt := fun _ _ _ => True
  calculatedPatternMatchesObservedAt := fun _ _ _ _ => True
  spinOrbitSplittingAccountsForObservedClosuresAt :=
    fun _ _ _ _ _ _ => True

def setupWithoutSpinOrbitCalculationModel :
    SpinOrbitShellClosureModel Unit Unit Unit Unit :=
  setupWithoutSpinOrbitCalculation.selectedModel

def declaredClaimsGroundingWithoutSpinOrbitRoute :
    setupWithoutSpinOrbitCalculation.TheoryModelGroundingAt
      allShellClosureClaimsDeclaredTrue () ()
        setupWithoutSpinOrbitCalculationModel := by
  apply
    setupWithoutSpinOrbitCalculation.theory_model_inputs_establish_grounding
      allShellClosureClaimsDeclaredTrue () ()
        setupWithoutSpinOrbitCalculationModel
  · exact ⟨rfl, trivial, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_shell_closure_route :
    setupWithoutSpinOrbitCalculation.TheoryModelGroundingAt
        allShellClosureClaimsDeclaredTrue () ()
          setupWithoutSpinOrbitCalculationModel ∧
      ¬setupWithoutSpinOrbitCalculation.SpinOrbitShellClosureRouteApplicableAt
        setupWithoutSpinOrbitCalculationModel := by
  refine ⟨declaredClaimsGroundingWithoutSpinOrbitRoute, ?_⟩
  intro applicable
  exact (applicable.2.2.2.1 ⟨trivial, trivial, trivial⟩).1

theorem selected_shell_setup_can_ground_without_spin_orbit_output :
    setupWithoutSpinOrbitCalculation.TheoryModelGroundingAt
        allShellClosureClaimsDeclaredTrue () ()
          setupWithoutSpinOrbitCalculationModel ∧
      setupWithoutSpinOrbitCalculation.SelectedSpinOrbitShellClosureSetupAt
          setupWithoutSpinOrbitCalculationModel ∧
        ¬setupWithoutSpinOrbitCalculationModel.NonvacuousSpinOrbitShellClosureAt ∧
          ¬setupWithoutSpinOrbitCalculation.EstablishedSpinOrbitShellClosureAt
            setupWithoutSpinOrbitCalculationModel := by
  have selectedSetup :
      setupWithoutSpinOrbitCalculation.SelectedSpinOrbitShellClosureSetupAt
        setupWithoutSpinOrbitCalculationModel :=
    ⟨rfl, trivial, trivial, trivial⟩
  have noOutput :
      ¬setupWithoutSpinOrbitCalculationModel.NonvacuousSpinOrbitShellClosureAt := by
    intro output
    exact output.2.2.2.2.1
  refine
    ⟨declaredClaimsGroundingWithoutSpinOrbitRoute, selectedSetup, noOutput, ?_⟩
  intro established
  exact noOutput
    (setupWithoutSpinOrbitCalculation
      |>.established_closure_exhibits_nonvacuous_spin_orbit_shell_closure
        established)

def claimsDeclaredWithoutShellModelModel :
    SpinOrbitShellClosureModel Unit Unit Unit Unit :=
  claimsDeclaredWithoutShellModel.selectedModel

theorem spin_orbit_outputs_without_selected_setup_cannot_ground :
    claimsDeclaredWithoutShellModelModel.observedEnhancedStabilityPatternAt
        claimsDeclaredWithoutShellModelModel.observedClosurePattern
          claimsDeclaredWithoutShellModelModel.species
            claimsDeclaredWithoutShellModelModel.regime ∧
      claimsDeclaredWithoutShellModelModel.spinOrbitCouplingIncludedAt
          claimsDeclaredWithoutShellModelModel.spinOrbitScheme
            claimsDeclaredWithoutShellModelModel.species
              claimsDeclaredWithoutShellModelModel.regime ∧
        claimsDeclaredWithoutShellModelModel.spinOrbitPartnersSplitAt
            claimsDeclaredWithoutShellModelModel.centralScheme
              claimsDeclaredWithoutShellModelModel.spinOrbitScheme
                claimsDeclaredWithoutShellModelModel.species
                  claimsDeclaredWithoutShellModelModel.regime ∧
          claimsDeclaredWithoutShellModelModel.higherJPartnersReorderedIntoPrecedingShellAt
                claimsDeclaredWithoutShellModelModel.centralScheme
                  claimsDeclaredWithoutShellModelModel.spinOrbitScheme
                    claimsDeclaredWithoutShellModelModel.species
                      claimsDeclaredWithoutShellModelModel.regime ∧
            claimsDeclaredWithoutShellModelModel.splitLevelMultiplicitiesCalculatedAt
                  claimsDeclaredWithoutShellModelModel.spinOrbitScheme
                    claimsDeclaredWithoutShellModelModel.species
                      claimsDeclaredWithoutShellModelModel.regime ∧
              claimsDeclaredWithoutShellModelModel.shellFillingCalculatedAt
                  claimsDeclaredWithoutShellModelModel.spinOrbitScheme
                    claimsDeclaredWithoutShellModelModel.calculatedClosurePattern
                      claimsDeclaredWithoutShellModelModel.species
                        claimsDeclaredWithoutShellModelModel.regime ∧
                claimsDeclaredWithoutShellModelModel.calculatedClosurePatternAt
                    claimsDeclaredWithoutShellModelModel.calculatedClosurePattern
                      claimsDeclaredWithoutShellModelModel.species
                        claimsDeclaredWithoutShellModelModel.regime ∧
                  claimsDeclaredWithoutShellModelModel.calculatedPatternMatchesObservedAt
                        claimsDeclaredWithoutShellModelModel.calculatedClosurePattern
                          claimsDeclaredWithoutShellModelModel.observedClosurePattern
                            claimsDeclaredWithoutShellModelModel.species
                              claimsDeclaredWithoutShellModelModel.regime ∧
                    claimsDeclaredWithoutShellModelModel.spinOrbitSplittingAccountsForObservedClosuresAt
                          claimsDeclaredWithoutShellModelModel.centralScheme
                            claimsDeclaredWithoutShellModelModel.spinOrbitScheme
                              claimsDeclaredWithoutShellModelModel.calculatedClosurePattern
                                claimsDeclaredWithoutShellModelModel.observedClosurePattern
                                  claimsDeclaredWithoutShellModelModel.species
                                    claimsDeclaredWithoutShellModelModel.regime ∧
                      ¬claimsDeclaredWithoutShellModel.SelectedSpinOrbitShellClosureSetupAt
                            claimsDeclaredWithoutShellModelModel ∧
                        ¬claimsDeclaredWithoutShellModel.TheoryModelGroundingAt
                          allShellClosureClaimsDeclaredTrue () ()
                            claimsDeclaredWithoutShellModelModel := by
  have noSetup :
      ¬claimsDeclaredWithoutShellModel.SelectedSpinOrbitShellClosureSetupAt
          claimsDeclaredWithoutShellModelModel := by
    intro selectedSetup
    exact selectedSetup.2.2.1
  refine
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, noSetup, ?_⟩
  intro grounding
  exact noSetup
    (claimsDeclaredWithoutShellModel
      |>.theory_model_grounding_exposes_selected_spin_orbit_shell_closure_setup
        allShellClosureClaimsDeclaredTrue grounding)

theorem all_theory_and_world_shell_closure_claims_do_not_reconstruct_route :
    let context := claimsDeclaredWithoutShellModel
    let interpretation := allShellClosureClaimsDeclaredTrue
    let model := context.selectedModel
    let theory := theoryAt () model
    let world := worldAt () model
    (∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          theory claim () ∧
      (context.toTheoryModelContext interpretation).trueIn
          world claim ()) ∧
      ¬context.EstablishedSpinOrbitShellClosureAt model := by
  dsimp [claimsDeclaredWithoutShellModel, allShellClosureClaimsDeclaredTrue,
    modelAt, SpinOrbitShellClosureModel.ShellModelSetup,
    SpinOrbitShellClosureModel.TechnicalRouteApplicable]
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro established
    exact established.2.2.1

/--
A finite witness of the Mayer--Haxel-Jensen-Suess shared route.  The selected
pre-spin-orbit and spin-orbit schemes are distinct, as are the calculated and
observed closure patterns.  Every relation holds exactly on the selected
physical tuple used by the route.
-/
def selectedSemanticsContext :
    SpinOrbitShellClosureContext Bool Bool Bool Bool where
  selectedSpecies := false
  selectedCentralScheme := false
  selectedSpinOrbitScheme := true
  selectedCalculatedClosurePattern := false
  selectedObservedClosurePattern := true
  selectedRegime := false
  validity.validAt := fun species regime =>
    species = false ∧ regime = false
  independentParticleShellDescriptionAt := fun species regime =>
    species = false ∧ regime = false
  centralFieldLevelSchemeAt := fun scheme species regime =>
    scheme = false ∧ species = false ∧ regime = false
  observedEnhancedStabilityPatternAt := fun pattern species regime =>
    pattern = true ∧ species = false ∧ regime = false
  spinOrbitCouplingIncludedAt := fun scheme species regime =>
    scheme = true ∧ species = false ∧ regime = false
  spinOrbitPartnersSplitAt := fun central split species regime =>
    central = false ∧ split = true ∧ species = false ∧ regime = false
  higherJPartnersReorderedIntoPrecedingShellAt :=
    fun central split species regime =>
      central = false ∧ split = true ∧ species = false ∧ regime = false
  splitLevelMultiplicitiesCalculatedAt := fun scheme species regime =>
    scheme = true ∧ species = false ∧ regime = false
  shellFillingCalculatedAt := fun scheme pattern species regime =>
    scheme = true ∧ pattern = false ∧ species = false ∧ regime = false
  calculatedClosurePatternAt := fun pattern species regime =>
    pattern = false ∧ species = false ∧ regime = false
  calculatedPatternMatchesObservedAt :=
    fun calculated observed species regime =>
      calculated = false ∧ observed = true ∧ species = false ∧ regime = false
  spinOrbitSplittingAccountsForObservedClosuresAt :=
    fun central split calculated observed species regime =>
      central = false ∧ split = true ∧ calculated = false ∧
        observed = true ∧ species = false ∧ regime = false

def selectedSemanticsModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedSpeciesModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with species := true }

def changedCentralSchemeModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with centralScheme := true }

def changedSpinOrbitSchemeModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with spinOrbitScheme := false }

def changedCalculatedPatternModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with calculatedClosurePattern := true }

def changedObservedPatternModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with observedClosurePattern := false }

def changedRegimeModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedValidityModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with validAt := fun _ _ => False }

def changedIndependentParticleModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      independentParticleShellDescriptionAt := fun _ _ => False }

def changedCentralFieldModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      centralFieldLevelSchemeAt := fun _ _ _ => False }

def changedObservedStabilityModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      observedEnhancedStabilityPatternAt := fun _ _ _ => False }

def changedSpinOrbitCouplingModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      spinOrbitCouplingIncludedAt := fun _ _ _ => False }

def changedPartnerSplittingModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      spinOrbitPartnersSplitAt := fun _ _ _ _ => False }

def changedHigherJReorderingModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      higherJPartnersReorderedIntoPrecedingShellAt :=
        fun _ _ _ _ => False }

def changedMultiplicityModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      splitLevelMultiplicitiesCalculatedAt := fun _ _ _ => False }

def changedFillingModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      shellFillingCalculatedAt := fun _ _ _ _ => False }

def changedCalculatedClosureModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      calculatedClosurePatternAt := fun _ _ _ => False }

def changedEmpiricalMatchModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      calculatedPatternMatchesObservedAt := fun _ _ _ _ => False }

def changedExplanationModel :
    SpinOrbitShellClosureModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      spinOrbitSplittingAccountsForObservedClosuresAt :=
        fun _ _ _ _ _ _ => False }

theorem selected_semantics_model_has_nonvacuous_spin_orbit_shell_closure :
    selectedSemanticsContext.EstablishedSpinOrbitShellClosureAt
        selectedSemanticsModel ∧
      selectedSemanticsModel.centralScheme ≠
        selectedSemanticsModel.spinOrbitScheme ∧
      selectedSemanticsModel.calculatedClosurePattern ≠
        selectedSemanticsModel.observedClosurePattern := by
  simp [SpinOrbitShellClosureContext.EstablishedSpinOrbitShellClosureAt,
    SpinOrbitShellClosureContext.SelectedSpinOrbitShellClosureSemanticsAt,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem
    selected_semantics_model_exhibits_nonvacuous_spin_orbit_shell_closure :
    selectedSemanticsModel.NonvacuousSpinOrbitShellClosureAt := by
  simp [SpinOrbitShellClosureModel.NonvacuousSpinOrbitShellClosureAt,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem all_six_selected_shell_indices_are_semantically_active :
    selectedSemanticsContext.SpinOrbitShellClosureRouteApplicableAt
        selectedSemanticsModel ∧
      (¬changedSpeciesModel.ShellModelSetup) ∧
      (¬changedCentralSchemeModel.ShellModelSetup) ∧
      (¬changedSpinOrbitSchemeModel.SpinOrbitCalculation) ∧
      (¬changedCalculatedPatternModel.FillingCalculation) ∧
      (¬changedObservedPatternModel.observedEnhancedStabilityPatternAt
        changedObservedPatternModel.observedClosurePattern
          changedObservedPatternModel.species changedObservedPatternModel.regime) ∧
      ¬changedRegimeModel.ShellModelSetup := by
  simp [SpinOrbitShellClosureContext.SpinOrbitShellClosureRouteApplicableAt,
    SpinOrbitShellClosureContext.SelectedSpinOrbitShellClosureSemanticsAt,
    SpinOrbitShellClosureModel.TechnicalRouteApplicable,
    SpinOrbitShellClosureModel.ShellModelSetup,
    SpinOrbitShellClosureModel.SpinOrbitCalculation,
    SpinOrbitShellClosureModel.FillingCalculation,
    SpinOrbitShellClosureModel.EmpiricalComparison,
    SpinOrbitShellClosureModel.SpinOrbitInterpretation,
    changedSpeciesModel, changedCentralSchemeModel,
    changedSpinOrbitSchemeModel, changedCalculatedPatternModel,
    changedObservedPatternModel, changedRegimeModel,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

/--
The complete selected shell-closure result and ordinary explanation do not
reconstruct a missing paper-local source derivation. Thus reusable route
logic does not manufacture Mayer or Haxel-Jensen-Suess provenance.
-/
theorem
    complete_shell_closure_outputs_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    selectedSemanticsContext.EstablishedSpinOrbitShellClosureAt
        selectedSemanticsModel ∧
      selectedSemanticsContext.DirectStructuralSpinOrbitShellClosureExplanationAt
        selectedSemanticsModel ∧
        ¬(selectedSemanticsContext
          |>.DirectSourceStructuralSpinOrbitShellClosureExplanationAt
            selectedSemanticsModel () (fun _ : Unit => False)) := by
  have established :
      selectedSemanticsContext.EstablishedSpinOrbitShellClosureAt
        selectedSemanticsModel :=
    selected_semantics_model_has_nonvacuous_spin_orbit_shell_closure.1
  have route :
      selectedSemanticsContext.SpinOrbitShellClosureRouteApplicableAt
        selectedSemanticsModel :=
    all_six_selected_shell_indices_are_semantically_active.1
  have ordinary :
      selectedSemanticsContext.DirectStructuralSpinOrbitShellClosureExplanationAt
        selectedSemanticsModel :=
    selectedSemanticsContext
      |>.applicable_route_realizes_structural_spin_orbit_shell_closure_explanation
        route
  have noSourceExplanation :
      ¬(selectedSemanticsContext
        |>.DirectSourceStructuralSpinOrbitShellClosureExplanationAt
          selectedSemanticsModel () (fun _ : Unit => False)) := by
    intro explanation
    exact
      selectedSemanticsContext
        |>.source_structural_spin_orbit_shell_closure_explanation_exposes_derivation
          explanation
  exact ⟨established, ordinary, noSourceExplanation⟩

theorem all_twelve_shell_relations_change_route_used_semantics :
    selectedSemanticsContext.SpinOrbitShellClosureRouteApplicableAt
        selectedSemanticsModel ∧
      (¬changedValidityModel.ShellModelSetup) ∧
      (¬changedIndependentParticleModel.ShellModelSetup) ∧
      (¬changedCentralFieldModel.ShellModelSetup) ∧
      (¬changedObservedStabilityModel.observedEnhancedStabilityPatternAt
        changedObservedStabilityModel.observedClosurePattern
          changedObservedStabilityModel.species
            changedObservedStabilityModel.regime) ∧
      (¬changedSpinOrbitCouplingModel.SpinOrbitCalculation) ∧
      (¬changedPartnerSplittingModel.SpinOrbitCalculation) ∧
      (¬changedHigherJReorderingModel.SpinOrbitCalculation) ∧
      (¬changedMultiplicityModel.FillingCalculation) ∧
      (¬changedFillingModel.FillingCalculation) ∧
      (¬changedCalculatedClosureModel.FillingCalculation) ∧
      (¬changedEmpiricalMatchModel.EmpiricalComparison) ∧
      ¬changedExplanationModel.SpinOrbitInterpretation := by
  simp [SpinOrbitShellClosureContext.SpinOrbitShellClosureRouteApplicableAt,
    SpinOrbitShellClosureContext.SelectedSpinOrbitShellClosureSemanticsAt,
    SpinOrbitShellClosureModel.TechnicalRouteApplicable,
    SpinOrbitShellClosureModel.ShellModelSetup,
    SpinOrbitShellClosureModel.SpinOrbitCalculation,
    SpinOrbitShellClosureModel.FillingCalculation,
    SpinOrbitShellClosureModel.EmpiricalComparison,
    SpinOrbitShellClosureModel.SpinOrbitInterpretation,
    changedValidityModel, changedIndependentParticleModel,
    changedCentralFieldModel, changedObservedStabilityModel,
    changedSpinOrbitCouplingModel, changedPartnerSplittingModel,
    changedHigherJReorderingModel, changedMultiplicityModel,
    changedFillingModel, changedCalculatedClosureModel,
    changedEmpiricalMatchModel, changedExplanationModel,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem
    all_six_selected_shell_indices_directly_change_nonvacuous_spin_orbit_shell_closure :
    selectedSemanticsModel.NonvacuousSpinOrbitShellClosureAt ∧
      (¬changedSpeciesModel.NonvacuousSpinOrbitShellClosureAt) ∧
      (¬changedCentralSchemeModel.NonvacuousSpinOrbitShellClosureAt) ∧
      (¬changedSpinOrbitSchemeModel.NonvacuousSpinOrbitShellClosureAt) ∧
      (¬changedCalculatedPatternModel.NonvacuousSpinOrbitShellClosureAt) ∧
      (¬changedObservedPatternModel.NonvacuousSpinOrbitShellClosureAt) ∧
      ¬changedRegimeModel.NonvacuousSpinOrbitShellClosureAt := by
  simp [SpinOrbitShellClosureModel.NonvacuousSpinOrbitShellClosureAt,
    changedSpeciesModel, changedCentralSchemeModel,
    changedSpinOrbitSchemeModel, changedCalculatedPatternModel,
    changedObservedPatternModel, changedRegimeModel,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem
    all_twelve_shell_relations_directly_change_nonvacuous_spin_orbit_shell_closure :
    selectedSemanticsModel.NonvacuousSpinOrbitShellClosureAt ∧
      (¬changedValidityModel.NonvacuousSpinOrbitShellClosureAt) ∧
      (¬changedIndependentParticleModel.NonvacuousSpinOrbitShellClosureAt) ∧
      (¬changedCentralFieldModel.NonvacuousSpinOrbitShellClosureAt) ∧
      (¬changedObservedStabilityModel.NonvacuousSpinOrbitShellClosureAt) ∧
      (¬changedSpinOrbitCouplingModel.NonvacuousSpinOrbitShellClosureAt) ∧
      (¬changedPartnerSplittingModel.NonvacuousSpinOrbitShellClosureAt) ∧
      (¬changedHigherJReorderingModel.NonvacuousSpinOrbitShellClosureAt) ∧
      (¬changedMultiplicityModel.NonvacuousSpinOrbitShellClosureAt) ∧
      (¬changedFillingModel.NonvacuousSpinOrbitShellClosureAt) ∧
      (¬changedCalculatedClosureModel.NonvacuousSpinOrbitShellClosureAt) ∧
      (¬changedEmpiricalMatchModel.NonvacuousSpinOrbitShellClosureAt) ∧
      ¬changedExplanationModel.NonvacuousSpinOrbitShellClosureAt := by
  simp [SpinOrbitShellClosureModel.NonvacuousSpinOrbitShellClosureAt,
    changedValidityModel, changedIndependentParticleModel,
    changedCentralFieldModel, changedObservedStabilityModel,
    changedSpinOrbitCouplingModel, changedPartnerSplittingModel,
    changedHigherJReorderingModel, changedMultiplicityModel,
    changedFillingModel, changedCalculatedClosureModel,
    changedEmpiricalMatchModel, changedExplanationModel,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem all_six_selected_shell_indices_are_observable :
    selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedSpeciesModel) ∧
      (¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedCentralSchemeModel) ∧
      (¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedSpinOrbitSchemeModel) ∧
      (¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedCalculatedPatternModel) ∧
      (¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedObservedPatternModel) ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.species) equal
    simp [changedSpeciesModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.centralScheme) equal
    simp [changedCentralSchemeModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.spinOrbitScheme) equal
    simp [changedSpinOrbitSchemeModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.calculatedClosurePattern) equal
    simp [changedCalculatedPatternModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.observedClosurePattern) equal
    simp [changedObservedPatternModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed

theorem selected_shell_relations_are_not_semantically_inert :
    ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedValidityModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedIndependentParticleModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedCentralFieldModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedObservedStabilityModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedSpinOrbitCouplingModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedPartnerSplittingModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedHigherJReorderingModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedMultiplicityModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedFillingModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedCalculatedClosureModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedEmpiricalMatchModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedExplanationModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrFun
        (congrFun (congrArg (fun model => model.validAt) selected) false)
        false
    simp [changedValidityModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg
            (fun model => model.independentParticleShellDescriptionAt)
              selected)
          false)
        false
    simp [changedIndependentParticleModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg (fun model => model.centralFieldLevelSchemeAt) selected)
            false)
          false)
        false
    simp [changedCentralFieldModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg
              (fun model => model.observedEnhancedStabilityPatternAt)
                selected)
            true)
          false)
        false
    simp [changedObservedStabilityModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg (fun model => model.spinOrbitCouplingIncludedAt)
              selected)
            true)
          false)
        false
    simp [changedSpinOrbitCouplingModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg (fun model => model.spinOrbitPartnersSplitAt)
                selected)
              false)
            true)
          false)
        false
    simp [changedPartnerSplittingModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg
                (fun model =>
                  model.higherJPartnersReorderedIntoPrecedingShellAt)
                selected)
              false)
            true)
          false)
        false
    simp [changedHigherJReorderingModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg
              (fun model => model.splitLevelMultiplicitiesCalculatedAt)
                selected)
            true)
          false)
        false
    simp [changedMultiplicityModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg (fun model => model.shellFillingCalculatedAt)
                selected)
              true)
            false)
          false)
        false
    simp [changedFillingModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg (fun model => model.calculatedClosurePatternAt)
              selected)
            false)
          false)
        false
    simp [changedCalculatedClosureModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg (fun model => model.calculatedPatternMatchesObservedAt)
                selected)
              false)
            true)
          false)
        false
    simp [changedEmpiricalMatchModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrFun
                (congrFun
                  (congrArg
                    (fun model =>
                      model.spinOrbitSplittingAccountsForObservedClosuresAt)
                    selected)
                  false)
                true)
              false)
            true)
          false)
        false
    simp [changedExplanationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse

theorem selected_shell_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedSpeciesModel) ∧
      (¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedCentralSchemeModel) ∧
      (¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedSpinOrbitSchemeModel) ∧
      (¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedCalculatedPatternModel) ∧
      (¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedObservedPatternModel) ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedRegimeModel) ∧
    (¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedValidityModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedIndependentParticleModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedCentralFieldModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedObservedStabilityModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedSpinOrbitCouplingModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedPartnerSplittingModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedHigherJReorderingModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedMultiplicityModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedFillingModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedCalculatedClosureModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedEmpiricalMatchModel ∧
      ¬selectedSemanticsContext.SelectedSpinOrbitShellClosureSemanticsAt
        changedExplanationModel) :=
  ⟨all_six_selected_shell_indices_are_observable,
    selected_shell_relations_are_not_semantically_inert⟩

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalNuclearShellSource where
  | mayer1949SquareWell
  | haxelJensenSuess1949Oscillator
deriving DecidableEq, Repr

inductive PhysicalNuclearCentralPotential where
  | roundedSquareWell
  | anharmonicOscillator
deriving DecidableEq, Repr

inductive PhysicalNuclearShellMechanism where
  | squareWellHighJReordering
  | oscillatorNextGroupHighJReordering
deriving DecidableEq, Repr

inductive PhysicalNuclearShellScopeClaim where
  | highJSpinOrbitShellExplanation
  | mayerQualifiedOddNucleusAgreement
  | haxelJensenSuessFourteenClosure
  | mayerShellEndIsomerism
  | exceptionFreeOddNucleusAssignments
  | completeHeavyNucleusEvidence
  | exactNuclearManyBodyDynamics
  | microscopicSpinOrbitForceDerived
  | uniquelyEstablishedCentralPotential
  | exactWithinShellTableOrdering
  | universalFourteenMagicNumber
  | exactlyMeasuredNuclearForceRange
  | universalIndependentParticleExactness
deriving DecidableEq, Repr

def physicalMayerShellContext :
    SpinOrbitShellClosureContext
      ReorderingSpecies ReorderingScheme ReorderingPattern ReorderingRegime :=
  { splitWithoutHigherJReordering with
    higherJPartnersReorderedIntoPrecedingShellAt
      | .central, .split, .neutron, .selected => True
      | .controlCentral, .controlSplit, .control, .control => True
      | _, _, _, _ => False }

def physicalMayerShellModel :=
  physicalMayerShellContext.selectedModel

def physicalHaxelJensenSuessShellContext :=
  successfulControlReordering

def physicalHaxelJensenSuessShellModel :=
  physicalHaxelJensenSuessShellContext.selectedModel

structure PhysicalSourceNuclearShellReadout where
  source : PhysicalNuclearShellSource
  mechanism : PhysicalNuclearShellMechanism
  centralPotential : PhysicalNuclearCentralPotential
  model :
    SpinOrbitShellClosureModel
      ReorderingSpecies ReorderingScheme ReorderingPattern ReorderingRegime
  centralScheme : ReorderingScheme
  spinOrbitScheme : ReorderingScheme
  calculatedClosures : List Nat
  observedClosurePattern : List Nat
  completedOscillatorGroupCounts : List Nat
  highJPartnerCapacities : List Nat
  highJOrbitalAngularMomenta : List Nat
  highJTwiceAngularMomenta : List Nat
  highJArithmeticClosures : List Nat
  selectedOrbitalAngularMomentum : Nat
  selectedTwiceAngularMomentum : Nat
  selectedPartnerCapacity : Nat
  selectedCompletedGroupCount : Nat
  selectedClosure : Nat
  oscillatorQuantumNumber : Nat
  oscillatorCoordinates : List Nat
  completedOscillatorGroupQuantumNumber : Nat
  markedHighJSourceGroupQuantumNumber : Nat
  markedHighJDestinationGroupQuantumNumber : Nat
  knownOddNucleusUpperBound : Nat
  knownOddNucleusAssignments : Nat
  supportedOddNucleusAssignments : Nat
  availableHeavyNucleusCases : Nat
  examinedHeavyNucleusCases : Nat
  isomerHighJOrbitalAngularMomentum : Nat
  isomerHighJTwiceAngularMomentum : Nat
  neighboringOrbitalAngularMomentum : Nat
  neighboringTwiceAngularMomentum : Nat
  highJParity : Nat
  neighboringParity : Nat
  highJLevelEnergyValue : Real
  neighboringLevelEnergyValue : Real
  maximumAdjacentLevelGapValue : Real
  nuclearForceRangeValue : Real
  nuclearRadiusValue : Real
  oneBodyShellEnergyValue : Real
  residualInteractionEnergyValue : Real
  claimedExactManyBodyEnergyValue : Real
  squareWellOrderingUsed : Bool
  oscillatorCoordinatesRetained : Bool
  anharmonicOrbitalSplittingRetained : Bool
  markedNextGroupHighJReorderingRetained : Bool
  higherJPartnerFavored : Bool
  spinOrbitStrengthGrowsWithOrbitalMomentum : Bool
  radialNodeNoCrossingRetained : Bool
  exactWithinShellTableOrderingClaimed : Bool
  empiricalOddNucleusComparisonPerformed : Bool
  oddNucleusAgreementQualified : Bool
  oddNucleusExceptionsRetained : Bool
  allOddNucleusAssignmentsAgree : Bool
  completeHeavyNucleusEvidenceClaimed : Bool
  mechanisticShellClosureBridgeRetained : Bool
  shellEndIsomerismExplained : Bool
  nuclearForceRangePreferenceRetained : Bool
  exactNuclearForceRangeMeasured : Bool
  detailedNuclearAccountDeferred : Bool
  exactNuclearManyBodyDynamicsEstablished : Bool
  microscopicSpinOrbitForceDerived : Bool
  uniquelyEstablishedCentralPotential : Bool
  universalFourteenMagicNumberEstablished : Bool
  universalIndependentParticleExactnessEstablished : Bool

def physicalMayer1949SquareWellReadout :
    PhysicalSourceNuclearShellReadout where
  source := .mayer1949SquareWell
  mechanism := .squareWellHighJReordering
  centralPotential := .roundedSquareWell
  model := physicalMayerShellModel
  centralScheme := .central
  spinOrbitScheme := .split
  calculatedClosures := [2, 8, 20, 28, 50, 82, 126]
  observedClosurePattern := [28, 50, 82, 126]
  completedOscillatorGroupCounts := [20, 40, 70, 112]
  highJPartnerCapacities := [8, 10, 12, 14]
  highJOrbitalAngularMomenta := [3, 4, 5, 6]
  highJTwiceAngularMomenta := [7, 9, 11, 13]
  highJArithmeticClosures := [28, 50, 82, 126]
  selectedOrbitalAngularMomentum := 3
  selectedTwiceAngularMomentum := 7
  selectedPartnerCapacity := 8
  selectedCompletedGroupCount := 20
  selectedClosure := 28
  oscillatorQuantumNumber := 0
  oscillatorCoordinates := []
  completedOscillatorGroupQuantumNumber := 0
  markedHighJSourceGroupQuantumNumber := 0
  markedHighJDestinationGroupQuantumNumber := 0
  knownOddNucleusUpperBound := 83
  knownOddNucleusAssignments := 20
  supportedOddNucleusAssignments := 18
  availableHeavyNucleusCases := 12
  examinedHeavyNucleusCases := 3
  isomerHighJOrbitalAngularMomentum := 5
  isomerHighJTwiceAngularMomentum := 11
  neighboringOrbitalAngularMomentum := 0
  neighboringTwiceAngularMomentum := 1
  highJParity := 1
  neighboringParity := 0
  highJLevelEnergyValue := 1
  neighboringLevelEnergyValue := 1
  maximumAdjacentLevelGapValue := 0
  nuclearForceRangeValue := 1
  nuclearRadiusValue := 1
  oneBodyShellEnergyValue := 1
  residualInteractionEnergyValue := 1
  claimedExactManyBodyEnergyValue := 1
  squareWellOrderingUsed := true
  oscillatorCoordinatesRetained := false
  anharmonicOrbitalSplittingRetained := false
  markedNextGroupHighJReorderingRetained := true
  higherJPartnerFavored := true
  spinOrbitStrengthGrowsWithOrbitalMomentum := true
  radialNodeNoCrossingRetained := true
  exactWithinShellTableOrderingClaimed := false
  empiricalOddNucleusComparisonPerformed := true
  oddNucleusAgreementQualified := true
  oddNucleusExceptionsRetained := true
  allOddNucleusAssignmentsAgree := false
  completeHeavyNucleusEvidenceClaimed := false
  mechanisticShellClosureBridgeRetained := true
  shellEndIsomerismExplained := true
  nuclearForceRangePreferenceRetained := false
  exactNuclearForceRangeMeasured := false
  detailedNuclearAccountDeferred := false
  exactNuclearManyBodyDynamicsEstablished := false
  microscopicSpinOrbitForceDerived := false
  uniquelyEstablishedCentralPotential := false
  universalFourteenMagicNumberEstablished := false
  universalIndependentParticleExactnessEstablished := false

def physicalHaxelJensenSuess1949OscillatorReadout :
    PhysicalSourceNuclearShellReadout :=
  { physicalMayer1949SquareWellReadout with
    source := .haxelJensenSuess1949Oscillator
    mechanism := .oscillatorNextGroupHighJReordering
    centralPotential := .anharmonicOscillator
    model := physicalHaxelJensenSuessShellModel
    centralScheme := .controlCentral
    spinOrbitScheme := .controlSplit
    calculatedClosures := [14, 28, 50, 82, 126]
    observedClosurePattern := [14, 28, 50, 82, 126]
    completedOscillatorGroupCounts := [8, 20, 40, 70, 112]
    highJPartnerCapacities := [6, 8, 10, 12, 14]
    highJOrbitalAngularMomenta := [2, 3, 4, 5, 6]
    highJTwiceAngularMomenta := [5, 7, 9, 11, 13]
    highJArithmeticClosures := [14, 28, 50, 82, 126]
    oscillatorQuantumNumber := 4
    oscillatorCoordinates := [2, 1, 1]
    completedOscillatorGroupQuantumNumber := 3
    markedHighJSourceGroupQuantumNumber := 4
    markedHighJDestinationGroupQuantumNumber := 3
    knownOddNucleusUpperBound := 0
    squareWellOrderingUsed := false
    oscillatorCoordinatesRetained := true
    anharmonicOrbitalSplittingRetained := true
    radialNodeNoCrossingRetained := false
    oddNucleusExceptionsRetained := false
    shellEndIsomerismExplained := false
    nuclearForceRangePreferenceRetained := true
    detailedNuclearAccountDeferred := true }

def PhysicalEstablishedNuclearShellAt
    (readout : PhysicalSourceNuclearShellReadout) : Prop :=
  readout.model.NonvacuousSpinOrbitShellClosureAt ∧
    readout.centralScheme = readout.model.centralScheme ∧
      readout.spinOrbitScheme = readout.model.spinOrbitScheme ∧
        SpinHalfOrbitalPartnerRule
            readout.selectedTwiceAngularMomentum
              readout.selectedOrbitalAngularMomentum ∧
          readout.selectedPartnerCapacity =
              readout.selectedTwiceAngularMomentum + 1 ∧
            readout.selectedCompletedGroupCount +
                readout.selectedPartnerCapacity = readout.selectedClosure ∧
              readout.selectedClosure ∈ readout.calculatedClosures ∧
                readout.highJArithmeticClosures =
                    List.zipWith (fun previous capacity => previous + capacity)
                      readout.completedOscillatorGroupCounts
                        readout.highJPartnerCapacities ∧
                  readout.highJTwiceAngularMomenta =
                      readout.highJOrbitalAngularMomenta.map
                        (fun orbital => 2 * orbital + 1) ∧
                    readout.highJPartnerCapacities =
                        readout.highJTwiceAngularMomenta.map
                          (fun twiceJ => twiceJ + 1) ∧
                      readout.markedNextGroupHighJReorderingRetained = true ∧
                        readout.higherJPartnerFavored = true ∧
                          readout.spinOrbitStrengthGrowsWithOrbitalMomentum =
                              true ∧
                            readout.empiricalOddNucleusComparisonPerformed =
                                true ∧
                              readout.oddNucleusAgreementQualified = true ∧
                                readout.mechanisticShellClosureBridgeRetained =
                                    true ∧
                                  readout.residualInteractionEnergyValue > 0 ∧
                                    readout.exactNuclearManyBodyDynamicsEstablished =
                                        false ∧
                                      readout.claimedExactManyBodyEnergyValue ≠
                                          readout.oneBodyShellEnergyValue +
                                            readout.residualInteractionEnergyValue ∧
                                        readout.microscopicSpinOrbitForceDerived =
                                            false ∧
                                          readout.uniquelyEstablishedCentralPotential =
                                              false ∧
                                            readout.exactNuclearForceRangeMeasured =
                                                false ∧
                                              readout.universalIndependentParticleExactnessEstablished =
                                                false

def PhysicalMayerSquareWellShellAt
    (readout : PhysicalSourceNuclearShellReadout) : Prop :=
  PhysicalEstablishedNuclearShellAt readout ∧
    readout.source = .mayer1949SquareWell ∧
      readout.mechanism = .squareWellHighJReordering ∧
        readout.centralPotential = .roundedSquareWell ∧
          readout.model = physicalMayerShellModel ∧
            readout.squareWellOrderingUsed = true ∧
              readout.oscillatorCoordinatesRetained = false ∧
                readout.radialNodeNoCrossingRetained = true ∧
                  readout.exactWithinShellTableOrderingClaimed = false ∧
                    readout.calculatedClosures =
                        [2, 8, 20, 28, 50, 82, 126] ∧
                      readout.observedClosurePattern =
                          [28, 50, 82, 126] ∧
                        readout.knownOddNucleusUpperBound = 83 ∧
                          0 < readout.supportedOddNucleusAssignments ∧
                            readout.supportedOddNucleusAssignments <
                                readout.knownOddNucleusAssignments ∧
                              readout.oddNucleusExceptionsRetained = true ∧
                                readout.allOddNucleusAssignmentsAgree = false ∧
                                  readout.examinedHeavyNucleusCases <
                                      readout.availableHeavyNucleusCases ∧
                                    readout.completeHeavyNucleusEvidenceClaimed =
                                      false

def PhysicalMayerShellEndIsomerismAt
    (readout : PhysicalSourceNuclearShellReadout) : Prop :=
  PhysicalMayerSquareWellShellAt readout ∧
    readout.shellEndIsomerismExplained = true ∧
      SpinHalfOrbitalPartnerRule
          readout.isomerHighJTwiceAngularMomentum
            readout.isomerHighJOrbitalAngularMomentum ∧
        readout.highJParity =
            readout.isomerHighJOrbitalAngularMomentum % 2 ∧
          readout.neighboringParity =
              readout.neighboringOrbitalAngularMomentum % 2 ∧
            readout.isomerHighJTwiceAngularMomentum ≠
                readout.neighboringTwiceAngularMomentum ∧
              readout.highJParity ≠ readout.neighboringParity ∧
                0 ≤ readout.maximumAdjacentLevelGapValue ∧
                  |readout.highJLevelEnergyValue -
                      readout.neighboringLevelEnergyValue| ≤
                    readout.maximumAdjacentLevelGapValue

def PhysicalHaxelJensenSuessOscillatorShellAt
    (readout : PhysicalSourceNuclearShellReadout) : Prop :=
  PhysicalEstablishedNuclearShellAt readout ∧
    readout.source = .haxelJensenSuess1949Oscillator ∧
      readout.mechanism = .oscillatorNextGroupHighJReordering ∧
        readout.centralPotential = .anharmonicOscillator ∧
          readout.model = physicalHaxelJensenSuessShellModel ∧
            readout.squareWellOrderingUsed = false ∧
              readout.oscillatorCoordinatesRetained = true ∧
                readout.anharmonicOrbitalSplittingRetained = true ∧
                  readout.oscillatorQuantumNumber =
                      readout.oscillatorCoordinates.sum ∧
                    readout.completedOscillatorGroupQuantumNumber + 1 =
                        readout.markedHighJSourceGroupQuantumNumber ∧
                      readout.markedHighJSourceGroupQuantumNumber =
                          readout.oscillatorQuantumNumber ∧
                        readout.markedHighJDestinationGroupQuantumNumber =
                            readout.completedOscillatorGroupQuantumNumber ∧
                          readout.completedOscillatorGroupCounts =
                              [8, 20, 40, 70, 112] ∧
                            readout.highJPartnerCapacities =
                                [6, 8, 10, 12, 14] ∧
                              readout.calculatedClosures =
                                  [14, 28, 50, 82, 126] ∧
                                readout.observedClosurePattern =
                                    [14, 28, 50, 82, 126] ∧
                                  readout.highJArithmeticClosures =
                                      readout.calculatedClosures ∧
                                    readout.universalFourteenMagicNumberEstablished =
                                        false ∧
                                      readout.nuclearForceRangePreferenceRetained =
                                          true ∧
                                        0 < readout.nuclearForceRangeValue ∧
                                          0 < readout.nuclearRadiusValue ∧
                                            readout.nuclearRadiusValue ≤
                                                2 *
                                                  readout.nuclearForceRangeValue ∧
                                              readout.detailedNuclearAccountDeferred =
                                                  true ∧
                                                readout.shellEndIsomerismExplained =
                                                  false

def physicalMayerWrongPartnerQuantumNumberControl :=
  { physicalMayer1949SquareWellReadout with
    selectedTwiceAngularMomentum := 6 }
def physicalMayerWrongPartnerCapacityControl :=
  { physicalMayer1949SquareWellReadout with
    selectedPartnerCapacity := 9 }
def physicalMayerHighJReorderingErasedControl :=
  { physicalMayer1949SquareWellReadout with
    markedNextGroupHighJReorderingRetained := false }
def physicalMayerOscillatorSubstitutionControl :=
  { physicalMayer1949SquareWellReadout with
    centralPotential := .anharmonicOscillator
    squareWellOrderingUsed := false
    oscillatorCoordinatesRetained := true }
def physicalMayerRadialNodeOrderingErasedControl :=
  { physicalMayer1949SquareWellReadout with
    radialNodeNoCrossingRetained := false }
def physicalMayerExactTableOrderingClaimedControl :=
  { physicalMayer1949SquareWellReadout with
    exactWithinShellTableOrderingClaimed := true }
def physicalMayerLowClosurePatternErasedControl :=
  { physicalMayer1949SquareWellReadout with
    calculatedClosures := [28, 50, 82, 126] }
def physicalMayerOddNucleusExceptionsErasedControl :=
  { physicalMayer1949SquareWellReadout with
    oddNucleusExceptionsRetained := false
    allOddNucleusAssignmentsAgree := true }
def physicalMayerEvidenceBoundaryErasedControl :=
  { physicalMayer1949SquareWellReadout with
    knownOddNucleusUpperBound := 82 }
def physicalMayerHeavyEvidenceDeclaredCompleteControl :=
  { physicalMayer1949SquareWellReadout with
    examinedHeavyNucleusCases := 12
    completeHeavyNucleusEvidenceClaimed := true }
def physicalMayerIsomerSpinConflatedControl :=
  { physicalMayer1949SquareWellReadout with
    neighboringTwiceAngularMomentum := 11 }
def physicalMayerIsomerParityErasedControl :=
  { physicalMayer1949SquareWellReadout with
    neighboringParity := 1 }
def physicalMayerIsomerAdjacencyErasedControl :=
  { physicalMayer1949SquareWellReadout with
    neighboringLevelEnergyValue := 3 }
def physicalMayerEmpiricalComparisonErasedControl :=
  { physicalMayer1949SquareWellReadout with
    empiricalOddNucleusComparisonPerformed := false }
def physicalMayerInterpretiveBridgeErasedControl :=
  { physicalMayer1949SquareWellReadout with
    mechanisticShellClosureBridgeRetained := false }
def physicalMayerExactManyBodyClaimedControl :=
  { physicalMayer1949SquareWellReadout with
    exactNuclearManyBodyDynamicsEstablished := true
    claimedExactManyBodyEnergyValue := 2 }
def physicalMayerMicroscopicForceClaimedControl :=
  { physicalMayer1949SquareWellReadout with
    microscopicSpinOrbitForceDerived := true }
def physicalMayerUniquePotentialClaimedControl :=
  { physicalMayer1949SquareWellReadout with
    uniquelyEstablishedCentralPotential := true }
def physicalMayerUniversalParticleExactnessClaimedControl :=
  { physicalMayer1949SquareWellReadout with
    universalIndependentParticleExactnessEstablished := true }
def physicalHaxelJensenSuessSquareWellSubstitutionControl :=
  { physicalHaxelJensenSuess1949OscillatorReadout with
    centralPotential := .roundedSquareWell
    squareWellOrderingUsed := true
    oscillatorCoordinatesRetained := false }
def physicalHaxelJensenSuessCoordinateSumWrongControl :=
  { physicalHaxelJensenSuess1949OscillatorReadout with
    oscillatorCoordinates := [2, 1, 2] }
def physicalHaxelJensenSuessAnharmonicSplittingErasedControl :=
  { physicalHaxelJensenSuess1949OscillatorReadout with
    anharmonicOrbitalSplittingRetained := false }
def physicalHaxelJensenSuessHighJDestinationWrongControl :=
  { physicalHaxelJensenSuess1949OscillatorReadout with
    markedHighJDestinationGroupQuantumNumber := 4 }
def physicalHaxelJensenSuessFourteenClosureErasedControl :=
  { physicalHaxelJensenSuess1949OscillatorReadout with
    calculatedClosures := [28, 50, 82, 126]
    observedClosurePattern := [28, 50, 82, 126] }
def physicalHaxelJensenSuessLastCapacityWrongControl :=
  { physicalHaxelJensenSuess1949OscillatorReadout with
    highJPartnerCapacities := [6, 8, 10, 12, 13] }
def physicalHaxelJensenSuessForceRangePreferenceErasedControl :=
  { physicalHaxelJensenSuess1949OscillatorReadout with
    nuclearRadiusValue := 3 }
def physicalHaxelJensenSuessExactForceRangeClaimedControl :=
  { physicalHaxelJensenSuess1949OscillatorReadout with
    exactNuclearForceRangeMeasured := true }
def physicalHaxelJensenSuessDetailedAccountClaimedControl :=
  { physicalHaxelJensenSuess1949OscillatorReadout with
    detailedNuclearAccountDeferred := false }
def physicalHaxelJensenSuessMayerIsomerismImportedControl :=
  { physicalHaxelJensenSuess1949OscillatorReadout with
    shellEndIsomerismExplained := true }
def physicalHaxelJensenSuessUniversalFourteenClaimedControl :=
  { physicalHaxelJensenSuess1949OscillatorReadout with
    universalFourteenMagicNumberEstablished := true }

def physicalNuclearShellPossibility :
    PossibilityStatusContext
      PhysicalNuclearShellScopeClaim PhysicalNuclearShellSource where
  consideredPossibleAt := fun _ _ => True

def physicalNuclearShellEstablishment :
    EstablishmentStatusContext
      PhysicalNuclearShellScopeClaim PhysicalNuclearShellSource where
  establishedAt := fun claim source =>
    claim = .highJSpinOrbitShellExplanation ∨
      (claim = .mayerQualifiedOddNucleusAgreement ∧
          source = .mayer1949SquareWell) ∨
        (claim = .mayerShellEndIsomerism ∧
            source = .mayer1949SquareWell) ∨
          (claim = .haxelJensenSuessFourteenClosure ∧
              source = .haxelJensenSuess1949Oscillator)

theorem physical_mayer_shell_model_is_nonvacuous :
    physicalMayerShellModel.NonvacuousSpinOrbitShellClosureAt := by
  simp [SpinOrbitShellClosureModel.NonvacuousSpinOrbitShellClosureAt,
    physicalMayerShellModel, physicalMayerShellContext,
    splitWithoutHigherJReordering, selectedModel, modelAt]

theorem physical_haxel_jensen_suess_shell_model_is_nonvacuous :
    physicalHaxelJensenSuessShellModel.NonvacuousSpinOrbitShellClosureAt := by
  simp [SpinOrbitShellClosureModel.NonvacuousSpinOrbitShellClosureAt,
    physicalHaxelJensenSuessShellModel,
    physicalHaxelJensenSuessShellContext, successfulControlReordering,
    splitWithoutHigherJReordering, selectedModel, modelAt]

theorem physical_mayer_square_well_shell_route_is_nonvacuous :
    PhysicalMayerSquareWellShellAt physicalMayer1949SquareWellReadout := by
  refine ⟨⟨physical_mayer_shell_model_is_nonvacuous, ?_⟩, ?_⟩
  all_goals
    norm_num [physicalMayer1949SquareWellReadout,
      physicalMayerShellModel, physicalMayerShellContext,
      splitWithoutHigherJReordering, selectedModel, modelAt,
      SpinHalfOrbitalPartnerRule]

theorem physical_haxel_jensen_suess_oscillator_route_is_nonvacuous :
    PhysicalHaxelJensenSuessOscillatorShellAt
      physicalHaxelJensenSuess1949OscillatorReadout := by
  refine ⟨⟨physical_haxel_jensen_suess_shell_model_is_nonvacuous, ?_⟩, ?_⟩
  all_goals
    norm_num [physicalHaxelJensenSuess1949OscillatorReadout,
      physicalMayer1949SquareWellReadout,
      physicalHaxelJensenSuessShellModel,
      physicalHaxelJensenSuessShellContext, successfulControlReordering,
      splitWithoutHigherJReordering, selectedModel, modelAt,
      SpinHalfOrbitalPartnerRule]

theorem physical_mayer_shell_end_isomerism_is_nonvacuous :
    PhysicalMayerShellEndIsomerismAt
      physicalMayer1949SquareWellReadout := by
  refine ⟨physical_mayer_square_well_shell_route_is_nonvacuous, ?_⟩
  norm_num [physicalMayer1949SquareWellReadout,
    SpinHalfOrbitalPartnerRule]

theorem square_well_and_oscillator_shell_source_routes_are_distinct :
    PhysicalMayerSquareWellShellAt
        physicalMayer1949SquareWellReadout ∧
      PhysicalHaxelJensenSuessOscillatorShellAt
          physicalHaxelJensenSuess1949OscillatorReadout ∧
        physicalMayer1949SquareWellReadout.source ≠
            physicalHaxelJensenSuess1949OscillatorReadout.source ∧
          physicalMayer1949SquareWellReadout.mechanism ≠
              physicalHaxelJensenSuess1949OscillatorReadout.mechanism ∧
            physicalMayer1949SquareWellReadout.centralPotential ≠
                physicalHaxelJensenSuess1949OscillatorReadout.centralPotential ∧
              ¬PhysicalMayerSquareWellShellAt
                  physicalMayerOscillatorSubstitutionControl ∧
                ¬PhysicalHaxelJensenSuessOscillatorShellAt
                    physicalHaxelJensenSuessSquareWellSubstitutionControl := by
  refine ⟨physical_mayer_square_well_shell_route_is_nonvacuous,
    physical_haxel_jensen_suess_oscillator_route_is_nonvacuous,
    by decide, by decide, by decide, ?_, ?_⟩
  all_goals
    simp [PhysicalMayerSquareWellShellAt,
      PhysicalHaxelJensenSuessOscillatorShellAt,
      physicalMayerOscillatorSubstitutionControl,
      physicalHaxelJensenSuessSquareWellSubstitutionControl,
      physicalMayer1949SquareWellReadout,
      physicalHaxelJensenSuess1949OscillatorReadout]

theorem high_j_partner_rule_and_state_capacity_are_indispensable :
    SpinHalfOrbitalPartnerRule
        physicalMayer1949SquareWellReadout.selectedTwiceAngularMomentum
          physicalMayer1949SquareWellReadout.selectedOrbitalAngularMomentum ∧
      physicalMayer1949SquareWellReadout.selectedPartnerCapacity = 8 ∧
        ¬PhysicalEstablishedNuclearShellAt
            physicalMayerWrongPartnerQuantumNumberControl ∧
          ¬PhysicalEstablishedNuclearShellAt
              physicalMayerWrongPartnerCapacityControl := by
  refine ⟨by norm_num [physicalMayer1949SquareWellReadout,
    SpinHalfOrbitalPartnerRule], rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalEstablishedNuclearShellAt,
      physicalMayerWrongPartnerQuantumNumberControl,
      physicalMayerWrongPartnerCapacityControl,
      physicalMayer1949SquareWellReadout, SpinHalfOrbitalPartnerRule]

theorem high_j_reordering_is_not_supplied_by_named_shell_splitting :
    PhysicalMayerSquareWellShellAt
        physicalMayer1949SquareWellReadout ∧
      ¬PhysicalEstablishedNuclearShellAt
          physicalMayerHighJReorderingErasedControl := by
  refine ⟨physical_mayer_square_well_shell_route_is_nonvacuous, ?_⟩
  simp [PhysicalEstablishedNuclearShellAt,
    physicalMayerHighJReorderingErasedControl,
    physicalMayer1949SquareWellReadout]

theorem mayer_square_well_retains_radial_order_without_exact_table_order :
    PhysicalMayerSquareWellShellAt
        physicalMayer1949SquareWellReadout ∧
      physicalMayer1949SquareWellReadout.radialNodeNoCrossingRetained = true ∧
        physicalMayer1949SquareWellReadout.exactWithinShellTableOrderingClaimed =
            false ∧
          ¬PhysicalMayerSquareWellShellAt
              physicalMayerRadialNodeOrderingErasedControl ∧
            ¬PhysicalMayerSquareWellShellAt
                physicalMayerExactTableOrderingClaimedControl := by
  refine ⟨physical_mayer_square_well_shell_route_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩
  all_goals
    simp [PhysicalMayerSquareWellShellAt,
      physicalMayerRadialNodeOrderingErasedControl,
      physicalMayerExactTableOrderingClaimedControl,
      physicalMayer1949SquareWellReadout]

theorem mayer_complete_pattern_retains_early_and_high_j_closures :
    physicalMayer1949SquareWellReadout.calculatedClosures =
        [2, 8, 20, 28, 50, 82, 126] ∧
      physicalMayer1949SquareWellReadout.observedClosurePattern =
          [28, 50, 82, 126] ∧
        ¬PhysicalMayerSquareWellShellAt
            physicalMayerLowClosurePatternErasedControl := by
  refine ⟨rfl, rfl, ?_⟩
  simp [PhysicalMayerSquareWellShellAt,
    physicalMayerLowClosurePatternErasedControl,
    physicalMayer1949SquareWellReadout]

theorem mayer_odd_nucleus_agreement_retains_reported_exceptions :
    PhysicalMayerSquareWellShellAt
        physicalMayer1949SquareWellReadout ∧
      physicalMayer1949SquareWellReadout.oddNucleusExceptionsRetained = true ∧
        physicalMayer1949SquareWellReadout.allOddNucleusAssignmentsAgree =
            false ∧
          ¬PhysicalMayerSquareWellShellAt
              physicalMayerOddNucleusExceptionsErasedControl := by
  refine ⟨physical_mayer_square_well_shell_route_is_nonvacuous,
    rfl, rfl, ?_⟩
  simp [PhysicalMayerSquareWellShellAt,
    physicalMayerOddNucleusExceptionsErasedControl,
    physicalMayer1949SquareWellReadout]

theorem mayer_known_evidence_boundary_does_not_complete_heavy_nucleus_data :
    physicalMayer1949SquareWellReadout.knownOddNucleusUpperBound = 83 ∧
      physicalMayer1949SquareWellReadout.examinedHeavyNucleusCases <
          physicalMayer1949SquareWellReadout.availableHeavyNucleusCases ∧
        ¬PhysicalMayerSquareWellShellAt
            physicalMayerEvidenceBoundaryErasedControl ∧
          ¬PhysicalMayerSquareWellShellAt
              physicalMayerHeavyEvidenceDeclaredCompleteControl := by
  refine ⟨rfl, by decide, ?_, ?_⟩
  all_goals
    norm_num [PhysicalMayerSquareWellShellAt,
      physicalMayerEvidenceBoundaryErasedControl,
      physicalMayerHeavyEvidenceDeclaredCompleteControl,
      physicalMayer1949SquareWellReadout]

theorem mayer_shell_end_isomerism_requires_spin_parity_and_adjacency :
    PhysicalMayerShellEndIsomerismAt
        physicalMayer1949SquareWellReadout ∧
      physicalMayer1949SquareWellReadout.isomerHighJTwiceAngularMomentum = 11 ∧
        physicalMayer1949SquareWellReadout.neighboringTwiceAngularMomentum =
            1 ∧
          physicalMayer1949SquareWellReadout.highJParity ≠
              physicalMayer1949SquareWellReadout.neighboringParity ∧
            ¬PhysicalMayerShellEndIsomerismAt
                physicalMayerIsomerSpinConflatedControl ∧
              ¬PhysicalMayerShellEndIsomerismAt
                  physicalMayerIsomerParityErasedControl ∧
                ¬PhysicalMayerShellEndIsomerismAt
                    physicalMayerIsomerAdjacencyErasedControl := by
  refine ⟨physical_mayer_shell_end_isomerism_is_nonvacuous,
    rfl, rfl, by decide, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalMayerShellEndIsomerismAt,
      physicalMayerIsomerSpinConflatedControl,
      physicalMayerIsomerParityErasedControl,
      physicalMayerIsomerAdjacencyErasedControl,
      physicalMayer1949SquareWellReadout]

theorem hjs_oscillator_coordinates_require_the_three_axis_quantum_sum :
    physicalHaxelJensenSuess1949OscillatorReadout.oscillatorQuantumNumber = 4 ∧
      physicalHaxelJensenSuess1949OscillatorReadout.oscillatorCoordinates =
          [2, 1, 1] ∧
        ¬PhysicalHaxelJensenSuessOscillatorShellAt
            physicalHaxelJensenSuessCoordinateSumWrongControl ∧
          ¬PhysicalHaxelJensenSuessOscillatorShellAt
              physicalHaxelJensenSuessAnharmonicSplittingErasedControl := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalHaxelJensenSuessOscillatorShellAt,
      physicalHaxelJensenSuessCoordinateSumWrongControl,
      physicalHaxelJensenSuessAnharmonicSplittingErasedControl,
      physicalHaxelJensenSuess1949OscillatorReadout,
      physicalMayer1949SquareWellReadout]

theorem hjs_next_group_high_j_partner_moves_into_preceding_shell :
    physicalHaxelJensenSuess1949OscillatorReadout.completedOscillatorGroupQuantumNumber =
        3 ∧
      physicalHaxelJensenSuess1949OscillatorReadout.markedHighJSourceGroupQuantumNumber =
          4 ∧
        physicalHaxelJensenSuess1949OscillatorReadout.markedHighJDestinationGroupQuantumNumber =
            3 ∧
          ¬PhysicalHaxelJensenSuessOscillatorShellAt
              physicalHaxelJensenSuessHighJDestinationWrongControl := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  norm_num [PhysicalHaxelJensenSuessOscillatorShellAt,
    physicalHaxelJensenSuessHighJDestinationWrongControl,
    physicalHaxelJensenSuess1949OscillatorReadout,
    physicalMayer1949SquareWellReadout]

theorem hjs_oscillator_arithmetic_produces_fourteen_and_higher_closures :
    physicalHaxelJensenSuess1949OscillatorReadout.completedOscillatorGroupCounts =
        [8, 20, 40, 70, 112] ∧
      physicalHaxelJensenSuess1949OscillatorReadout.highJPartnerCapacities =
          [6, 8, 10, 12, 14] ∧
        physicalHaxelJensenSuess1949OscillatorReadout.calculatedClosures =
            [14, 28, 50, 82, 126] ∧
          ¬PhysicalHaxelJensenSuessOscillatorShellAt
              physicalHaxelJensenSuessFourteenClosureErasedControl ∧
            ¬PhysicalHaxelJensenSuessOscillatorShellAt
                physicalHaxelJensenSuessLastCapacityWrongControl := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalHaxelJensenSuessOscillatorShellAt,
      PhysicalEstablishedNuclearShellAt,
      physicalHaxelJensenSuessFourteenClosureErasedControl,
      physicalHaxelJensenSuessLastCapacityWrongControl,
      physicalHaxelJensenSuess1949OscillatorReadout,
      physicalMayer1949SquareWellReadout]

theorem hjs_nuclear_force_range_preference_is_not_an_exact_measurement :
    physicalHaxelJensenSuess1949OscillatorReadout.nuclearForceRangePreferenceRetained =
        true ∧
      physicalHaxelJensenSuess1949OscillatorReadout.exactNuclearForceRangeMeasured =
          false ∧
        ¬PhysicalHaxelJensenSuessOscillatorShellAt
            physicalHaxelJensenSuessForceRangePreferenceErasedControl ∧
          ¬PhysicalEstablishedNuclearShellAt
              physicalHaxelJensenSuessExactForceRangeClaimedControl := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalHaxelJensenSuessOscillatorShellAt,
      PhysicalEstablishedNuclearShellAt,
      physicalHaxelJensenSuessForceRangePreferenceErasedControl,
      physicalHaxelJensenSuessExactForceRangeClaimedControl,
      physicalHaxelJensenSuess1949OscillatorReadout,
      physicalMayer1949SquareWellReadout]

theorem hjs_deferred_details_do_not_import_mayer_isomerism :
    physicalHaxelJensenSuess1949OscillatorReadout.detailedNuclearAccountDeferred =
        true ∧
      physicalHaxelJensenSuess1949OscillatorReadout.shellEndIsomerismExplained =
          false ∧
        ¬PhysicalHaxelJensenSuessOscillatorShellAt
            physicalHaxelJensenSuessDetailedAccountClaimedControl ∧
          ¬PhysicalHaxelJensenSuessOscillatorShellAt
              physicalHaxelJensenSuessMayerIsomerismImportedControl := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  all_goals
    simp [PhysicalHaxelJensenSuessOscillatorShellAt,
      physicalHaxelJensenSuessDetailedAccountClaimedControl,
      physicalHaxelJensenSuessMayerIsomerismImportedControl,
      physicalHaxelJensenSuess1949OscillatorReadout,
      physicalMayer1949SquareWellReadout]

theorem common_high_magic_numbers_do_not_identify_complete_source_patterns :
    physicalMayer1949SquareWellReadout.highJArithmeticClosures =
        [28, 50, 82, 126] ∧
      physicalHaxelJensenSuess1949OscillatorReadout.highJArithmeticClosures =
          [14, 28, 50, 82, 126] ∧
        physicalMayer1949SquareWellReadout.calculatedClosures ≠
            physicalHaxelJensenSuess1949OscillatorReadout.calculatedClosures ∧
          ¬PhysicalHaxelJensenSuessOscillatorShellAt
              physicalHaxelJensenSuessUniversalFourteenClaimedControl := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  simp [PhysicalHaxelJensenSuessOscillatorShellAt,
    physicalHaxelJensenSuessUniversalFourteenClaimedControl,
    physicalHaxelJensenSuess1949OscillatorReadout,
    physicalMayer1949SquareWellReadout]

theorem shell_explanation_requires_empirical_and_interpretive_bridges :
    PhysicalMayerSquareWellShellAt
        physicalMayer1949SquareWellReadout ∧
      ¬PhysicalEstablishedNuclearShellAt
          physicalMayerEmpiricalComparisonErasedControl ∧
        ¬PhysicalEstablishedNuclearShellAt
            physicalMayerInterpretiveBridgeErasedControl := by
  refine ⟨physical_mayer_square_well_shell_route_is_nonvacuous, ?_, ?_⟩
  all_goals
    simp [PhysicalEstablishedNuclearShellAt,
      physicalMayerEmpiricalComparisonErasedControl,
      physicalMayerInterpretiveBridgeErasedControl,
      physicalMayer1949SquareWellReadout]

theorem one_body_shell_success_does_not_establish_exact_many_body_dynamics :
    physicalMayer1949SquareWellReadout.residualInteractionEnergyValue = 1 ∧
      physicalMayer1949SquareWellReadout.exactNuclearManyBodyDynamicsEstablished =
          false ∧
        ¬PhysicalEstablishedNuclearShellAt
            physicalMayerExactManyBodyClaimedControl ∧
          ¬PhysicalEstablishedNuclearShellAt
              physicalMayerUniversalParticleExactnessClaimedControl := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalEstablishedNuclearShellAt,
      physicalMayerExactManyBodyClaimedControl,
      physicalMayerUniversalParticleExactnessClaimedControl,
      physicalMayer1949SquareWellReadout]

theorem shell_sources_do_not_derive_microscopic_force_or_unique_potential :
    physicalMayer1949SquareWellReadout.microscopicSpinOrbitForceDerived =
        false ∧
      physicalMayer1949SquareWellReadout.uniquelyEstablishedCentralPotential =
          false ∧
        ¬PhysicalEstablishedNuclearShellAt
            physicalMayerMicroscopicForceClaimedControl ∧
          ¬PhysicalEstablishedNuclearShellAt
              physicalMayerUniquePotentialClaimedControl := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  all_goals
    simp [PhysicalEstablishedNuclearShellAt,
      physicalMayerMicroscopicForceClaimedControl,
      physicalMayerUniquePotentialClaimedControl,
      physicalMayer1949SquareWellReadout]

theorem nuclear_shell_source_overclaims_remain_epistemically_open :
    physicalNuclearShellPossibility.TentativeAt
        physicalNuclearShellEstablishment
          .exceptionFreeOddNucleusAssignments .mayer1949SquareWell ∧
      physicalNuclearShellPossibility.TentativeAt
          physicalNuclearShellEstablishment
            .completeHeavyNucleusEvidence .mayer1949SquareWell ∧
        physicalNuclearShellPossibility.TentativeAt
            physicalNuclearShellEstablishment
              .exactNuclearManyBodyDynamics .mayer1949SquareWell ∧
          physicalNuclearShellPossibility.TentativeAt
              physicalNuclearShellEstablishment
                .microscopicSpinOrbitForceDerived
                  .haxelJensenSuess1949Oscillator ∧
            physicalNuclearShellPossibility.TentativeAt
                physicalNuclearShellEstablishment
                  .uniquelyEstablishedCentralPotential
                    .haxelJensenSuess1949Oscillator ∧
              physicalNuclearShellPossibility.TentativeAt
                  physicalNuclearShellEstablishment
                    .exactWithinShellTableOrdering .mayer1949SquareWell ∧
                physicalNuclearShellPossibility.TentativeAt
                    physicalNuclearShellEstablishment
                      .universalFourteenMagicNumber
                        .haxelJensenSuess1949Oscillator ∧
                  physicalNuclearShellPossibility.TentativeAt
                      physicalNuclearShellEstablishment
                        .exactlyMeasuredNuclearForceRange
                          .haxelJensenSuess1949Oscillator ∧
                    physicalNuclearShellPossibility.TentativeAt
                        physicalNuclearShellEstablishment
                          .universalIndependentParticleExactness
                            .mayer1949SquareWell := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalNuclearShellPossibility, physicalNuclearShellEstablishment]

theorem
    nuclear_shell_sources_distinguish_square_well_oscillator_magic_counts_evidence_and_scope :
    PhysicalMayerSquareWellShellAt
        physicalMayer1949SquareWellReadout ∧
      PhysicalHaxelJensenSuessOscillatorShellAt
          physicalHaxelJensenSuess1949OscillatorReadout ∧
        PhysicalMayerShellEndIsomerismAt
            physicalMayer1949SquareWellReadout ∧
          physicalMayer1949SquareWellReadout.calculatedClosures =
              [2, 8, 20, 28, 50, 82, 126] ∧
            physicalHaxelJensenSuess1949OscillatorReadout.calculatedClosures =
                [14, 28, 50, 82, 126] ∧
              physicalMayer1949SquareWellReadout.knownOddNucleusUpperBound =
                  83 ∧
                physicalHaxelJensenSuess1949OscillatorReadout.detailedNuclearAccountDeferred =
                  true := by
  exact ⟨physical_mayer_square_well_shell_route_is_nonvacuous,
    physical_haxel_jensen_suess_oscillator_route_is_nonvacuous,
    physical_mayer_shell_end_isomerism_is_nonvacuous,
    rfl, rfl, rfl, rfl⟩

end Countermodels

end SpinOrbitShellClosureContext

end PhysicsLogic.Framework
