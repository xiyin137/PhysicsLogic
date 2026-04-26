import PhysicsLogic.PaperLogic.Paradigm

/-!
# Paradigm ID Catalog

First-pass shared paradigm identifiers. These names are intentionally
lightweight and source-auditable.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic.Catalog.Paradigms

open PhysicsLogic.PaperLogic

def locality_microcausality : ParadigmId :=
  mkCanonicalParadigmId .localityMicrocausality

def locality_no_superluminal_signaling : ParadigmId :=
  mkCanonicalParadigmId .localityNoSuperluminalSignaling

def locality_bell : ParadigmId :=
  mkCanonicalParadigmId .localityBell

def observables_operator : ParadigmId :=
  mkCanonicalParadigmId .observablesOperator

def observables_algebraic : ParadigmId :=
  mkCanonicalParadigmId .observablesAlgebraic

def measurement_projective : ParadigmId :=
  mkCanonicalParadigmId .measurementProjective

def measurement_operational : ParadigmId :=
  mkCanonicalParadigmId .measurementOperational

def measurement_outcome_definite : ParadigmId :=
  mkCanonicalParadigmId .measurementOutcomeDefinite

def measurement_independence : ParadigmId :=
  mkCanonicalParadigmId .measurementIndependence

def experimenter_free_choice : ParadigmId :=
  mkCanonicalParadigmId .experimenterFreeChoice

def realism_hidden_variable : ParadigmId :=
  mkCanonicalParadigmId .realismHiddenVariable

def realism_value_definiteness : ParadigmId :=
  mkCanonicalParadigmId .realismValueDefiniteness

def realism_counterfactual_definiteness : ParadigmId :=
  mkCanonicalParadigmId .realismCounterfactualDefiniteness

def naturalness_wilsonian : ParadigmId :=
  mkCanonicalParadigmId .naturalnessWilsonian

def naturalness_technical : ParadigmId :=
  mkCanonicalParadigmId .naturalnessTechnical

def naturalness_anthropic : ParadigmId :=
  mkCanonicalParadigmId .naturalnessAnthropic

def emergence_effective : ParadigmId :=
  mkCanonicalParadigmId .emergenceEffective

def effective_description : ParadigmId :=
  mkCanonicalParadigmId .effectiveDescription

def thermodynamic_limit : ParadigmId :=
  mkCanonicalParadigmId .thermodynamicLimit

def infinite_volume_ssb : ParadigmId :=
  mkCanonicalParadigmId .infiniteVolumeSSB

def gauge_redundancy : ParadigmId :=
  mkCanonicalParadigmId .gaugeRedundancy

def locality_quantum_gravity : ParadigmId :=
  mkCanonicalParadigmId .localityQuantumGravity

def thermal_typicality : ParadigmId :=
  mkCanonicalParadigmId .thermalTypicality

def duality_physical_equivalence : ParadigmId :=
  mkCanonicalParadigmId .dualityPhysicalEquivalence

end PhysicsLogic.PaperLogic.Catalog.Paradigms
