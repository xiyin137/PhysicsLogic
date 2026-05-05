import PhysicsLogic.QFT.GaugeTheory.FlatConnectionsOnTori
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# SU(2) T3 Quantized Vacuum-Sector Boundary

This file supplies a concrete finite carrier for the SU(2) `T^3` quantized
vacuum-sector boundary used by the Witten-index program.

It is deliberately not a theorem that the raw classical flat-moduli quotient
has two points.  Both finite quantum sectors below project to the same
classical trivial flat connection; the missing physics is the separate
realization theorem that Witten's regulated SU(2) theory produces this
quantized sector carrier.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.SU2T3VacuumSector

open PhysicsLogic.PaperLogic
open PhysicsLogic.QFT.GaugeTheory

/-- The Mathlib special-unitary group used for the SU(2) benchmark boundary. -/
abbrev SU2GaugeGroup : Type :=
  Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The classical trivial SU(2) flat connection on the spatial three-torus. -/
noncomputable def trivialSU2FlatConnectionT3 : FlatModuliT3 SU2GaugeGroup :=
  Quotient.mk (CommutingTuple.conjugationSetoid SU2GaugeGroup 3)
    (CommutingTuple.trivial SU2GaugeGroup 3)

/-- Concrete two-sector carrier for the quantized SU(2) T3 vacuum boundary.

The projection to classical flat moduli is intentionally constant: this file
models the finite quantum-sector carrier, not a false cardinality theorem for
the classical quotient. -/
noncomputable def su2QuantizedVacuumSectorT3 :
    QuantizedVacuumSector SU2GaugeGroup 3 where
  Sector := Fin 2
  classicalFlatConnection := fun _ => trivialSU2FlatConnectionT3
  support := mkSupportId "examples.su2_t3.quantized_vacuum_sector"

/-- Concrete gauge-rank labeling for the SU(2) T3 quantized vacuum sector.

This is the SU(2) benchmark instance of the reusable gauge-domain interface:
the two quantum sectors are explicitly labeled by `Fin 2`. -/
noncomputable def su2QuantizedVacuumSectorT3_gaugeRankLabeling :
    GaugeRankSectorLabeling su2QuantizedVacuumSectorT3 2 where
  sectorEquivGaugeLabels := Equiv.refl (Fin 2)
  gaugeRank_positive := by norm_num
  support := su2QuantizedVacuumSectorT3.support

/-- Finite count certificate for the concrete SU(2) T3 quantized vacuum
sector used by the Witten-index reconstruction harness. -/
noncomputable def su2QuantizedVacuumSectorT3_count :
    QuantizedVacuumSectorCount su2QuantizedVacuumSectorT3 :=
  su2QuantizedVacuumSectorT3_gaugeRankLabeling.toCount

/-- The concrete SU(2) quantized vacuum carrier has two sectors. -/
theorem su2QuantizedVacuumSectorT3_card_eq_two :
    ∃ inst : Fintype su2QuantizedVacuumSectorT3.Sector,
      @Fintype.card su2QuantizedVacuumSectorT3.Sector inst = 2 := by
  exact
    ⟨ su2QuantizedVacuumSectorT3_count.sectorFintype,
      su2QuantizedVacuumSectorT3_count.card_eq_count ⟩

/-- The two finite quantum sectors are not being counted as two classical
flat-moduli points; both project to the same classical trivial connection. -/
theorem su2QuantizedVacuumSectorT3_classical_projection_constant
    (sector : su2QuantizedVacuumSectorT3.Sector) :
    su2QuantizedVacuumSectorT3.classicalFlatConnection sector =
      trivialSU2FlatConnectionT3 :=
  rfl

/-- The SU(2) benchmark as a rank-indexed quantized sector model.

This packages the `Fin 2` labeling together with the fact that both quantum
sectors project to the same classical flat connection. -/
noncomputable def su2QuantizedVacuumSectorT3_rankModel :
    GaugeRankQuantizedVacuumSectorModel su2QuantizedVacuumSectorT3 2 where
  labeling := su2QuantizedVacuumSectorT3_gaugeRankLabeling
  classicalBase := trivialSU2FlatConnectionT3
  classicalProjection_eq_base :=
    su2QuantizedVacuumSectorT3_classical_projection_constant
  support := su2QuantizedVacuumSectorT3.support
  labelingSupportMatches := rfl

theorem su2QuantizedVacuumSectorT3_rankModel_card_eq_two :
    letI : Fintype su2QuantizedVacuumSectorT3.Sector :=
      su2QuantizedVacuumSectorT3_rankModel.toCount.sectorFintype
    Fintype.card su2QuantizedVacuumSectorT3.Sector = 2 :=
  su2QuantizedVacuumSectorT3_rankModel.card_eq_gaugeRank

end PhysicsLogic.Examples.SU2T3VacuumSector
