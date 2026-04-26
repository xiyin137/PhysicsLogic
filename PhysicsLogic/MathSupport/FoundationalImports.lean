import Mathlib.CategoryTheory.Category.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.Algebra.Lie.Basic

/-!
# Foundational Mathlib Imports

Small adapters for Mathlib machinery that PhysicsLogic should use rather than
recreating as physics-specific records.  This file is intentionally thin: the
mathematics lives in Mathlib; PhysicsLogic imports and names the interfaces it
needs for physics-facing modules.
-/

namespace PhysicsLogic.MathSupport

open scoped SchwartzMap

/-- Mathlib Schwartz space used for Wightman test functions on `d`-dimensional
spacetime. -/
abbrev SchwartzTestSpace (d : ℕ) :=
  SchwartzMap (Fin d → ℝ) ℂ

/-- A carrier equipped with a Mathlib category structure.  PhysicsLogic bridge,
duality, and TQFT interfaces should eventually use this rather than informal
"category-like" records. -/
structure CategoryCarrier where
  Obj : Type u
  category : CategoryTheory.Category.{v} Obj

attribute [instance] CategoryCarrier.category

end PhysicsLogic.MathSupport
