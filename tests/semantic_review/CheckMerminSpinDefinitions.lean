import PhysicsLogic.Papers.MerminWagner1966

open PhysicsLogic.Papers.MerminWagner1966

example (model : Model) (size : Nat) :
    SourceFiniteSpinAlgebraAt model size ↔
      let o := model.sourceOperatorsAt size
      ∀ site ∈ o.latticeSites,
        o.spinAt site .x * o.spinAt site .y - o.spinAt site .y * o.spinAt site .x =
          Complex.I • o.spinAt site .z ∧
        o.spinAt site .y * o.spinAt site .z - o.spinAt site .z * o.spinAt site .y =
          Complex.I • o.spinAt site .x ∧
        o.spinAt site .z * o.spinAt site .x - o.spinAt site .x * o.spinAt site .z =
          Complex.I • o.spinAt site .y ∧
        o.spinAt site .raising = o.spinAt site .x + Complex.I • o.spinAt site .y ∧
        o.spinAt site .lowering = o.spinAt site .x - Complex.I • o.spinAt site .y ∧
        o.spinAt site .x * o.spinAt site .x + o.spinAt site .y * o.spinAt site .y +
          o.spinAt site .z * o.spinAt site .z =
            Complex.ofReal (model.spin * (model.spin + 1)) • 1 ∧
        (∀ other ∈ o.latticeSites, other ≠ site → ∀ first second,
          o.spinAt site first * o.spinAt other second - o.spinAt other second * o.spinAt site first = 0) ∧
        Matrix.conjTranspose (o.spinAt site .x) = o.spinAt site .x ∧
        Matrix.conjTranspose (o.spinAt site .y) = o.spinAt site .y ∧
        Matrix.conjTranspose (o.spinAt site .z) = o.spinAt site .z := Iff.rfl
