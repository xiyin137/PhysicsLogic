import PhysicsLogic.QuantumInformation.InformationTheorems

/-!
# AMPS Page-Time Entropy Example

Concrete entropy snapshots for the Page-time side of the AMPS benchmark.
These examples live in the library layer rather than in the paper file, so the
paper can import a reusable theorem-bearing substrate instead of carrying the
old-black-hole condition as an unexplained flag.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.AMPSPageTime

open PhysicsLogic.QuantumInformation

theorem halfEvaporatedSnapshotPastPageTime :
    halfEvaporatedPageSnapshot.pastPageTime :=
  halfEvaporatedPageSnapshot_pastPageTime

theorem halfEvaporatedSnapshotRemainingEntropy :
    halfEvaporatedPageSnapshot.remainingEntropy = 1 :=
  halfEvaporatedPageSnapshot_remainingEntropy

theorem halfEvaporatedSnapshotRemainingEntropy_nonnegative :
    0 ≤ halfEvaporatedPageSnapshot.remainingEntropy :=
  PageEntropySnapshot.remainingEntropy_nonneg halfEvaporatedPageSnapshot

theorem pageSnapshotPastPageTimeFromHalf (snapshot : PageEntropySnapshot)
    (h_half : snapshot.radiatedEntropy ≥ snapshot.initialEntropy / 2) :
    snapshot.pastPageTime :=
  PageEntropySnapshot.pastPageTime_of_radiated_ge_half snapshot h_half

end PhysicsLogic.Examples.AMPSPageTime
