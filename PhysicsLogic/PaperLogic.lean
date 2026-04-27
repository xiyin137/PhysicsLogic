import PhysicsLogic.PaperLogic.Basic
import PhysicsLogic.PaperLogic.Levels
import PhysicsLogic.PaperLogic.Source
import PhysicsLogic.PaperLogic.Support
import PhysicsLogic.PaperLogic.FaithfulnessLedger
import PhysicsLogic.PaperLogic.Framework
import PhysicsLogic.PaperLogic.Paradigm
import PhysicsLogic.PaperLogic.Claim
import PhysicsLogic.PaperLogic.Dependency
import PhysicsLogic.PaperLogic.Bridge
import PhysicsLogic.PaperLogic.Conflict
import PhysicsLogic.PaperLogic.Coverage
import PhysicsLogic.PaperLogic.PaperFile
import PhysicsLogic.PaperLogic.Frontier
import PhysicsLogic.PaperLogic.Catalog.Frameworks
import PhysicsLogic.PaperLogic.Catalog.Paradigms
import PhysicsLogic.PaperLogic.Catalog.Misconceptions
import PhysicsLogic.PaperLogic.Catalog.DefinitionAccuracy

/-!
# Source/Benchmark Metadata Aggregator

This directory has a legacy name: `PaperLogic`.

It is not the conceptual spine of PhysicsLogic. The paradigm-first architecture
spine lives in `PhysicsLogic.Philosophy`. This layer exists only to attach
source locators, benchmark coverage, provenance, and paper-specific dependency
metadata to tests in `PhysicsLogic.Papers`.
-/
