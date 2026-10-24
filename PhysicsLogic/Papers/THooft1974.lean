import PhysicsLogic.Paradigm.LargeParameterLimit
import PhysicsLogic.Paradigm.LargeRankLimit
import PhysicsLogic.Framework.PlanarDiagramExpansion
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of 't Hooft 1974

This module parses the planar large-rank argument in
`A Planar Diagram Theory for Strong Interactions`.

The paper's diagram evaluation, Euler counting, light-cone manipulations,
Hamiltonian reconstruction, and spectral analysis remain explicit theorem
hypotheses. The checked deductions preserve three distinctions that are
central to the paper:

* topological ordering is not a proof that the large-rank series converges;
* similarity to a string worldsheet is not equality with a string functional
  integral without an additional mesh-to-continuum bridge;
* a Hamiltonian reproducing all planar diagrams binds quarks only if its
  interacting spectrum is discrete, which the paper leaves unresolved.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.THooft1974

open PhysicsLogic.Paradigm

universe u

/--
Real-valued and finite-count content of journal p. 465, equations
(3.2)-(3.7), for one selected connected source diagram. The paper first
counts the raw g and N powers, then rewrites them through Euler topology
before taking the fixed-g-squared-N limit.
-/
structure TopologicalWeightFormulaReadout where
  rankValue : Real
  bareCouplingValue : Real
  rescaledCouplingValue : Real
  diagramWeightValue : Real
  faceCountValue : Nat
  propagatorCountValue : Nat
  vertexCountValue : Nat
  cubicVertexCountValue : Nat
  quarticVertexCountValue : Nat
  indexLoopCountValue : Nat
  quarkLoopCountValue : Nat
  handleCountValue : Nat
  rankExponentValue : Int

namespace TopologicalWeightFormulaReadout

/--
The selected rank is positive, the natural-number differences used by the
printed powers are defined without truncation, and the half-cubic count in
equation (3.6) is integral.
-/
def FormulaDomainAt
    (readout : TopologicalWeightFormulaReadout) : Prop :=
  0 < readout.rankValue ∧
    2 * readout.vertexCountValue ≤ 2 * readout.propagatorCountValue ∧
      readout.quarkLoopCountValue ≤ readout.faceCountValue ∧
        readout.cubicVertexCountValue % 2 = 0

/-- Journal p. 465: F is the sum of quark-loop and index-loop counts. -/
def FaceLoopRelationAt
    (readout : TopologicalWeightFormulaReadout) : Prop :=
  readout.faceCountValue =
    readout.quarkLoopCountValue + readout.indexLoopCountValue

/--
Journal p. 465, equation (3.3), together with the preceding definition of V:
the propagator endpoints count the cubic and quartic vertices, and V is their
sum.
-/
def EquationThreeThreeAt
    (readout : TopologicalWeightFormulaReadout) : Prop :=
  2 * readout.propagatorCountValue =
      3 * readout.cubicVertexCountValue +
        4 * readout.quarticVertexCountValue ∧
    readout.vertexCountValue =
      readout.cubicVertexCountValue + readout.quarticVertexCountValue

/--
Journal p. 465, equation (3.2): before the Euler rewrite, the connected
diagram carries one g factor per cubic vertex, two per quartic vertex, and
one N factor per closed index loop.
-/
def EquationThreeTwoAt
    (readout : TopologicalWeightFormulaReadout) : Prop :=
  readout.diagramWeightValue =
    readout.bareCouplingValue ^
        (readout.cubicVertexCountValue +
          2 * readout.quarticVertexCountValue) *
      readout.rankValue ^ readout.indexLoopCountValue

/--
Journal p. 465, equation (3.4): the same weight after replacing the vertex
power and index-loop count by P, V, F, and L.
-/
def EquationThreeFourAt
    (readout : TopologicalWeightFormulaReadout) : Prop :=
  readout.diagramWeightValue =
    readout.bareCouplingValue ^
        (2 * readout.propagatorCountValue -
          2 * readout.vertexCountValue) *
      readout.rankValue ^
        (readout.faceCountValue - readout.quarkLoopCountValue)

/-- Journal p. 465, equation (3.5): Euler's relation for the closed surface. -/
def EquationThreeFiveAt
    (readout : TopologicalWeightFormulaReadout) : Prop :=
  (readout.faceCountValue : Int) -
      (readout.propagatorCountValue : Int) +
      (readout.vertexCountValue : Int) =
    2 - 2 * (readout.handleCountValue : Int)

/--
Journal p. 465, equation (3.6): the Euler rewrite isolates the topological
rank exponent 2 - 2H - L while retaining the cubic/quartic power of g^2 N.
-/
def EquationThreeSixAt
    (readout : TopologicalWeightFormulaReadout) : Prop :=
  readout.rankExponentValue =
      2 - 2 * (readout.handleCountValue : Int) -
        (readout.quarkLoopCountValue : Int) ∧
    readout.diagramWeightValue =
      (readout.bareCouplingValue ^ 2 * readout.rankValue) ^
          (readout.cubicVertexCountValue / 2 +
            readout.quarticVertexCountValue) *
        readout.rankValue ^ readout.rankExponentValue

/--
Journal p. 465, pointwise algebraic part of equation (3.7): the selected
rescaled coupling is the combination g^2 N. The actual N-to-infinity and
g-to-zero clauses remain separate in `THooftLargeRankTrajectory`.
-/
def EquationThreeSevenAt
    (readout : TopologicalWeightFormulaReadout) : Prop :=
  readout.rescaledCouplingValue =
    readout.bareCouplingValue ^ 2 * readout.rankValue

def SourceFormulaAt
    (readout : TopologicalWeightFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.FaceLoopRelationAt ∧
      readout.EquationThreeThreeAt ∧
        readout.EquationThreeTwoAt ∧
          readout.EquationThreeFourAt ∧
            readout.EquationThreeFiveAt ∧
              readout.EquationThreeSixAt ∧
                readout.EquationThreeSevenAt

/--
For H = 0 and one quark boundary, equation (3.6) leaves exactly one positive
power of N. This is the selected hadronic leading topology before any claim
that the full series converges.
-/
theorem equation_three_six_specializes_to_planar_one_boundary_weight
    (readout : TopologicalWeightFormulaReadout)
    (formulas : readout.SourceFormulaAt)
    (planar : readout.handleCountValue = 0)
    (oneBoundary : readout.quarkLoopCountValue = 1) :
    readout.diagramWeightValue =
      (readout.bareCouplingValue ^ 2 * readout.rankValue) ^
          (readout.cubicVertexCountValue / 2 +
            readout.quarticVertexCountValue) *
        readout.rankValue := by
  rcases formulas with ⟨_, _, _, _, _, _, equationThreeSix, _⟩
  rcases equationThreeSix with ⟨rankExponent, weight⟩
  rw [planar, oneBoundary] at rankExponent
  norm_num at rankExponent
  rw [rankExponent] at weight
  simpa using weight

/--
Equation (3.7) is not a slogan: it rewrites the exact equation-(3.6) factor
into the selected rescaled-coupling value.
-/
theorem equations_three_six_and_three_seven_rewrite_fixed_rescaled_weight
    (readout : TopologicalWeightFormulaReadout)
    (formulas : readout.SourceFormulaAt) :
    readout.diagramWeightValue =
      readout.rescaledCouplingValue ^
          (readout.cubicVertexCountValue / 2 +
            readout.quarticVertexCountValue) *
        readout.rankValue ^ readout.rankExponentValue := by
  rcases formulas with ⟨_, _, _, _, _, _, equationThreeSix,
    equationThreeSeven⟩
  rcases equationThreeSix with ⟨_, weight⟩
  unfold EquationThreeSevenAt at equationThreeSeven
  rw [← equationThreeSeven] at weight
  exact weight

namespace Countermodels

/--
Equations (3.2), (3.4), (3.5), and (3.7) can all hold while the vertex/dot
count (3.3) fails; then the topological weight (3.6) is not forced. This
keeps the combinatorial count as a real premise rather than a label.
-/
def missingVertexDotCount : TopologicalWeightFormulaReadout where
  rankValue := 2
  bareCouplingValue := 1
  rescaledCouplingValue := 2
  diagramWeightValue := 2
  faceCountValue := 2
  propagatorCountValue := 0
  vertexCountValue := 0
  cubicVertexCountValue := 0
  quarticVertexCountValue := 1
  indexLoopCountValue := 1
  quarkLoopCountValue := 1
  handleCountValue := 0
  rankExponentValue := 1

theorem
    equations_three_two_four_five_and_seven_do_not_supply_three_six_without_vertex_dot_count :
    missingVertexDotCount.FormulaDomainAt ∧
      missingVertexDotCount.FaceLoopRelationAt ∧
        missingVertexDotCount.EquationThreeTwoAt ∧
          missingVertexDotCount.EquationThreeFourAt ∧
            missingVertexDotCount.EquationThreeFiveAt ∧
              missingVertexDotCount.EquationThreeSevenAt ∧
                ¬missingVertexDotCount.EquationThreeThreeAt ∧
                  ¬missingVertexDotCount.EquationThreeSixAt := by
  norm_num [FormulaDomainAt, FaceLoopRelationAt, EquationThreeTwoAt,
    EquationThreeFourAt, EquationThreeFiveAt, EquationThreeSevenAt,
    EquationThreeThreeAt, EquationThreeSixAt, missingVertexDotCount]

end Countermodels

end TopologicalWeightFormulaReadout

structure THooftTypes where
  GaugeTheory : Type u
  Source : Type u
  Diagram : Type u
  Regime : Type u
  Observable : Type u
  Coupling : Type u
  Hamiltonian : Type u
  Spectrum : Type u
  StringDescription : Type u

structure PlanarGaugeFramework (T : THooftTypes) where
  rankIndexedTheory : Nat → T.GaugeTheory
  planarLimitDescription : T.GaugeTheory
  bareCouplingAt : Nat → T.Coupling
  rescaledCouplingAt : Nat → T.Coupling
  fixedRescaledCoupling : T.Coupling
  rankRealValueAt : Nat → Real
  bareCouplingRealValueAt : T.Coupling → Real
  rescaledCouplingRealValueAt : T.Coupling → Real
  diagramWeightRealValueAt : Nat → T.Diagram → Real
  selectedRegime : T.Regime
  hadronicObservable : T.Observable
  selectedSource : T.Source
  selectedPlanarDiagram : T.Diagram
  selectedFiniteRankTheory : T.GaugeTheory
  selectedStringDescription : T.StringDescription

  observableIn : T.Observable → T.Regime → Prop
  diagramContributesTo :
    T.Diagram → T.GaugeTheory → T.Observable → Prop
  diagramSuppressedAtRank :
    Nat → T.Diagram → T.Observable → Prop

  uNGaugeTheory : Nat → T.GaugeTheory → Prop
  localColorGaugeSymmetry : T.GaugeTheory → Prop
  observerColorBlind : T.Source → Prop
  gaugeInvariantSource : T.Source → Prop
  sourceCouplesToQuarkCurrent : T.Source → Prop
  connectedDiagram : T.Diagram → Prop
  diagramHasSource : T.Diagram → T.Source → Prop
  indexLinesContinueThroughSource : T.Diagram → Prop
  eachClosedIndexLoopContributesRank : T.Diagram → Prop
  verticesNormalizedAtFixedRescaledCoupling : T.Diagram → Prop

  faceCount : T.Diagram → Nat
  propagatorCount : T.Diagram → Nat
  vertexCount : T.Diagram → Nat
  cubicVertexCount : T.Diagram → Nat
  quarticVertexCount : T.Diagram → Nat
  indexLoopCount : T.Diagram → Nat
  handleCount : T.Diagram → Nat
  quarkLoopCount : T.Diagram → Nat
  diagramRankExponent : T.Diagram → Int
  diagramHasIndexSurface : T.Diagram → Prop
  planarDiagram : T.Diagram → Prop
  quarksLieOnBoundary : T.Diagram → Prop
  nonplanarSuppressedByTwoRankPowers :
    T.Diagram → T.Observable → Prop
  additionalQuarkBoundarySuppressedByOneRankPower :
    T.Diagram → T.Observable → Prop
  leadingHadronicDiagramAt :
    Nat → T.Diagram → T.Observable → Prop

  rankTendsToInfinity : T.Regime → Prop
  bareCouplingTendsToZero : T.Regime → Prop
  simpleBareCouplingExpansionFailsForSpectrum : T.GaugeTheory → Prop
  oneOverRankMayOrganizeFiniteRankPhysics : T.GaugeTheory → Prop

  oneOverRankActsAsDualCoupling : T.Regime → Prop
  meshPartitionedSurface : T.Diagram → Prop
  continuousStringWorldsheet : T.StringDescription → Prop
  meshToContinuumBridge : T.Diagram → T.StringDescription → Prop
  dualStringApproximation :
    T.GaugeTheory → T.StringDescription → Prop

  positiveExternalMomentaAdjacent : T.Diagram → Prop
  lightConeCoordinatesChosen : T.Diagram → Prop
  propagatorsBecomeSurfaceBlocks : T.Diagram → Prop
  loopsBecomeVerticalLines : T.Diagram → Prop
  verticesBecomeHorizontalLines : T.Diagram → Prop
  transverseIntegralsBecomeGaussian : T.Diagram → Prop
  blockSurfaceSumEqualsPlanarDiagramSum : T.Diagram → Prop

  freeHamiltonian : T.Hamiltonian
  interactionHamiltonian : T.Hamiltonian
  planarHamiltonian : T.Hamiltonian
  freePartOf : T.Hamiltonian → T.Hamiltonian → Prop
  interactionPartOf : T.Hamiltonian → T.Hamiltonian → Prop
  freePartReproducesPropagators : T.Hamiltonian → Prop
  interactionCreatesAndAnnihilatesLoops : T.Hamiltonian → Prop
  interactionPartReproducesVertices : T.Hamiltonian → Prop
  evolutionReproducesAllPlanarDiagrams : T.Hamiltonian → Prop

  quarkAntiquarkSectorSelected : T.Hamiltonian → Prop
  spectrumOf : T.Hamiltonian → T.Spectrum
  discreteSpectrum : T.Spectrum → Prop
  quarksInseparable : T.Hamiltonian → Prop
  particlesCondenseIntoString : T.Hamiltonian → Prop
  satisfactoryBoundQuarkTheoryEstablished : T.GaugeTheory → Prop
  baryonExpansionControlled : T.GaugeTheory → Prop

namespace PlanarGaugeFramework

variable {T : THooftTypes}

def HadronicSector
    (framework : PlanarGaugeFramework T) (observable : T.Observable) : Prop :=
  observable = framework.hadronicObservable

def toLargeRankContext
    (framework : PlanarGaugeFramework T) :
    LargeRankLimit.LargeRankContext
      Nat T.GaugeTheory T.Coupling T.Regime T.Observable T.Diagram where
  family := framework.rankIndexedTheory
  rescaledCoupling := framework.rescaledCouplingAt
  observableIn := framework.observableIn
  contributesTo := framework.diagramContributesTo
  leadingTopology := framework.planarDiagram
  suppressedAtRank := framework.diagramSuppressedAtRank

def RankIndexedFamilyVaries
    (framework : PlanarGaugeFramework T) : Prop :=
  framework.toLargeRankContext.toLargeParameterContext.FamilyVaries

def HadronicObservableAvailable
    (framework : PlanarGaugeFramework T) : Prop :=
  framework.observableIn
    framework.hadronicObservable framework.selectedRegime

def topologicalWeightFormulaReadoutAt
    (framework : PlanarGaugeFramework T)
    (rank : Nat) (diagram : T.Diagram) : TopologicalWeightFormulaReadout where
  rankValue := framework.rankRealValueAt rank
  bareCouplingValue :=
    framework.bareCouplingRealValueAt (framework.bareCouplingAt rank)
  rescaledCouplingValue :=
    framework.rescaledCouplingRealValueAt (framework.rescaledCouplingAt rank)
  diagramWeightValue := framework.diagramWeightRealValueAt rank diagram
  faceCountValue := framework.faceCount diagram
  propagatorCountValue := framework.propagatorCount diagram
  vertexCountValue := framework.vertexCount diagram
  cubicVertexCountValue := framework.cubicVertexCount diagram
  quarticVertexCountValue := framework.quarticVertexCount diagram
  indexLoopCountValue := framework.indexLoopCount diagram
  quarkLoopCountValue := framework.quarkLoopCount diagram
  handleCountValue := framework.handleCount diagram
  rankExponentValue := framework.diagramRankExponent diagram

/-- Figure 4(b) supplies an actual nonplanar higher-order diagram. -/
def NonleadingHadronicContributionWitness
    (framework : PlanarGaugeFramework T) : Prop :=
  exists rank diagram,
    framework.diagramContributesTo
        diagram (framework.rankIndexedTheory rank)
          framework.hadronicObservable /\
      ¬framework.planarDiagram diagram

/--
Figure 4(a) supplies an actual higher-order fermion-loop contribution. The
shared planar-selection route keeps it distinct from the nonplanar
figure-4(b) correction because the two effects cost different rank powers.
-/
def AdditionalBoundaryHadronicContributionWitness
    (framework : PlanarGaugeFramework T) : Prop :=
  exists rank diagram,
    framework.diagramContributesTo
        diagram (framework.rankIndexedTheory rank)
          framework.hadronicObservable /\
      1 < framework.quarkLoopCount diagram

theorem rank_family_and_hadronic_observable_realize_shared_setup
    (framework : PlanarGaugeFramework T)
    (varies : framework.RankIndexedFamilyVaries)
    (observable : framework.HadronicObservableAvailable) :
    framework.toLargeRankContext.toLargeParameterContext
      |>.LargeParameterSetupAt
        framework.selectedRegime framework.HadronicSector := by
  exact
    ⟨varies,
      ⟨framework.hadronicObservable, rfl, observable⟩⟩

theorem nonleading_diagram_realizes_shared_contribution_witness
    (framework : PlanarGaugeFramework T)
    (observable : framework.HadronicObservableAvailable)
    (witness : framework.NonleadingHadronicContributionWitness) :
    framework.toLargeRankContext.toAsymptoticContributionContext
      |>.HasRelevantNonleadingContributionAt
        framework.selectedRegime framework.HadronicSector := by
  obtain ⟨rank, diagram, contributes, nonplanar⟩ := witness
  exact
    ⟨diagram, framework.hadronicObservable, rfl, observable,
      ⟨rank, contributes⟩, nonplanar⟩

def GaugeInvariantCountingSetup
    (framework : PlanarGaugeFramework T)
    (source : T.Source) (diagram : T.Diagram) : Prop :=
  framework.observerColorBlind source ∧
    framework.gaugeInvariantSource source ∧
      framework.connectedDiagram diagram ∧
        framework.diagramHasSource diagram source

def IndexLineCalculation
    (framework : PlanarGaugeFramework T)
    (source : T.Source) (diagram : T.Diagram) : Prop :=
  framework.GaugeInvariantCountingSetup source diagram →
    framework.indexLinesContinueThroughSource diagram ∧
      framework.eachClosedIndexLoopContributesRank diagram

theorem gauge_invariant_sources_make_index_counting_available
    (framework : PlanarGaugeFramework T)
    (source : T.Source) (diagram : T.Diagram)
    (setup : framework.GaugeInvariantCountingSetup source diagram)
    (calculation : framework.IndexLineCalculation source diagram) :
    framework.indexLinesContinueThroughSource diagram ∧
      framework.eachClosedIndexLoopContributesRank diagram :=
  calculation setup

def EulerSurfaceRelation
    (framework : PlanarGaugeFramework T) (diagram : T.Diagram) : Prop :=
  (framework.faceCount diagram : Int) -
      (framework.propagatorCount diagram : Int) +
      (framework.vertexCount diagram : Int) =
    2 - 2 * (framework.handleCount diagram : Int)

def TopologicalRankFormula
    (framework : PlanarGaugeFramework T) (diagram : T.Diagram) : Prop :=
  framework.diagramRankExponent diagram =
    2 - 2 * (framework.handleCount diagram : Int) -
      (framework.quarkLoopCount diagram : Int)

theorem topological_weight_formula_retains_rank_exponent
    (framework : PlanarGaugeFramework T)
    (diagram : T.Diagram) (rank : Nat)
    (formula :
      (framework.topologicalWeightFormulaReadoutAt rank diagram).SourceFormulaAt) :
    framework.TopologicalRankFormula diagram := by
  rcases formula with ⟨_, _, _, _, _, _, equationThreeSix, _⟩
  simpa [TopologicalRankFormula, topologicalWeightFormulaReadoutAt] using
    equationThreeSix.1

def TopologicalCountingSetup
    (framework : PlanarGaugeFramework T)
    (source : T.Source) (diagram : T.Diagram) : Prop :=
  framework.GaugeInvariantCountingSetup source diagram ∧
    framework.indexLinesContinueThroughSource diagram ∧
      framework.eachClosedIndexLoopContributesRank diagram ∧
        framework.diagramHasIndexSurface diagram ∧
          framework.EulerSurfaceRelation diagram

def TopologicalWeightCalculation
    (framework : PlanarGaugeFramework T)
    (source : T.Source) (diagram : T.Diagram) : Prop :=
  framework.TopologicalCountingSetup source diagram →
    ∀ rank,
      (framework.topologicalWeightFormulaReadoutAt rank diagram).SourceFormulaAt

theorem euler_counting_orders_diagrams_by_surface_topology
    (framework : PlanarGaugeFramework T)
    (source : T.Source) (diagram : T.Diagram)
    (setup : framework.GaugeInvariantCountingSetup source diagram)
    (indexCalculation : framework.IndexLineCalculation source diagram)
    (surface : framework.diagramHasIndexSurface diagram)
    (euler : framework.EulerSurfaceRelation diagram)
    (weightCalculation :
      framework.TopologicalWeightCalculation source diagram) :
    framework.TopologicalRankFormula diagram := by
  have indexData :=
    framework.gauge_invariant_sources_make_index_counting_available
      source diagram setup indexCalculation
  have formula :=
    weightCalculation ⟨setup, indexData.1, indexData.2, surface, euler⟩ 1
  exact
    framework.topological_weight_formula_retains_rank_exponent
      diagram 1 formula

def TopologicalClassification
    (framework : PlanarGaugeFramework T) : Prop :=
  ∀ source diagram,
    framework.GaugeInvariantCountingSetup source diagram →
      framework.diagramHasIndexSurface diagram →
        framework.EulerSurfaceRelation diagram →
          framework.TopologicalRankFormula diagram

def UniversalIndexSurfaceCalculation
    (framework : PlanarGaugeFramework T) : Prop :=
  ∀ source diagram,
    framework.GaugeInvariantCountingSetup source diagram →
      framework.indexLinesContinueThroughSource diagram ∧
        framework.eachClosedIndexLoopContributesRank diagram ∧
          framework.diagramHasIndexSurface diagram ∧
            framework.EulerSurfaceRelation diagram

def UniversalTopologicalWeightCalculation
    (framework : PlanarGaugeFramework T) : Prop :=
  ∀ source diagram,
    framework.TopologicalCountingSetup source diagram →
      ∀ rank,
        (framework.topologicalWeightFormulaReadoutAt rank diagram).SourceFormulaAt

def UniversalTopologicalWeightSourceFormulaAt
    (framework : PlanarGaugeFramework T) : Prop :=
  framework.UniversalTopologicalWeightCalculation

theorem
    universal_topological_weight_calculation_retains_equations_three_two_through_three_seven
    (framework : PlanarGaugeFramework T)
    (calculation : framework.UniversalTopologicalWeightCalculation) :
    framework.UniversalTopologicalWeightSourceFormulaAt :=
  calculation

theorem index_surface_and_euler_counting_classify_all_source_diagrams
    (framework : PlanarGaugeFramework T)
    (surfaceCalculation : framework.UniversalIndexSurfaceCalculation)
    (weightCalculation : framework.UniversalTopologicalWeightCalculation) :
    framework.TopologicalClassification := by
  intro source diagram setup surface euler
  have counted := surfaceCalculation source diagram setup
  have formula :=
    weightCalculation source diagram
      ⟨setup, counted.1, counted.2.1, surface, euler⟩ 1
  exact
    framework.topological_weight_formula_retains_rank_exponent
      diagram 1 formula

def THooftLargeRankTrajectory
    (framework : PlanarGaugeFramework T) : Prop :=
  (∀ rank,
      framework.rescaledCouplingAt rank =
        framework.fixedRescaledCoupling) ∧
    framework.rankTendsToInfinity framework.selectedRegime ∧
      framework.bareCouplingTendsToZero framework.selectedRegime

theorem fixed_rescaled_coupling_realizes_shared_large_rank_trajectory
    (framework : PlanarGaugeFramework T)
    (trajectory : framework.THooftLargeRankTrajectory) :
    framework.toLargeRankContext.HoldsRescaledCouplingFixed
      framework.fixedRescaledCoupling :=
  trajectory.1

/--
The pointwise equation-(3.7) formula and the separate limiting trajectory
meet here: once the selected coupling object is fixed along the trajectory,
equation (3.6) has the same real rescaled-coupling coefficient at every rank.
-/
theorem topological_weight_formula_and_trajectory_retain_fixed_rescaled_weight
    (framework : PlanarGaugeFramework T)
    (source : T.Source) (diagram : T.Diagram)
    (setup : framework.TopologicalCountingSetup source diagram)
    (weightCalculation :
      framework.TopologicalWeightCalculation source diagram)
    (trajectory : framework.THooftLargeRankTrajectory) :
    ∀ rank,
      (framework.topologicalWeightFormulaReadoutAt rank diagram).diagramWeightValue =
        framework.rescaledCouplingRealValueAt
            framework.fixedRescaledCoupling ^
          (framework.cubicVertexCount diagram / 2 +
            framework.quarticVertexCount diagram) *
        framework.rankRealValueAt rank ^
          framework.diagramRankExponent diagram := by
  intro rank
  have formula := weightCalculation setup rank
  have weight :=
    TopologicalWeightFormulaReadout.equations_three_six_and_three_seven_rewrite_fixed_rescaled_weight
      (framework.topologicalWeightFormulaReadoutAt rank diagram) formula
  simpa [topologicalWeightFormulaReadoutAt, trajectory.1 rank] using weight

def PlanarDominanceCalculation
    (framework : PlanarGaugeFramework T) : Prop :=
  framework.THooftLargeRankTrajectory →
    framework.TopologicalClassification →
      framework.toLargeRankContext.TopologicalDominanceInSector
          framework.selectedRegime framework.HadronicSector ∧
        (∀ rank diagram,
          framework.diagramContributesTo
              diagram (framework.rankIndexedTheory rank)
                framework.hadronicObservable →
            framework.diagramHasSource diagram framework.selectedSource →
              framework.sourceCouplesToQuarkCurrent framework.selectedSource →
                framework.leadingHadronicDiagramAt
                    rank diagram framework.hadronicObservable →
                  framework.handleCount diagram = 0 ∧
                    framework.quarkLoopCount diagram = 1 ∧
                      framework.planarDiagram diagram ∧
                        framework.quarksLieOnBoundary diagram) ∧
          (∀ diagram,
            ¬framework.planarDiagram diagram →
              framework.nonplanarSuppressedByTwoRankPowers
                diagram framework.hadronicObservable) ∧
            (∀ diagram,
              1 < framework.quarkLoopCount diagram →
                framework.additionalQuarkBoundarySuppressedByOneRankPower
                  diagram framework.hadronicObservable) ∧
              ∀ rank diagram,
                framework.diagramContributesTo
                    diagram (framework.rankIndexedTheory rank)
                      framework.hadronicObservable →
                  framework.planarDiagram diagram →
                    framework.quarkLoopCount diagram = 1 →
                      framework.quarksLieOnBoundary diagram →
                        framework.leadingHadronicDiagramAt
                          rank diagram framework.hadronicObservable

theorem topological_suppression_realizes_shared_large_rank_dominance
    (framework : PlanarGaugeFramework T)
    (trajectory : framework.THooftLargeRankTrajectory)
    (classification : framework.TopologicalClassification)
    (calculation : framework.PlanarDominanceCalculation) :
    framework.toLargeRankContext.TopologicalDominanceInSector
      framework.selectedRegime framework.HadronicSector :=
  (calculation trajectory classification).1

theorem topological_suppression_realizes_shared_asymptotic_organization
    (framework : PlanarGaugeFramework T)
    (varies : framework.RankIndexedFamilyVaries)
    (observable : framework.HadronicObservableAvailable)
    (trajectory : framework.THooftLargeRankTrajectory)
    (classification : framework.TopologicalClassification)
    (calculation : framework.PlanarDominanceCalculation)
    (witness : framework.NonleadingHadronicContributionWitness) :
    framework.toLargeRankContext.FixedCouplingAsymptoticallyOrganizedAt
      framework.fixedRescaledCoupling
        framework.selectedRegime framework.HadronicSector := by
  have fixed :=
    framework.fixed_rescaled_coupling_realizes_shared_large_rank_trajectory
      trajectory
  have setup :=
    framework.rank_family_and_hadronic_observable_realize_shared_setup
      varies observable
  have contributionWitness :=
    framework.nonleading_diagram_realizes_shared_contribution_witness
      observable witness
  have dominance :=
    framework.topological_suppression_realizes_shared_large_rank_dominance
      trajectory classification calculation
  exact
    _root_.PhysicsLogic.Paradigm.LargeRankLimit.fixed_coupling_setup_witness_and_topological_dominance_establish_asymptotic_organization
      framework.toLargeRankContext framework.fixedRescaledCoupling
        framework.selectedRegime framework.HadronicSector fixed setup
          contributionWitness dominance

def SelectedLeadingDiagramSetup
    (framework : PlanarGaugeFramework T) (rank : Nat) : Prop :=
  framework.diagramContributesTo
      framework.selectedPlanarDiagram (framework.rankIndexedTheory rank)
        framework.hadronicObservable ∧
    framework.diagramHasSource
        framework.selectedPlanarDiagram framework.selectedSource ∧
      framework.sourceCouplesToQuarkCurrent framework.selectedSource ∧
        framework.leadingHadronicDiagramAt
          rank framework.selectedPlanarDiagram framework.hadronicObservable

def SelectedPlanarLeadingResult
    (framework : PlanarGaugeFramework T) : Prop :=
  framework.toLargeRankContext.HoldsRescaledCouplingFixed
      framework.fixedRescaledCoupling ∧
    framework.toLargeRankContext.TopologicalDominanceInSector
      framework.selectedRegime framework.HadronicSector ∧
      framework.handleCount framework.selectedPlanarDiagram = 0 ∧
        framework.quarkLoopCount framework.selectedPlanarDiagram = 1 ∧
          framework.planarDiagram framework.selectedPlanarDiagram ∧
            framework.quarksLieOnBoundary framework.selectedPlanarDiagram

theorem fixed_rescaled_coupling_selects_planar_hadronic_leading_order
    (framework : PlanarGaugeFramework T)
    (rank : Nat) (diagram : T.Diagram)
    (trajectory : framework.THooftLargeRankTrajectory)
    (classification : framework.TopologicalClassification)
    (calculation : framework.PlanarDominanceCalculation)
    (contributes :
      framework.diagramContributesTo
        diagram (framework.rankIndexedTheory rank)
          framework.hadronicObservable)
    (hasSource :
      framework.diagramHasSource diagram framework.selectedSource)
    (quarkSource :
      framework.sourceCouplesToQuarkCurrent framework.selectedSource)
    (leading :
      framework.leadingHadronicDiagramAt
        rank diagram framework.hadronicObservable) :
    framework.toLargeRankContext.HoldsRescaledCouplingFixed
        framework.fixedRescaledCoupling ∧
      framework.toLargeRankContext.TopologicalDominanceInSector
        framework.selectedRegime framework.HadronicSector ∧
      framework.handleCount diagram = 0 ∧
        framework.quarkLoopCount diagram = 1 ∧
          framework.planarDiagram diagram ∧
            framework.quarksLieOnBoundary diagram := by
  have result := calculation trajectory classification
  have leadingResult :=
    result.2.1 rank diagram contributes hasSource quarkSource leading
  exact
    ⟨framework.fixed_rescaled_coupling_realizes_shared_large_rank_trajectory
        trajectory,
      result.1, leadingResult⟩

theorem selected_hadronic_diagram_is_planar_at_leading_order
    (framework : PlanarGaugeFramework T)
    (rank : Nat)
    (trajectory : framework.THooftLargeRankTrajectory)
    (classification : framework.TopologicalClassification)
    (calculation : framework.PlanarDominanceCalculation)
    (setup : framework.SelectedLeadingDiagramSetup rank) :
    framework.SelectedPlanarLeadingResult :=
  framework.fixed_rescaled_coupling_selects_planar_hadronic_leading_order
    rank framework.selectedPlanarDiagram trajectory classification calculation
      setup.1 setup.2.1 setup.2.2.1 setup.2.2.2

def DualComparisonCalculation
    (framework : PlanarGaugeFramework T) : Prop :=
  framework.TopologicalClassification →
    framework.oneOverRankActsAsDualCoupling framework.selectedRegime ∧
      (framework.meshToContinuumBridge
          framework.selectedPlanarDiagram
            framework.selectedStringDescription →
        framework.dualStringApproximation
          framework.planarLimitDescription
            framework.selectedStringDescription)

theorem rank_expansion_has_dual_topology_but_string_limit_is_conditional
    (framework : PlanarGaugeFramework T)
    (classification : framework.TopologicalClassification)
    (mesh :
      framework.meshPartitionedSurface framework.selectedPlanarDiagram)
    (calculation : framework.DualComparisonCalculation) :
    framework.oneOverRankActsAsDualCoupling framework.selectedRegime ∧
      framework.meshPartitionedSurface framework.selectedPlanarDiagram ∧
        (framework.meshToContinuumBridge
            framework.selectedPlanarDiagram
              framework.selectedStringDescription →
          framework.dualStringApproximation
            framework.planarLimitDescription
              framework.selectedStringDescription) := by
  have result := calculation classification
  exact ⟨result.1, mesh, result.2⟩

def LightConeLocalSetup
    (framework : PlanarGaugeFramework T) (diagram : T.Diagram) : Prop :=
  framework.positiveExternalMomentaAdjacent diagram ∧
    framework.lightConeCoordinatesChosen diagram

def LightConeBlockCalculation
    (framework : PlanarGaugeFramework T) (diagram : T.Diagram) : Prop :=
  framework.planarDiagram diagram →
    framework.LightConeLocalSetup diagram →
      framework.propagatorsBecomeSurfaceBlocks diagram ∧
        framework.loopsBecomeVerticalLines diagram ∧
          framework.verticesBecomeHorizontalLines diagram ∧
            framework.transverseIntegralsBecomeGaussian diagram ∧
              framework.blockSurfaceSumEqualsPlanarDiagramSum diagram

def PlanarBlockSurfaceRepresentation
    (framework : PlanarGaugeFramework T) (diagram : T.Diagram) : Prop :=
  framework.planarDiagram diagram ∧
    framework.LightConeLocalSetup diagram ∧
      framework.propagatorsBecomeSurfaceBlocks diagram ∧
        framework.loopsBecomeVerticalLines diagram ∧
          framework.verticesBecomeHorizontalLines diagram ∧
            framework.transverseIntegralsBecomeGaussian diagram ∧
              framework.blockSurfaceSumEqualsPlanarDiagramSum diagram

theorem light_cone_coordinates_turn_planar_diagrams_into_gaussian_block_surfaces
    (framework : PlanarGaugeFramework T) (diagram : T.Diagram)
    (planar : framework.planarDiagram diagram)
    (setup : framework.LightConeLocalSetup diagram)
    (calculation : framework.LightConeBlockCalculation diagram) :
    framework.PlanarBlockSurfaceRepresentation diagram := by
  have result := calculation planar setup
  exact ⟨planar, setup, result⟩

def PlanarHamiltonianLocalSetup
    (framework : PlanarGaugeFramework T) : Prop :=
  framework.freePartOf
      framework.freeHamiltonian framework.planarHamiltonian ∧
    framework.interactionPartOf
      framework.interactionHamiltonian framework.planarHamiltonian

def HamiltonianReconstructionCalculation
    (framework : PlanarGaugeFramework T) : Prop :=
  framework.PlanarBlockSurfaceRepresentation
      framework.selectedPlanarDiagram →
    framework.PlanarHamiltonianLocalSetup →
      framework.freePartReproducesPropagators framework.freeHamiltonian ∧
        framework.interactionCreatesAndAnnihilatesLoops
            framework.interactionHamiltonian ∧
          framework.interactionPartReproducesVertices
              framework.interactionHamiltonian ∧
            framework.evolutionReproducesAllPlanarDiagrams
              framework.planarHamiltonian

def PlanarHamiltonianEstablished
    (framework : PlanarGaugeFramework T) : Prop :=
  framework.PlanarBlockSurfaceRepresentation
      framework.selectedPlanarDiagram ∧
    framework.PlanarHamiltonianLocalSetup ∧
      framework.freePartReproducesPropagators framework.freeHamiltonian ∧
        framework.interactionCreatesAndAnnihilatesLoops
            framework.interactionHamiltonian ∧
          framework.interactionPartReproducesVertices
              framework.interactionHamiltonian ∧
            framework.evolutionReproducesAllPlanarDiagrams
              framework.planarHamiltonian

theorem free_and_interaction_hamiltonians_reproduce_planar_diagram_evolution
    (framework : PlanarGaugeFramework T)
    (blockRepresentation :
      framework.PlanarBlockSurfaceRepresentation
        framework.selectedPlanarDiagram)
    (setup : framework.PlanarHamiltonianLocalSetup)
    (calculation : framework.HamiltonianReconstructionCalculation) :
    framework.PlanarHamiltonianEstablished := by
  have result := calculation blockRepresentation setup
  exact ⟨blockRepresentation, setup, result⟩

def BindingInterpretationBridge
    (framework : PlanarGaugeFramework T) : Prop :=
  framework.quarkAntiquarkSectorSelected framework.planarHamiltonian →
    framework.evolutionReproducesAllPlanarDiagrams framework.planarHamiltonian →
      framework.discreteSpectrum
          (framework.spectrumOf framework.planarHamiltonian) →
        framework.quarksInseparable framework.planarHamiltonian ∧
          framework.particlesCondenseIntoString framework.planarHamiltonian

def ProgramScopeAssessment
    (framework : PlanarGaugeFramework T) : Prop :=
  ¬framework.satisfactoryBoundQuarkTheoryEstablished
      framework.selectedFiniteRankTheory ∧
    ¬framework.baryonExpansionControlled
        framework.selectedFiniteRankTheory ∧
      framework.simpleBareCouplingExpansionFailsForSpectrum
          framework.selectedFiniteRankTheory ∧
        framework.oneOverRankMayOrganizeFiniteRankPhysics
          framework.selectedFiniteRankTheory

theorem discrete_planar_hamiltonian_spectrum_would_bind_quarks_but_remains_open
    (framework : PlanarGaugeFramework T)
    (established : framework.PlanarHamiltonianEstablished)
    (quarkSector :
      framework.quarkAntiquarkSectorSelected framework.planarHamiltonian)
    (bridge : framework.BindingInterpretationBridge)
    (scope : framework.ProgramScopeAssessment) :
    (framework.discreteSpectrum
        (framework.spectrumOf framework.planarHamiltonian) →
      framework.quarksInseparable framework.planarHamiltonian ∧
        framework.particlesCondenseIntoString framework.planarHamiltonian) ∧
      ¬framework.satisfactoryBoundQuarkTheoryEstablished
          framework.selectedFiniteRankTheory ∧
        ¬framework.baryonExpansionControlled
            framework.selectedFiniteRankTheory ∧
          framework.simpleBareCouplingExpansionFailsForSpectrum
              framework.selectedFiniteRankTheory ∧
            framework.oneOverRankMayOrganizeFiniteRankPhysics
              framework.selectedFiniteRankTheory := by
  constructor
  · exact bridge quarkSector established.2.2.2.2.2
  · exact scope

open PhysicsLogic.Framework

/--
Typed provenance for the pp. 467-470 double-line surface-counting route.
The token names the source argument but carries no proof.
-/
inductive THooftPlanarSelectionDerivation where
  | indexSurfaceCountingAndPlanarDominance
deriving DecidableEq, Repr

/--
The source token obtains exactly when the paper-local counting setup,
topological calculation, correction witnesses, and selected planar candidate
are all available. This relation is proposition-valued and stores no proof in
the token itself.
-/
def thooftPlanarSelectionDerivationObtains
    (framework : PlanarGaugeFramework T) :
    THooftPlanarSelectionDerivation -> Prop
  | .indexSurfaceCountingAndPlanarDominance =>
      framework.GaugeInvariantCountingSetup
          framework.selectedSource framework.selectedPlanarDiagram /\
        framework.IndexLineCalculation
          framework.selectedSource framework.selectedPlanarDiagram /\
        framework.diagramHasIndexSurface framework.selectedPlanarDiagram /\
        framework.verticesNormalizedAtFixedRescaledCoupling
          framework.selectedPlanarDiagram /\
        framework.observableIn
          framework.hadronicObservable framework.selectedRegime /\
        (forall rank,
          framework.diagramContributesTo
            framework.selectedPlanarDiagram
              (framework.rankIndexedTheory rank)
                framework.hadronicObservable) /\
        framework.THooftLargeRankTrajectory /\
        framework.TopologicalClassification /\
        framework.PlanarDominanceCalculation /\
        framework.NonleadingHadronicContributionWitness /\
        framework.AdditionalBoundaryHadronicContributionWitness /\
        framework.planarDiagram framework.selectedPlanarDiagram /\
        framework.quarkLoopCount framework.selectedPlanarDiagram = 1 /\
        framework.quarksLieOnBoundary framework.selectedPlanarDiagram

/--
The shared component keeps only the repeated double-line selection route.
The Euler formula, light-cone construction, planar Hamiltonian, and binding
discussion remain in this paper-local framework.
-/
def toPlanarDiagramExpansionContext
    (framework : PlanarGaugeFramework T) :
    PlanarDiagramExpansionContext
      T.GaugeTheory T.Coupling T.Regime T.Observable T.Diagram where
  rankIndexedTheory := framework.rankIndexedTheory
  rescaledCouplingAt := framework.rescaledCouplingAt
  fixedRescaledCoupling := framework.fixedRescaledCoupling
  selectedRegime := framework.selectedRegime
  selectedObservable := framework.hadronicObservable
  selectedDiagram := framework.selectedPlanarDiagram
  observableIn := framework.observableIn
  contributesTo := framework.diagramContributesTo
  connectedDiagram := framework.connectedDiagram
  doubleLineRepresentation := framework.diagramHasIndexSurface
  eachClosedColorLoopContributesRank :=
    framework.eachClosedIndexLoopContributesRank
  verticesNormalizedAtFixedRescaledCoupling :=
    framework.verticesNormalizedAtFixedRescaledCoupling
  planarDiagram := framework.planarDiagram
  nonplanarDiagram := fun diagram => ¬framework.planarDiagram diagram
  hasAdditionalQuarkBoundary := fun diagram =>
    1 < framework.quarkLoopCount diagram
  hasMinimumQuarkBoundariesFor := fun diagram observable =>
    observable = framework.hadronicObservable ∧
      framework.quarkLoopCount diagram = 1 ∧
        framework.quarksLieOnBoundary diagram
  nonplanarSuppressedByTwoRankPowers :=
    framework.nonplanarSuppressedByTwoRankPowers
  additionalQuarkBoundarySuppressedByOneRankPower :=
    framework.additionalQuarkBoundarySuppressedByOneRankPower
  leadingAtLargeRank := fun diagram observable =>
    ∀ rank,
      framework.leadingHadronicDiagramAt rank diagram observable

def planarDiagramModel
    (framework : PlanarGaugeFramework T) :
    PlanarDiagramCalculationModel
      T.GaugeTheory T.Coupling T.Regime T.Observable T.Diagram :=
  framework.toPlanarDiagramExpansionContext.selectedModel

theorem thooft_planar_diagram_model_retains_exact_paper_semantics
    (framework : PlanarGaugeFramework T) :
    framework.toPlanarDiagramExpansionContext
      |>.SelectedPlanarDiagramSemanticsAt framework.planarDiagramModel :=
  rfl

theorem thooft_inputs_realize_shared_double_line_setup
    (framework : PlanarGaugeFramework T)
    (setup :
      framework.GaugeInvariantCountingSetup
        framework.selectedSource framework.selectedPlanarDiagram)
    (indexCalculation :
      framework.IndexLineCalculation
        framework.selectedSource framework.selectedPlanarDiagram)
    (surface :
      framework.diagramHasIndexSurface framework.selectedPlanarDiagram)
    (normalized :
      framework.verticesNormalizedAtFixedRescaledCoupling
        framework.selectedPlanarDiagram)
    (observableIn :
      framework.observableIn
        framework.hadronicObservable framework.selectedRegime)
    (contributesAtEveryRank :
      ∀ rank,
        framework.diagramContributesTo
          framework.selectedPlanarDiagram
            (framework.rankIndexedTheory rank)
              framework.hadronicObservable) :
    framework.toPlanarDiagramExpansionContext
      |>.DoubleLineSetupAt framework.planarDiagramModel := by
  have indexData :=
    framework.gauge_invariant_sources_make_index_counting_available
      framework.selectedSource framework.selectedPlanarDiagram
        setup indexCalculation
  exact
    ⟨setup.2.2.1, surface, indexData.2, normalized,
      observableIn, contributesAtEveryRank⟩

theorem thooft_topological_counting_realizes_shared_selection_calculation
    (framework : PlanarGaugeFramework T)
    (trajectory : framework.THooftLargeRankTrajectory)
    (classification : framework.TopologicalClassification)
    (calculation : framework.PlanarDominanceCalculation) :
    framework.toPlanarDiagramExpansionContext
      |>.SelectionCalculationAt framework.planarDiagramModel := by
  intro _setup
  have result := calculation trajectory classification
  exact
    ⟨result.2.2.1, result.2.2.2.1⟩

theorem thooft_nonplanar_witness_realizes_shared_contribution
    (framework : PlanarGaugeFramework T)
    (witness : framework.NonleadingHadronicContributionWitness) :
    framework.planarDiagramModel.NonplanarContributionWitness := by
  obtain ⟨rank, diagram, contributes, nonplanar⟩ := witness
  exact ⟨rank, diagram, contributes, nonplanar⟩

theorem thooft_additional_boundary_witness_realizes_shared_contribution
    (framework : PlanarGaugeFramework T)
    (witness : framework.AdditionalBoundaryHadronicContributionWitness) :
    framework.planarDiagramModel.AdditionalBoundaryContributionWitness := by
  obtain ⟨rank, diagram, contributes, additional⟩ := witness
  exact ⟨rank, diagram, contributes, additional⟩

theorem thooft_trajectory_and_selected_diagram_realize_shared_planar_setup
    (framework : PlanarGaugeFramework T)
    (trajectory : framework.THooftLargeRankTrajectory)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (oneBoundary :
      framework.quarkLoopCount framework.selectedPlanarDiagram = 1)
    (boundary :
      framework.quarksLieOnBoundary framework.selectedPlanarDiagram) :
    framework.toPlanarDiagramExpansionContext
      |>.PlanarMinimalBoundarySetupAt framework.planarDiagramModel :=
  ⟨trajectory.1, planar, rfl, oneBoundary, boundary⟩

theorem thooft_planar_dominance_realizes_shared_leading_calculation
    (framework : PlanarGaugeFramework T)
    (trajectory : framework.THooftLargeRankTrajectory)
    (classification : framework.TopologicalClassification)
    (calculation : framework.PlanarDominanceCalculation) :
    framework.toPlanarDiagramExpansionContext
      |>.LeadingCalculationAt framework.planarDiagramModel := by
  intro setup _rules planarSetup rank
  exact
    (calculation trajectory classification).2.2.2.2
      rank framework.selectedPlanarDiagram
        (setup.2.2.2.2.2 rank) planarSetup.2.1
          planarSetup.2.2.2.1 planarSetup.2.2.2.2

theorem thooft_source_inputs_make_shared_planar_route_applicable
    (framework : PlanarGaugeFramework T)
    (setup :
      framework.GaugeInvariantCountingSetup
        framework.selectedSource framework.selectedPlanarDiagram)
    (indexCalculation :
      framework.IndexLineCalculation
        framework.selectedSource framework.selectedPlanarDiagram)
    (surface :
      framework.diagramHasIndexSurface framework.selectedPlanarDiagram)
    (normalized :
      framework.verticesNormalizedAtFixedRescaledCoupling
        framework.selectedPlanarDiagram)
    (observableIn :
      framework.observableIn
        framework.hadronicObservable framework.selectedRegime)
    (contributesAtEveryRank :
      ∀ rank,
        framework.diagramContributesTo
          framework.selectedPlanarDiagram
            (framework.rankIndexedTheory rank)
              framework.hadronicObservable)
    (trajectory : framework.THooftLargeRankTrajectory)
    (classification : framework.TopologicalClassification)
    (calculation : framework.PlanarDominanceCalculation)
    (nonplanarWitness : framework.NonleadingHadronicContributionWitness)
    (additionalBoundaryWitness :
      framework.AdditionalBoundaryHadronicContributionWitness)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (oneBoundary :
      framework.quarkLoopCount framework.selectedPlanarDiagram = 1)
    (boundary :
      framework.quarksLieOnBoundary framework.selectedPlanarDiagram) :
    framework.toPlanarDiagramExpansionContext
      |>.PlanarSelectionRouteApplicableAt framework.planarDiagramModel :=
  ⟨framework
      |>.thooft_planar_diagram_model_retains_exact_paper_semantics,
    framework.thooft_inputs_realize_shared_double_line_setup
      setup indexCalculation surface normalized observableIn
        contributesAtEveryRank,
    framework
      |>.thooft_topological_counting_realizes_shared_selection_calculation
        trajectory classification calculation,
    framework
      |>.thooft_nonplanar_witness_realizes_shared_contribution
        nonplanarWitness,
    framework
      |>.thooft_additional_boundary_witness_realizes_shared_contribution
        additionalBoundaryWitness,
    framework
      |>.thooft_trajectory_and_selected_diagram_realize_shared_planar_setup
        trajectory planar oneBoundary boundary,
    framework
      |>.thooft_planar_dominance_realizes_shared_leading_calculation
        trajectory classification calculation⟩

theorem thooft_planar_route_realizes_shared_planar_selection
    (framework : PlanarGaugeFramework T)
    (setup :
      framework.GaugeInvariantCountingSetup
        framework.selectedSource framework.selectedPlanarDiagram)
    (indexCalculation :
      framework.IndexLineCalculation
        framework.selectedSource framework.selectedPlanarDiagram)
    (surface :
      framework.diagramHasIndexSurface framework.selectedPlanarDiagram)
    (normalized :
      framework.verticesNormalizedAtFixedRescaledCoupling
        framework.selectedPlanarDiagram)
    (observableIn :
      framework.observableIn
        framework.hadronicObservable framework.selectedRegime)
    (contributesAtEveryRank :
      ∀ rank,
        framework.diagramContributesTo
          framework.selectedPlanarDiagram
            (framework.rankIndexedTheory rank)
              framework.hadronicObservable)
    (trajectory : framework.THooftLargeRankTrajectory)
    (classification : framework.TopologicalClassification)
    (calculation : framework.PlanarDominanceCalculation)
    (nonplanarWitness : framework.NonleadingHadronicContributionWitness)
    (additionalBoundaryWitness :
      framework.AdditionalBoundaryHadronicContributionWitness)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (oneBoundary :
      framework.quarkLoopCount framework.selectedPlanarDiagram = 1)
    (boundary :
      framework.quarksLieOnBoundary framework.selectedPlanarDiagram) :
    framework.toPlanarDiagramExpansionContext
      |>.EstablishedPlanarLargeRankSelectionAt
        framework.planarDiagramModel := by
  let shared := framework.toPlanarDiagramExpansionContext
  apply shared.applicable_route_establishes_planar_large_rank_selection
  exact
    framework.thooft_source_inputs_make_shared_planar_route_applicable
      setup indexCalculation surface normalized observableIn
        contributesAtEveryRank trajectory classification calculation
          nonplanarWitness additionalBoundaryWitness planar oneBoundary
            boundary

theorem thooft_source_inputs_realize_structural_planar_selection_explanation
    (framework : PlanarGaugeFramework T)
    (setup :
      framework.GaugeInvariantCountingSetup
        framework.selectedSource framework.selectedPlanarDiagram)
    (indexCalculation :
      framework.IndexLineCalculation
        framework.selectedSource framework.selectedPlanarDiagram)
    (surface :
      framework.diagramHasIndexSurface framework.selectedPlanarDiagram)
    (normalized :
      framework.verticesNormalizedAtFixedRescaledCoupling
        framework.selectedPlanarDiagram)
    (observableIn :
      framework.observableIn
        framework.hadronicObservable framework.selectedRegime)
    (contributesAtEveryRank :
      ∀ rank,
        framework.diagramContributesTo
          framework.selectedPlanarDiagram
            (framework.rankIndexedTheory rank)
              framework.hadronicObservable)
    (trajectory : framework.THooftLargeRankTrajectory)
    (classification : framework.TopologicalClassification)
    (calculation : framework.PlanarDominanceCalculation)
    (nonplanarWitness : framework.NonleadingHadronicContributionWitness)
    (additionalBoundaryWitness :
      framework.AdditionalBoundaryHadronicContributionWitness)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (oneBoundary :
      framework.quarkLoopCount framework.selectedPlanarDiagram = 1)
    (boundary :
      framework.quarksLieOnBoundary framework.selectedPlanarDiagram) :
    framework.toPlanarDiagramExpansionContext
      |>.DirectStructuralPlanarSelectionExplanationAt
        framework.planarDiagramModel :=
  framework.toPlanarDiagramExpansionContext
    |>.applicable_route_realizes_structural_planar_selection_explanation
      (framework.thooft_source_inputs_make_shared_planar_route_applicable
        setup indexCalculation surface normalized observableIn
          contributesAtEveryRank trajectory classification calculation
            nonplanarWitness additionalBoundaryWitness planar oneBoundary
              boundary)

theorem thooft_planar_source_derivation_makes_shared_route_applicable
    (framework : PlanarGaugeFramework T)
    (derivation : THooftPlanarSelectionDerivation)
    (source :
      framework.thooftPlanarSelectionDerivationObtains derivation) :
    framework.toPlanarDiagramExpansionContext
      |>.PlanarSelectionRouteApplicableAt framework.planarDiagramModel := by
  cases derivation
  rcases source with
    ⟨setup, indexCalculation, surface, normalized, observableIn,
      contributesAtEveryRank, trajectory, classification, calculation,
      nonplanarWitness, additionalBoundaryWitness, planar, oneBoundary,
      boundary⟩
  exact
    framework.thooft_source_inputs_make_shared_planar_route_applicable
      setup indexCalculation surface normalized observableIn
        contributesAtEveryRank trajectory classification calculation
          nonplanarWitness additionalBoundaryWitness planar oneBoundary
            boundary

theorem
    thooft_source_inputs_realize_source_structural_planar_selection_explanation
    (framework : PlanarGaugeFramework T)
    (setup :
      framework.GaugeInvariantCountingSetup
        framework.selectedSource framework.selectedPlanarDiagram)
    (indexCalculation :
      framework.IndexLineCalculation
        framework.selectedSource framework.selectedPlanarDiagram)
    (surface :
      framework.diagramHasIndexSurface framework.selectedPlanarDiagram)
    (normalized :
      framework.verticesNormalizedAtFixedRescaledCoupling
        framework.selectedPlanarDiagram)
    (observableIn :
      framework.observableIn
        framework.hadronicObservable framework.selectedRegime)
    (contributesAtEveryRank :
      ∀ rank,
        framework.diagramContributesTo
          framework.selectedPlanarDiagram
            (framework.rankIndexedTheory rank)
              framework.hadronicObservable)
    (trajectory : framework.THooftLargeRankTrajectory)
    (classification : framework.TopologicalClassification)
    (calculation : framework.PlanarDominanceCalculation)
    (nonplanarWitness : framework.NonleadingHadronicContributionWitness)
    (additionalBoundaryWitness :
      framework.AdditionalBoundaryHadronicContributionWitness)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (oneBoundary :
      framework.quarkLoopCount framework.selectedPlanarDiagram = 1)
    (boundary :
      framework.quarksLieOnBoundary framework.selectedPlanarDiagram) :
    framework.toPlanarDiagramExpansionContext
      |>.DirectSourceStructuralPlanarSelectionExplanationAt
        framework.planarDiagramModel
          THooftPlanarSelectionDerivation.indexSurfaceCountingAndPlanarDominance
            framework.thooftPlanarSelectionDerivationObtains := by
  apply
    framework.toPlanarDiagramExpansionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_planar_selection_explanation
        framework.planarDiagramModel
          THooftPlanarSelectionDerivation.indexSurfaceCountingAndPlanarDominance
            framework.thooftPlanarSelectionDerivationObtains
  · exact
      ⟨setup, indexCalculation, surface, normalized, observableIn,
        contributesAtEveryRank, trajectory, classification, calculation,
        nonplanarWitness, additionalBoundaryWitness, planar, oneBoundary,
        boundary⟩
  · exact
      framework.thooft_source_inputs_make_shared_planar_route_applicable
        setup indexCalculation surface normalized observableIn
          contributesAtEveryRank trajectory classification calculation
            nonplanarWitness additionalBoundaryWitness planar oneBoundary
              boundary

theorem thooft_planar_route_exhibits_nonvacuous_shared_selection
    (framework : PlanarGaugeFramework T)
    (setup :
      framework.GaugeInvariantCountingSetup
        framework.selectedSource framework.selectedPlanarDiagram)
    (indexCalculation :
      framework.IndexLineCalculation
        framework.selectedSource framework.selectedPlanarDiagram)
    (surface :
      framework.diagramHasIndexSurface framework.selectedPlanarDiagram)
    (normalized :
      framework.verticesNormalizedAtFixedRescaledCoupling
        framework.selectedPlanarDiagram)
    (observableIn :
      framework.observableIn
        framework.hadronicObservable framework.selectedRegime)
    (contributesAtEveryRank :
      ∀ rank,
        framework.diagramContributesTo
          framework.selectedPlanarDiagram
            (framework.rankIndexedTheory rank)
              framework.hadronicObservable)
    (trajectory : framework.THooftLargeRankTrajectory)
    (classification : framework.TopologicalClassification)
    (calculation : framework.PlanarDominanceCalculation)
    (nonplanarWitness : framework.NonleadingHadronicContributionWitness)
    (additionalBoundaryWitness :
      framework.AdditionalBoundaryHadronicContributionWitness)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (oneBoundary :
      framework.quarkLoopCount framework.selectedPlanarDiagram = 1)
    (boundary :
      framework.quarksLieOnBoundary framework.selectedPlanarDiagram) :
    framework.planarDiagramModel.NonvacuousPlanarDiagramSelectionAt :=
  framework.toPlanarDiagramExpansionContext
    |>.established_planar_selection_exhibits_nonvacuous_planar_diagram_selection
      (framework.thooft_planar_route_realizes_shared_planar_selection
        setup indexCalculation surface normalized observableIn
          contributesAtEveryRank trajectory classification calculation
            nonplanarWitness additionalBoundaryWitness planar oneBoundary
              boundary)

/-
Source: journal pp. 467-470, especially the fixed `g^2 N` trajectory,
double-line surface counting, figure-4 nonplanar correction, and planar
dominance. A genuinely varying rank family is retained separately from the
technical fixed-coupling route.
-/
theorem thooft_planar_route_realizes_shared_large_rank_organization
    (framework : PlanarGaugeFramework T)
    (setup :
      framework.GaugeInvariantCountingSetup
        framework.selectedSource framework.selectedPlanarDiagram)
    (indexCalculation :
      framework.IndexLineCalculation
        framework.selectedSource framework.selectedPlanarDiagram)
    (surface :
      framework.diagramHasIndexSurface framework.selectedPlanarDiagram)
    (normalized :
      framework.verticesNormalizedAtFixedRescaledCoupling
        framework.selectedPlanarDiagram)
    (observableIn :
      framework.observableIn
        framework.hadronicObservable framework.selectedRegime)
    (contributesAtEveryRank :
      forall rank,
        framework.diagramContributesTo
          framework.selectedPlanarDiagram
            (framework.rankIndexedTheory rank)
              framework.hadronicObservable)
    (trajectory : framework.THooftLargeRankTrajectory)
    (classification : framework.TopologicalClassification)
    (calculation : framework.PlanarDominanceCalculation)
    (nonplanarWitness : framework.NonleadingHadronicContributionWitness)
    (additionalBoundaryWitness :
      framework.AdditionalBoundaryHadronicContributionWitness)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (oneBoundary :
      framework.quarkLoopCount framework.selectedPlanarDiagram = 1)
    (boundary :
      framework.quarksLieOnBoundary framework.selectedPlanarDiagram)
    (varies : framework.RankIndexedFamilyVaries) :
    framework.planarDiagramModel.toLargeRankContext
      |>.FixedCouplingAsymptoticallyOrganizedAt
        framework.fixedRescaledCoupling framework.selectedRegime
          framework.planarDiagramModel.selectedObservableSector := by
  have sharedVaries :
      framework.planarDiagramModel.RankIndexedFamilyVaries :=
    varies
  have planarity :
      framework.planarDiagramModel.TopologicalPlanarityClassification := by
    intro diagram
    rfl
  exact
    framework.toPlanarDiagramExpansionContext
      |>.established_planar_selection_with_family_and_classification_realizes_large_rank_organization
        (framework.thooft_planar_route_realizes_shared_planar_selection
          setup indexCalculation surface normalized observableIn
            contributesAtEveryRank trajectory classification calculation
              nonplanarWitness additionalBoundaryWitness planar oneBoundary
                boundary)
        sharedVaries planarity

inductive THooftPlanarTheory where
  | planarGaugeExpansion
deriving DecidableEq

inductive THooftPlanarWorld where
  | selectedHadronicSector
deriving DecidableEq

def toPlanarDiagramInterpretation
    (framework : PlanarGaugeFramework T) :
    PlanarDiagramInterpretation
      THooftPlanarTheory THooftPlanarWorld
        T.GaugeTheory T.Coupling T.Regime T.Observable T.Diagram where
  theoryUsesPlanarDiagramModel := fun theory model =>
    theory = .planarGaugeExpansion ∧
      model.doubleLineRepresentation model.diagram ∧
        model.verticesNormalizedAtFixedRescaledCoupling model.diagram
  planarDiagramModelRepresentsWorld := fun model world =>
    world = .selectedHadronicSector ∧
      model.connectedDiagram model.diagram ∧
        model.observableIn model.selectedObservable model.selectedRegime ∧
          ∀ rank,
            model.contributesTo
              model.diagram (model.rankIndexedTheory rank)
                model.selectedObservable
  theoryClaim := fun _ model claim =>
    framework.toPlanarDiagramExpansionContext
      |>.PlanarDiagramClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toPlanarDiagramExpansionContext
      |>.PlanarDiagramClaimHoldsAt model claim

theorem thooft_inputs_realize_selected_planar_diagram_setup
    (framework : PlanarGaugeFramework T)
    (setup :
      framework.toPlanarDiagramExpansionContext
        |>.DoubleLineSetupAt framework.planarDiagramModel)
    (nonplanarWitness :
      framework.planarDiagramModel.NonplanarContributionWitness)
    (additionalBoundaryWitness :
      framework.planarDiagramModel.AdditionalBoundaryContributionWitness)
    (planarSetup :
      framework.toPlanarDiagramExpansionContext
        |>.PlanarMinimalBoundarySetupAt framework.planarDiagramModel) :
    framework.toPlanarDiagramExpansionContext
      |>.SelectedPlanarDiagramSetupAt framework.planarDiagramModel :=
  ⟨framework.thooft_planar_diagram_model_retains_exact_paper_semantics,
    setup, nonplanarWitness, additionalBoundaryWitness, planarSetup⟩

theorem thooft_planar_setup_establishes_theory_model_grounding
    (framework : PlanarGaugeFramework T)
    (setup :
      framework.toPlanarDiagramExpansionContext
        |>.DoubleLineSetupAt framework.planarDiagramModel)
    (nonplanarWitness :
      framework.planarDiagramModel.NonplanarContributionWitness)
    (additionalBoundaryWitness :
      framework.planarDiagramModel.AdditionalBoundaryContributionWitness)
    (planarSetup :
      framework.toPlanarDiagramExpansionContext
        |>.PlanarMinimalBoundarySetupAt framework.planarDiagramModel) :
    framework.toPlanarDiagramExpansionContext
      |>.TheoryModelGroundingAt
        framework.toPlanarDiagramInterpretation
          .planarGaugeExpansion .selectedHadronicSector
            framework.planarDiagramModel := by
  let shared := framework.toPlanarDiagramExpansionContext
  apply
    shared.theory_model_inputs_establish_grounding
      framework.toPlanarDiagramInterpretation
  · exact framework.thooft_inputs_realize_selected_planar_diagram_setup
      setup nonplanarWitness additionalBoundaryWitness planarSetup
  · exact ⟨rfl, setup.2.1, setup.2.2.2.1⟩
  · exact ⟨rfl, setup.1, setup.2.2.2.2.1, setup.2.2.2.2.2⟩
  · intro claim conclusion
    exact conclusion
  · intro claim conclusion
    exact conclusion

theorem established_thooft_selection_establishes_theory_model_grounding
    (framework : PlanarGaugeFramework T)
    (established :
      framework.toPlanarDiagramExpansionContext
        |>.EstablishedPlanarLargeRankSelectionAt
          framework.planarDiagramModel) :
    framework.toPlanarDiagramExpansionContext
      |>.TheoryModelGroundingAt
        framework.toPlanarDiagramInterpretation
          .planarGaugeExpansion .selectedHadronicSector
            framework.planarDiagramModel :=
  framework.thooft_planar_setup_establishes_theory_model_grounding
    established.1.2.1 established.1.2.2.1
      established.1.2.2.2.1 established.1.2.2.2.2

theorem established_thooft_selection_is_theory_model_grounded
    (framework : PlanarGaugeFramework T)
    (established :
      framework.toPlanarDiagramExpansionContext
        |>.EstablishedPlanarLargeRankSelectionAt
          framework.planarDiagramModel) :
    framework.toPlanarDiagramExpansionContext
      |>.TheoryModelGroundedPlanarLargeRankSelectionAt
        framework.toPlanarDiagramInterpretation
          .planarGaugeExpansion .selectedHadronicSector
            framework.planarDiagramModel :=
  framework.toPlanarDiagramExpansionContext
    |>.established_selection_and_grounding_establish_grounded_selection
      established
        (framework
          |>.established_thooft_selection_establishes_theory_model_grounding
            established)

theorem grounded_thooft_selection_transfers_every_shared_claim
    (framework : PlanarGaugeFramework T)
    (grounded :
      framework.toPlanarDiagramExpansionContext
        |>.TheoryModelGroundedPlanarLargeRankSelectionAt
          framework.toPlanarDiagramInterpretation
            .planarGaugeExpansion .selectedHadronicSector
              framework.planarDiagramModel) :
    ∀ claim : PlanarDiagramClaim,
      (framework.toPlanarDiagramExpansionContext
        |>.toTheoryModelContext framework.toPlanarDiagramInterpretation
        |>.theoryEntails
          (PlanarDiagramExpansionContext.planarDiagramTheoryAt
            THooftPlanarTheory.planarGaugeExpansion
              framework.planarDiagramModel)
          claim ()) ∧
        (framework.toPlanarDiagramExpansionContext
          |>.toTheoryModelContext framework.toPlanarDiagramInterpretation
          |>.trueIn
            (PlanarDiagramExpansionContext.planarDiagramWorldAt
              THooftPlanarWorld.selectedHadronicSector
                framework.planarDiagramModel)
            claim ()) :=
  framework.toPlanarDiagramExpansionContext
    |>.grounded_planar_selection_transfers_all_claims
      framework.toPlanarDiagramInterpretation grounded

namespace Countermodels

/-
Journal pp. 465-473 distinguish the fixed-g-squared-N trajectory, Euler
topology, the two Fig. 4 corrections, the missing continuous-string bridge,
planar Hamiltonian reconstruction, the still-unproved discrete spectrum, and
finite-rank exactness. These finite readouts keep those physical distinctions
when the proposition and theorem names are changed.
-/
structure ReducedPlanarGaugeReadout where
  rankValue : Real
  bareCouplingSquaredValue : Real
  rescaledCouplingValue : Real
  selectedHandleCountValue : Nat
  selectedQuarkLoopCountValue : Nat
  selectedRankExponentValue : Int
  extraBoundaryHandleCountValue : Nat
  extraBoundaryQuarkLoopCountValue : Nat
  extraBoundaryRankExponentValue : Int
  extraBoundaryRelativeWeightValue : Real
  nonplanarHandleCountValue : Nat
  nonplanarQuarkLoopCountValue : Nat
  nonplanarRankExponentValue : Int
  nonplanarRelativeWeightValue : Real
  topologicalDominanceResidualValue : Real
  planarLeadingResidualValue : Real
  dualCouplingValue : Real
  meshElementCountValue : Nat
  continuumBridgeResidualValue : Real
  freePropagationResidualValue : Real
  interactionVertexResidualValue : Real
  planarEvolutionResidualValue : Real
  continuousFreeSpectrumCountValue : Nat
  discreteInteractingLevelCountValue : Nat
  discreteSpectrumResidualValue : Real
  finiteRankValue : Real
  finiteLeadingAmplitudeValue : Real
  finiteBoundaryCorrectionValue : Real
  finiteHandleCorrectionValue : Real
  finiteFullAmplitudeValue : Real

def HasFixedRescaledTrajectoryAt
    (readout : ReducedPlanarGaugeReadout) : Prop :=
  1 < readout.rankValue ∧
    0 < readout.bareCouplingSquaredValue ∧
      readout.bareCouplingSquaredValue * readout.rankValue =
        readout.rescaledCouplingValue ∧
        readout.rescaledCouplingValue = 1

def HasTopologicalSelectionAt
    (readout : ReducedPlanarGaugeReadout) : Prop :=
  HasFixedRescaledTrajectoryAt readout ∧
    readout.selectedRankExponentValue =
      2 - 2 * (readout.selectedHandleCountValue : Int) -
        readout.selectedQuarkLoopCountValue ∧
      readout.extraBoundaryRankExponentValue =
        2 - 2 * (readout.extraBoundaryHandleCountValue : Int) -
          readout.extraBoundaryQuarkLoopCountValue ∧
        readout.nonplanarRankExponentValue =
          2 - 2 * (readout.nonplanarHandleCountValue : Int) -
            readout.nonplanarQuarkLoopCountValue ∧
          readout.extraBoundaryRelativeWeightValue * readout.rankValue = 1 ∧
            readout.nonplanarRelativeWeightValue * readout.rankValue ^ 2 =
              1 ∧
              readout.topologicalDominanceResidualValue = 0

def HasPlanarLeadingOrderAt
    (readout : ReducedPlanarGaugeReadout) : Prop :=
  HasTopologicalSelectionAt readout ∧
    readout.selectedHandleCountValue = 0 ∧
      readout.selectedQuarkLoopCountValue = 1 ∧
        readout.selectedRankExponentValue = 1 ∧
          readout.planarLeadingResidualValue = 0

def HasTopologicalStringAnalogyAt
    (readout : ReducedPlanarGaugeReadout) : Prop :=
  HasTopologicalSelectionAt readout ∧
    readout.dualCouplingValue * readout.rankValue = 1 ∧
      0 < readout.meshElementCountValue

def HasContinuumStringBridgeAt
    (readout : ReducedPlanarGaugeReadout) : Prop :=
  readout.continuumBridgeResidualValue = 0

def HasPlanarHamiltonianReconstructionAt
    (readout : ReducedPlanarGaugeReadout) : Prop :=
  readout.freePropagationResidualValue = 0 ∧
    readout.interactionVertexResidualValue = 0 ∧
      readout.planarEvolutionResidualValue = 0 ∧
        0 < readout.continuousFreeSpectrumCountValue

def HasDiscreteInteractingSpectrumAt
    (readout : ReducedPlanarGaugeReadout) : Prop :=
  0 < readout.discreteInteractingLevelCountValue ∧
    readout.discreteSpectrumResidualValue = 0

def HasFiniteRankCorrectionAccountingAt
    (readout : ReducedPlanarGaugeReadout) : Prop :=
  readout.finiteRankValue = 3 ∧
    readout.finiteLeadingAmplitudeValue ≠ 0 ∧
      readout.finiteBoundaryCorrectionValue * readout.finiteRankValue =
        readout.finiteLeadingAmplitudeValue ∧
        readout.finiteHandleCorrectionValue *
            readout.finiteRankValue ^ 2 =
          readout.finiteLeadingAmplitudeValue ∧
          readout.finiteFullAmplitudeValue =
            readout.finiteLeadingAmplitudeValue +
              readout.finiteBoundaryCorrectionValue +
                readout.finiteHandleCorrectionValue

def HasFiniteRankLeadingExactnessAt
    (readout : ReducedPlanarGaugeReadout) : Prop :=
  readout.finiteFullAmplitudeValue = readout.finiteLeadingAmplitudeValue

noncomputable def completeReducedPlanarGaugeReadout :
    ReducedPlanarGaugeReadout where
  rankValue := 4
  bareCouplingSquaredValue := 1 / 4
  rescaledCouplingValue := 1
  selectedHandleCountValue := 0
  selectedQuarkLoopCountValue := 1
  selectedRankExponentValue := 1
  extraBoundaryHandleCountValue := 0
  extraBoundaryQuarkLoopCountValue := 2
  extraBoundaryRankExponentValue := 0
  extraBoundaryRelativeWeightValue := 1 / 4
  nonplanarHandleCountValue := 1
  nonplanarQuarkLoopCountValue := 1
  nonplanarRankExponentValue := -1
  nonplanarRelativeWeightValue := 1 / 16
  topologicalDominanceResidualValue := 0
  planarLeadingResidualValue := 0
  dualCouplingValue := 1 / 4
  meshElementCountValue := 1
  continuumBridgeResidualValue := 1
  freePropagationResidualValue := 0
  interactionVertexResidualValue := 0
  planarEvolutionResidualValue := 0
  continuousFreeSpectrumCountValue := 1
  discreteInteractingLevelCountValue := 0
  discreteSpectrumResidualValue := 1
  finiteRankValue := 3
  finiteLeadingAmplitudeValue := 1
  finiteBoundaryCorrectionValue := 1 / 3
  finiteHandleCorrectionValue := 1 / 9
  finiteFullAmplitudeValue := 13 / 9

theorem complete_reduced_planar_gauge_readout_realizes_source_boundaries :
    HasFixedRescaledTrajectoryAt completeReducedPlanarGaugeReadout ∧
      HasTopologicalSelectionAt completeReducedPlanarGaugeReadout ∧
        HasPlanarLeadingOrderAt completeReducedPlanarGaugeReadout ∧
          HasTopologicalStringAnalogyAt completeReducedPlanarGaugeReadout ∧
            HasPlanarHamiltonianReconstructionAt
                completeReducedPlanarGaugeReadout ∧
              HasFiniteRankCorrectionAccountingAt
                completeReducedPlanarGaugeReadout := by
  norm_num [HasFixedRescaledTrajectoryAt, HasTopologicalSelectionAt,
    HasPlanarLeadingOrderAt, HasTopologicalStringAnalogyAt,
    HasPlanarHamiltonianReconstructionAt,
    HasFiniteRankCorrectionAccountingAt, completeReducedPlanarGaugeReadout]

noncomputable def fixedTrajectoryWithoutTopologicalDominance :
    ReducedPlanarGaugeReadout :=
  { completeReducedPlanarGaugeReadout with
      topologicalDominanceResidualValue := 1 }

theorem fixed_rescaled_coupling_does_not_supply_topological_dominance :
    HasFixedRescaledTrajectoryAt fixedTrajectoryWithoutTopologicalDominance ∧
      ¬HasTopologicalSelectionAt
          fixedTrajectoryWithoutTopologicalDominance := by
  norm_num [HasFixedRescaledTrajectoryAt, HasTopologicalSelectionAt,
    fixedTrajectoryWithoutTopologicalDominance,
    completeReducedPlanarGaugeReadout]

noncomputable def planarTwoBoundaryNonleadingReadout :
    ReducedPlanarGaugeReadout :=
  { completeReducedPlanarGaugeReadout with
      selectedQuarkLoopCountValue := 2
      selectedRankExponentValue := 0
      planarLeadingResidualValue := 1 }

theorem planar_diagram_label_does_not_establish_leading_order :
    HasTopologicalSelectionAt planarTwoBoundaryNonleadingReadout ∧
      planarTwoBoundaryNonleadingReadout.selectedHandleCountValue = 0 ∧
        planarTwoBoundaryNonleadingReadout.selectedQuarkLoopCountValue = 2 ∧
          planarTwoBoundaryNonleadingReadout.selectedRankExponentValue = 0 ∧
            ¬HasPlanarLeadingOrderAt
                planarTwoBoundaryNonleadingReadout := by
  norm_num [HasTopologicalSelectionAt, HasFixedRescaledTrajectoryAt,
    HasPlanarLeadingOrderAt, planarTwoBoundaryNonleadingReadout,
    completeReducedPlanarGaugeReadout]

theorem topological_string_analogy_does_not_supply_continuum_bridge :
    HasTopologicalStringAnalogyAt completeReducedPlanarGaugeReadout ∧
      ¬HasContinuumStringBridgeAt completeReducedPlanarGaugeReadout := by
  norm_num [HasTopologicalStringAnalogyAt, HasTopologicalSelectionAt,
    HasFixedRescaledTrajectoryAt, HasContinuumStringBridgeAt,
    completeReducedPlanarGaugeReadout]

theorem planar_hamiltonian_does_not_supply_discrete_spectrum :
    HasPlanarHamiltonianReconstructionAt
        completeReducedPlanarGaugeReadout ∧
      ¬HasDiscreteInteractingSpectrumAt
          completeReducedPlanarGaugeReadout := by
  norm_num [HasPlanarHamiltonianReconstructionAt,
    HasDiscreteInteractingSpectrumAt, completeReducedPlanarGaugeReadout]

theorem large_rank_leading_order_need_not_be_exact_at_finite_rank :
    HasPlanarLeadingOrderAt completeReducedPlanarGaugeReadout ∧
      HasFiniteRankCorrectionAccountingAt
          completeReducedPlanarGaugeReadout ∧
        ¬HasFiniteRankLeadingExactnessAt
            completeReducedPlanarGaugeReadout := by
  norm_num [HasPlanarLeadingOrderAt, HasTopologicalSelectionAt,
    HasFixedRescaledTrajectoryAt, HasFiniteRankCorrectionAccountingAt,
    HasFiniteRankLeadingExactnessAt, completeReducedPlanarGaugeReadout]

end Countermodels

end PlanarGaugeFramework

end PhysicsLogic.Papers.THooft1974
