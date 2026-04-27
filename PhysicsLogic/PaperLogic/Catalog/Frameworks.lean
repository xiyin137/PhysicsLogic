import PhysicsLogic.PaperLogic.Framework

/-!
# Framework ID Catalog

Preferred shorthand namespace for paper manifests and benchmark files.

Core physics modules should use the canonical framework identifiers from the
philosophy/framework layers directly. Paper files may use this catalog to keep
manifest declarations compact, but this namespace must remain a thin alias
layer over canonical IDs rather than a third source of framework semantics.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic.Catalog.Frameworks

open PhysicsLogic.PaperLogic

def qft_wightman : FrameworkId := mkCanonicalFrameworkId .qftWightman
def qft_aqft : FrameworkId := mkCanonicalFrameworkId .qftAQFT
def qft_euclidean_os : FrameworkId := mkCanonicalFrameworkId .qftEuclideanOS
def qft_path_integral : FrameworkId := mkCanonicalFrameworkId .qftPathIntegral
def qft_wilsonian_rg : FrameworkId := mkCanonicalFrameworkId .qftWilsonianRG
def qft_renormalized : FrameworkId := mkCanonicalFrameworkId .qftRenormalized
def qft_smatrix : FrameworkId := mkCanonicalFrameworkId .qftSmatrix
def qft_anomalies : FrameworkId := mkCanonicalFrameworkId .qftAnomalies
def qft_symmetry_breaking : FrameworkId := mkCanonicalFrameworkId .qftSymmetryBreaking
def qft_thermalization : FrameworkId := mkCanonicalFrameworkId .qftThermalization
def qft_entanglement_entropy : FrameworkId := mkCanonicalFrameworkId .qftEntanglementEntropy
def qft_four_d_n1_sym : FrameworkId := mkCanonicalFrameworkId .qftFourDN1SYM
def susy_quantum_mechanics : FrameworkId := mkCanonicalFrameworkId .susyQuantumMechanics
def gauge_flat_torus_bundles : FrameworkId := mkCanonicalFrameworkId .gaugeFlatTorusBundles
def gauge_yang_mills : FrameworkId := mkCanonicalFrameworkId .gaugeYangMills
def gauge_vector_like : FrameworkId := mkCanonicalFrameworkId .gaugeVectorLike
def gauge_global_form : FrameworkId := mkCanonicalFrameworkId .gaugeGlobalForm
def gauge_instanton_sectors : FrameworkId := mkCanonicalFrameworkId .gaugeInstantonSectors
def gauge_theta_vacua : FrameworkId := mkCanonicalFrameworkId .gaugeThetaVacua
def classical_u1_maxwell_affine : FrameworkId :=
  mkCanonicalFrameworkId .classicalU1MaxwellAffine

def quantum_finite_measurement : FrameworkId :=
  mkCanonicalFrameworkId .quantumFiniteMeasurement

def quantum_state_ray : FrameworkId :=
  mkCanonicalFrameworkId .quantumStateRay

def quantum_measurement_scheme : FrameworkId :=
  mkCanonicalFrameworkId .quantumMeasurementScheme

def quantum_singlet_spin : FrameworkId :=
  mkCanonicalFrameworkId .quantumSingletSpin

def probability_finite_hidden_variable : FrameworkId :=
  mkCanonicalFrameworkId .probabilityFiniteHiddenVariable

def probability_deterministic_hidden_variable : FrameworkId :=
  mkCanonicalFrameworkId .probabilityDeterministicHiddenVariable

def probability_stochastic_hidden_variable : FrameworkId :=
  mkCanonicalFrameworkId .probabilityStochasticHiddenVariable

def quantum_gravity_locality : FrameworkId :=
  mkCanonicalFrameworkId .quantumGravityLocality

def duality_framework : FrameworkId :=
  mkCanonicalFrameworkId .dualityFramework

end PhysicsLogic.PaperLogic.Catalog.Frameworks
