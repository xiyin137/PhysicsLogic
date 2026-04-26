import PhysicsLogic.Assumptions
import PhysicsLogic.StringTheory.AdS3CFT2
import PhysicsLogic.QFT.CFT.TwoDimensional.ConformalManifolds
import PhysicsLogic.QFT.CFT.TwoDimensional.CurrentAlgebras

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-- Cross-lane data for D1-D5 conformal-manifold geometry. -/
structure D1D5ConformalGeometryBridgeData where
  stringData : D1D5ConformalManifoldData
  qftData : PhysicsLogic.QFT.CFT.TwoDimensional.D1D5ConformalManifoldGeometryData

/-- Bridge package:
string-side D1-D5 conformal-manifold data aligned with QFT-side geometry data. -/
def D1D5ConformalGeometryBridgePackage
    (data : D1D5ConformalGeometryBridgeData) : Prop :=
  D1D5ConformalManifoldPackage data.stringData /\
  PhysicsLogic.QFT.CFT.TwoDimensional.D1D5ConformalManifoldGeometryPackage
    data.qftData /\
  data.stringData.q1 = data.qftData.q1 /\
  data.stringData.q5 = data.qftData.q5 /\
  data.stringData.gcdCharge = data.qftData.gcdCharge /\
  data.stringData.invariantK = data.qftData.invariantK

/-- Assumption-discharge definition for bridge package for D1-D5 conformal-manifold geometry data. -/
theorem d1_d5_conformal_geometry_bridge_package
    (data : D1D5ConformalGeometryBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3D1D5ConformalManifoldUduality
      (D1D5ConformalManifoldPackage data.stringData))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dD1D5ConformalManifoldQuaternionicQuotient
      (PhysicsLogic.QFT.CFT.TwoDimensional.D1D5ConformalManifoldGeometryPackage
        data.qftData))
    (h_q1 : data.stringData.q1 = data.qftData.q1)
    (h_q5 : data.stringData.q5 = data.qftData.q5)
    (h_gcd : data.stringData.gcdCharge = data.qftData.gcdCharge)
    (h_k : data.stringData.invariantK = data.qftData.invariantK) :
    D1D5ConformalGeometryBridgePackage data := by
  have h_string_pkg : D1D5ConformalManifoldPackage data.stringData :=
    d1_d5_conformal_manifold_package_via_assumption data.stringData h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.D1D5ConformalManifoldGeometryPackage
        data.qftData :=
    PhysicsLogic.QFT.CFT.TwoDimensional.d1_d5_conformal_manifold_geometry_package_via_assumption
      data.qftData h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_q1, h_q5, h_gcd, h_k⟩

/-- Cross-lane data for the D1-D5 attractor/U-duality subspace. -/
structure D1D5AttractorBridgeData where
  stringData : D1D5ConformalManifoldData
  qftData : PhysicsLogic.QFT.CFT.TwoDimensional.D1D5AttractorTauData

/-- Bridge package:
string-side D1-D5 attractor relation aligned with QFT-side `tau` package. -/
def D1D5AttractorBridgePackage
    (data : D1D5AttractorBridgeData) : Prop :=
  D1D5ConformalManifoldPackage data.stringData /\
  PhysicsLogic.QFT.CFT.TwoDimensional.D1D5AttractorTauGamma0Package
    data.qftData /\
  data.stringData.q1 = data.qftData.q1 /\
  data.stringData.q5 = data.qftData.q5 /\
  data.stringData.gcdCharge = data.qftData.gcdCharge /\
  data.stringData.invariantK = data.qftData.gamma0Level /\
  data.stringData.tau = data.qftData.tau /\
  data.stringData.tauTilde = data.qftData.tauTilde

/-- Assumption-discharge definition for bridge package for D1-D5 attractor/U-duality data. -/
theorem d1_d5_attractor_bridge_package
    (data : D1D5AttractorBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3D1D5ConformalManifoldUduality
      (D1D5ConformalManifoldPackage data.stringData))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dD1D5AttractorTauGamma0Level
      (PhysicsLogic.QFT.CFT.TwoDimensional.D1D5AttractorTauGamma0Package
        data.qftData))
    (h_q1 : data.stringData.q1 = data.qftData.q1)
    (h_q5 : data.stringData.q5 = data.qftData.q5)
    (h_gcd : data.stringData.gcdCharge = data.qftData.gcdCharge)
    (h_level : data.stringData.invariantK = data.qftData.gamma0Level)
    (h_tau : data.stringData.tau = data.qftData.tau)
    (h_tau_tilde : data.stringData.tauTilde = data.qftData.tauTilde) :
    D1D5AttractorBridgePackage data := by
  have h_string_pkg : D1D5ConformalManifoldPackage data.stringData :=
    d1_d5_conformal_manifold_package_via_assumption data.stringData h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.D1D5AttractorTauGamma0Package
        data.qftData :=
    PhysicsLogic.QFT.CFT.TwoDimensional.d1_d5_attractor_tau_gamma0_package_via_assumption
      data.qftData h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_q1, h_q5, h_gcd, h_level, h_tau, h_tau_tilde⟩

/-- Cross-lane data for the D1-D5 symmetric-product-orbifold locus. -/
structure D1D5SymmetricOrbifoldBridgeData where
  stringData : D1D5SymmetricOrbifoldData
  qftData : PhysicsLogic.QFT.CFT.TwoDimensional.D1D5SymmetricProductOrbifoldData

/-- Bridge package:
string-side symmetric-orbifold locus aligned with QFT-side arithmetic locus constraints. -/
def D1D5SymmetricOrbifoldBridgePackage
    (data : D1D5SymmetricOrbifoldBridgeData) : Prop :=
  D1D5SymmetricOrbifoldPackage data.stringData /\
  PhysicsLogic.QFT.CFT.TwoDimensional.D1D5SymmetricProductOrbifoldLocusPackage
    data.qftData /\
  data.stringData.q1 = data.qftData.q1 /\
  data.stringData.q5 = data.qftData.q5 /\
  data.stringData.orbifoldSymmetricLocusAtReTauHalf /\
  data.qftData.singularLocusReTau = 0 /\
  data.qftData.symmetricOrbifoldReTau = (1 / 2 : ℝ)

/-- Assumption-discharge definition for bridge package for symmetric-product-orbifold data. -/
theorem d1_d5_symmetric_orbifold_bridge_package
    (data : D1D5SymmetricOrbifoldBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3D1D5SymmetricOrbifoldLocus
      (D1D5SymmetricOrbifoldPackage data.stringData))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dD1D5SymmetricProductOrbifoldLocus
      (PhysicsLogic.QFT.CFT.TwoDimensional.D1D5SymmetricProductOrbifoldLocusPackage
        data.qftData))
    (h_q1 : data.stringData.q1 = data.qftData.q1)
    (h_q5 : data.stringData.q5 = data.qftData.q5) :
    D1D5SymmetricOrbifoldBridgePackage data := by
  have h_string_pkg : D1D5SymmetricOrbifoldPackage data.stringData :=
    d1_d5_symmetric_orbifold_package_via_assumption data.stringData h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.D1D5SymmetricProductOrbifoldLocusPackage
        data.qftData :=
    PhysicsLogic.QFT.CFT.TwoDimensional.d1_d5_symmetric_product_orbifold_locus_package_via_assumption
      data.qftData h_qft
  have h_string_pkg_full : D1D5SymmetricOrbifoldPackage data.stringData := h_string_pkg
  have h_qft_pkg_full :
      PhysicsLogic.QFT.CFT.TwoDimensional.D1D5SymmetricProductOrbifoldLocusPackage
        data.qftData := h_qft_pkg
  rcases h_string_pkg with ⟨_, _, _, h_orbifold_locus, _⟩
  rcases h_qft_pkg with ⟨_, _, _, _, h_qft_singular_re, h_qft_orbifold_re, _, _, _, _⟩
  exact ⟨h_string_pkg_full, h_qft_pkg_full, h_q1, h_q5, h_orbifold_locus,
    h_qft_singular_re, h_qft_orbifold_re⟩

/-- Cross-lane data for bosonic AdS3 WZW level/radius matching. -/
structure AdS3BosonicWzwBridgeData where
  stringData : AdS3BosonicWZWData
  qftData : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2BosonicWzwData

/-- Bridge package:
string-side bosonic AdS3 WZW level/radius relation aligned with QFT-side current-algebra data. -/
def AdS3BosonicWzwBridgePackage
    (data : AdS3BosonicWzwBridgeData) : Prop :=
  AdS3BosonicWZWLevelRadiusRelation data.stringData /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2BosonicWzwLevelRadiusRelation data.qftData /\
  data.stringData.levelK = data.qftData.levelK /\
  data.stringData.radius = data.qftData.radius /\
  data.stringData.alphaPrime = data.qftData.alphaPrime

/-- Assumption-discharge definition for bridge package for bosonic AdS3 WZW level/radius data. -/
theorem ads3_bosonic_wzw_bridge_package
    (data : AdS3BosonicWzwBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3BosonicWzwLevelRadius
      (AdS3BosonicWZWLevelRadiusRelation data.stringData))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dAds3BosonicWzwLevelRadius
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2BosonicWzwLevelRadiusRelation data.qftData))
    (h_level : data.stringData.levelK = data.qftData.levelK)
    (h_radius : data.stringData.radius = data.qftData.radius)
    (h_alpha : data.stringData.alphaPrime = data.qftData.alphaPrime) :
    AdS3BosonicWzwBridgePackage data := by
  have h_string_pkg : AdS3BosonicWZWLevelRadiusRelation data.stringData :=
    ads3_bosonic_wzw_level_radius_relation_via_assumption data.stringData h_string
  have h_qft_pkg : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2BosonicWzwLevelRadiusRelation data.qftData :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_sl2_bosonic_wzw_level_radius_relation_via_assumption data.qftData h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_level, h_radius, h_alpha⟩

/-- Cross-lane data for AdS3 spectral-flow and mass-shell matching. -/
structure AdS3SpectralMassShellBridgeData where
  stringSpectral : AdS3BosonicSpectralFlowData
  stringMassShell : AdS3BosonicMassShellData
  qftSpectral : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2SpectralFlowData
  qftMassShell : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2MassShellData

/-- Operator-level cross-lane data for AdS3 spectral-flow and mass-shell matching. -/
structure AdS3SpectralMassShellOperatorBridgeData
    (H : Type*) [AddCommGroup H] [Module ℂ H] where
  stringSpectral : AdS3BosonicSpectralFlowOperatorData H
  stringMassShell : AdS3BosonicMassShellData
  qftSpectral : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2SpectralFlowOperatorData H
  qftMassShell : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2MassShellData

/-- Bridge package:
string-side AdS3 spectral-flow/mass-shell packages aligned with QFT-side current-algebra constraints. -/
def AdS3SpectralMassShellBridgePackage
    (data : AdS3SpectralMassShellBridgeData) : Prop :=
  AdS3BosonicSpectralFlowPackage data.stringSpectral /\
  AdS3BosonicMassShellPackage data.stringMassShell /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2SpectralFlowAutomorphism data.qftSpectral /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2MassShellEnergyRelation data.qftMassShell /\
  data.stringSpectral.levelK = data.qftSpectral.levelK /\
  data.stringMassShell.levelK = data.qftMassShell.levelK /\
  data.stringSpectral.flowW = data.qftSpectral.flowW /\
  data.stringMassShell.flowW = data.qftMassShell.flowW /\
  data.stringMassShell.j0Three = data.qftMassShell.j0Three

/-- Operator-level bridge package:
string-side AdS3 spectral-flow/mass-shell packages aligned with QFT-side
operator-valued current-algebra constraints. -/
def AdS3SpectralMassShellOperatorBridgePackage
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : AdS3SpectralMassShellOperatorBridgeData H) : Prop :=
  AdS3BosonicSpectralFlowOperatorPackage data.stringSpectral /\
  AdS3BosonicMassShellPackage data.stringMassShell /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2SpectralFlowOperatorAutomorphism data.qftSpectral /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2MassShellEnergyRelation data.qftMassShell /\
  data.stringSpectral.levelK = data.qftSpectral.levelK /\
  data.stringMassShell.levelK = data.qftMassShell.levelK /\
  data.stringSpectral.flowW = data.qftSpectral.flowW /\
  data.stringMassShell.flowW = data.qftMassShell.flowW /\
  data.stringMassShell.j0Three = data.qftMassShell.j0Three

/-- Assumption-discharge definition for bridge package for AdS3 spectral-flow and mass-shell data. -/
theorem ads3_spectral_mass_shell_bridge_package
    (data : AdS3SpectralMassShellBridgeData)
    (h_string_spectral : PhysicsAssumption
      AssumptionId.stringAdS3BosonicSpectralFlow
      (AdS3BosonicSpectralFlowPackage data.stringSpectral))
    (h_string_mass : PhysicsAssumption
      AssumptionId.stringAdS3BosonicMassShell
      (AdS3BosonicMassShellPackage data.stringMassShell))
    (h_qft_spectral : PhysicsAssumption
      AssumptionId.cft2dAds3Sl2SpectralFlowAutomorphism
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2SpectralFlowAutomorphism data.qftSpectral))
    (h_qft_mass : PhysicsAssumption
      AssumptionId.cft2dAds3Sl2MassShellEnergyRelation
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2MassShellEnergyRelation data.qftMassShell))
    (h_k_spectral : data.stringSpectral.levelK = data.qftSpectral.levelK)
    (h_k_mass : data.stringMassShell.levelK = data.qftMassShell.levelK)
    (h_w_spectral : data.stringSpectral.flowW = data.qftSpectral.flowW)
    (h_w_mass : data.stringMassShell.flowW = data.qftMassShell.flowW)
    (h_j0 : data.stringMassShell.j0Three = data.qftMassShell.j0Three) :
    AdS3SpectralMassShellBridgePackage data := by
  have h_string_spectral_pkg : AdS3BosonicSpectralFlowPackage data.stringSpectral :=
    ads3_bosonic_spectral_flow_package_via_assumption data.stringSpectral h_string_spectral
  have h_string_mass_pkg : AdS3BosonicMassShellPackage data.stringMassShell :=
    ads3_bosonic_mass_shell_package_via_assumption data.stringMassShell h_string_mass
  have h_qft_spectral_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2SpectralFlowAutomorphism data.qftSpectral :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_sl2_spectral_flow_automorphism_via_assumption data.qftSpectral h_qft_spectral
  have h_qft_mass_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2MassShellEnergyRelation data.qftMassShell :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_sl2_mass_shell_energy_relation_via_assumption data.qftMassShell h_qft_mass
  exact ⟨h_string_spectral_pkg, h_string_mass_pkg, h_qft_spectral_pkg, h_qft_mass_pkg,
    h_k_spectral, h_k_mass, h_w_spectral, h_w_mass, h_j0⟩

/-- Assumption-discharge definition for operator-level bridge package for AdS3 spectral-flow and mass-shell data. -/
theorem ads3_spectral_mass_shell_operator_bridge_package
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : AdS3SpectralMassShellOperatorBridgeData H)
    (h_string_spectral : PhysicsAssumption
      AssumptionId.stringAdS3BosonicSpectralFlow
      (AdS3BosonicSpectralFlowOperatorPackage data.stringSpectral))
    (h_string_mass : PhysicsAssumption
      AssumptionId.stringAdS3BosonicMassShell
      (AdS3BosonicMassShellPackage data.stringMassShell))
    (h_qft_spectral : PhysicsAssumption
      AssumptionId.cft2dAds3Sl2SpectralFlowAutomorphism
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2SpectralFlowOperatorAutomorphism data.qftSpectral))
    (h_qft_mass : PhysicsAssumption
      AssumptionId.cft2dAds3Sl2MassShellEnergyRelation
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2MassShellEnergyRelation data.qftMassShell))
    (h_k_spectral : data.stringSpectral.levelK = data.qftSpectral.levelK)
    (h_k_mass : data.stringMassShell.levelK = data.qftMassShell.levelK)
    (h_w_spectral : data.stringSpectral.flowW = data.qftSpectral.flowW)
    (h_w_mass : data.stringMassShell.flowW = data.qftMassShell.flowW)
    (h_j0 : data.stringMassShell.j0Three = data.qftMassShell.j0Three) :
    AdS3SpectralMassShellOperatorBridgePackage data := by
  have h_string_spectral_pkg : AdS3BosonicSpectralFlowOperatorPackage data.stringSpectral :=
    ads3_bosonic_spectral_flow_operator_package_via_assumption data.stringSpectral h_string_spectral
  have h_string_mass_pkg : AdS3BosonicMassShellPackage data.stringMassShell :=
    ads3_bosonic_mass_shell_package_via_assumption data.stringMassShell h_string_mass
  have h_qft_spectral_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2SpectralFlowOperatorAutomorphism data.qftSpectral :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_sl2_spectral_flow_operator_automorphism_via_assumption
      data.qftSpectral h_qft_spectral
  have h_qft_mass_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3Sl2MassShellEnergyRelation data.qftMassShell :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_sl2_mass_shell_energy_relation_via_assumption data.qftMassShell h_qft_mass
  exact ⟨h_string_spectral_pkg, h_string_mass_pkg, h_qft_spectral_pkg, h_qft_mass_pkg,
    h_k_spectral, h_k_mass, h_w_spectral, h_w_mass, h_j0⟩

/-- Cross-lane data for purely `(NS,NS)` AdS3xS3xM4 worldsheet matching. -/
structure AdS3NsnsWorldsheetBridgeData where
  stringData : AdS3NSNSSuperstringBackgroundData
  qftData : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsWorldsheetMatterData

/-- Bridge package:
string-side `(NS,NS)` worldsheet background package aligned with QFT-side matter-SCFT package. -/
def AdS3NsnsWorldsheetBridgePackage
    (data : AdS3NsnsWorldsheetBridgeData) : Prop :=
  AdS3NSNSSuperstringBackgroundPackage data.stringData /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsWorldsheetMatterScftPackage data.qftData /\
  data.stringData.levelK = data.qftData.levelK /\
  data.stringData.radius = data.qftData.radius /\
  data.stringData.alphaPrime = data.qftData.alphaPrime /\
  data.stringData.matterCentralCharge = data.qftData.totalMatterCentralCharge

/-- Assumption-discharge definition for bridge package for purely `(NS,NS)` AdS3 worldsheet data. -/
theorem ads3_nsns_worldsheet_bridge_package
    (data : AdS3NsnsWorldsheetBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3NsnsSuperstringWorldsheet
      (AdS3NSNSSuperstringBackgroundPackage data.stringData))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dAds3NsnsWorldsheetMatterScft
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsWorldsheetMatterScftPackage data.qftData))
    (h_level : data.stringData.levelK = data.qftData.levelK)
    (h_radius : data.stringData.radius = data.qftData.radius)
    (h_alpha : data.stringData.alphaPrime = data.qftData.alphaPrime)
    (h_c : data.stringData.matterCentralCharge = data.qftData.totalMatterCentralCharge) :
    AdS3NsnsWorldsheetBridgePackage data := by
  have h_string_pkg : AdS3NSNSSuperstringBackgroundPackage data.stringData :=
    ads3_nsns_superstring_background_package_via_assumption data.stringData h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsWorldsheetMatterScftPackage data.qftData :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_nsns_worldsheet_matter_scft_package_via_assumption data.qftData h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_level, h_radius, h_alpha, h_c⟩

/-- Cross-lane data for `(NS,NS)` AdS3 worldsheet affine-shift and spin-field/GSO constraints. -/
structure AdS3NsnsGsoBridgeData where
  stringData : AdS3NSNSSuperstringBackgroundData
  qftMatterData : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsWorldsheetMatterData
  qftAffineData : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsAffineLevelShiftData
  qftGsoData : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSpinFieldGsoData

/-- Bridge package:
string-side `(NS,NS)` AdS3 worldsheet background aligned with QFT-side matter,
affine-level shifts, and spin-field/GSO constraints. -/
def AdS3NsnsGsoBridgePackage
    (data : AdS3NsnsGsoBridgeData) : Prop :=
  AdS3NSNSSuperstringBackgroundPackage data.stringData /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsWorldsheetMatterScftPackage data.qftMatterData /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsAffineLevelShiftPackage data.qftAffineData /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSpinFieldGsoConstraintPackage data.qftGsoData /\
  data.stringData.levelK = data.qftMatterData.levelK /\
  data.stringData.levelK = data.qftAffineData.levelK /\
  data.stringData.matterCentralCharge = data.qftMatterData.totalMatterCentralCharge /\
  data.qftGsoData.supersymmetryCurrentCount = 16

/-- Assumption-discharge definition for bridge package for `(NS,NS)` AdS3 worldsheet and spin-field/GSO constraints. -/
theorem ads3_nsns_gso_bridge_package
    (data : AdS3NsnsGsoBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3NsnsSuperstringWorldsheet
      (AdS3NSNSSuperstringBackgroundPackage data.stringData))
    (h_qft_matter : PhysicsAssumption
      AssumptionId.cft2dAds3NsnsWorldsheetMatterScft
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsWorldsheetMatterScftPackage data.qftMatterData))
    (h_qft_affine : PhysicsAssumption
      AssumptionId.cft2dAds3NsnsAffineLevelShift
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsAffineLevelShiftPackage data.qftAffineData))
    (h_qft_gso : PhysicsAssumption
      AssumptionId.cft2dAds3NsnsSpinFieldGsoConstraints
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSpinFieldGsoConstraintPackage data.qftGsoData))
    (h_level_matter : data.stringData.levelK = data.qftMatterData.levelK)
    (h_level_affine : data.stringData.levelK = data.qftAffineData.levelK)
    (h_c : data.stringData.matterCentralCharge = data.qftMatterData.totalMatterCentralCharge) :
    AdS3NsnsGsoBridgePackage data := by
  have h_string_pkg : AdS3NSNSSuperstringBackgroundPackage data.stringData :=
    ads3_nsns_superstring_background_package_via_assumption data.stringData h_string
  have h_qft_matter_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsWorldsheetMatterScftPackage data.qftMatterData :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_nsns_worldsheet_matter_scft_package_via_assumption data.qftMatterData h_qft_matter
  have h_qft_affine_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsAffineLevelShiftPackage data.qftAffineData :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_nsns_affine_level_shift_package_via_assumption data.qftAffineData h_qft_affine
  have h_qft_gso_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSpinFieldGsoConstraintPackage data.qftGsoData :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_nsns_spin_field_gso_constraint_package_via_assumption data.qftGsoData h_qft_gso
  have h_qft_gso_pkg_full :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSpinFieldGsoConstraintPackage data.qftGsoData := h_qft_gso_pkg
  rcases h_qft_gso_pkg with ⟨_, _, _, _, _, _, _, h_susy_count⟩
  exact ⟨h_string_pkg, h_qft_matter_pkg, h_qft_affine_pkg, h_qft_gso_pkg_full,
    h_level_matter, h_level_affine, h_c, h_susy_count⟩

/-- Cross-lane data for `(NS,NS)` AdS3 supersymmetric spectral flow and superstring mass shell. -/
structure AdS3NsnsMassShellBridgeData where
  stringMassShell : AdS3NSNSSuperstringMassShellData
  qftSpectral : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSl2SpectralFlowData
  qftMassShell : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSuperstringMassShellData

/-- Operator-level cross-lane data for `(NS,NS)` AdS3 supersymmetric spectral flow. -/
structure AdS3NsnsMassShellOperatorBridgeData
    (H : Type*) [AddCommGroup H] [Module ℂ H] where
  stringMassShell : AdS3NSNSSuperstringMassShellData
  qftSpectral : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSl2SpectralFlowOperatorData H
  qftMassShell : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSuperstringMassShellData

/-- Bridge package:
string-side `(NS,NS)` AdS3 superstring mass-shell/BPS data aligned with QFT-side
supersymmetric `hatSL(2)_k` spectral-flow and mass-shell constraints. -/
def AdS3NsnsMassShellBridgePackage
    (data : AdS3NsnsMassShellBridgeData) : Prop :=
  AdS3NSNSSuperstringMassShellPackage data.stringMassShell /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSl2SpectralFlowAutomorphism data.qftSpectral /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSuperstringMassShellBpsPackage data.qftMassShell /\
  data.stringMassShell.levelK = data.qftMassShell.levelK /\
  data.stringMassShell.levelK = data.qftSpectral.levelK /\
  data.stringMassShell.flowW = data.qftMassShell.flowW /\
  data.stringMassShell.flowW = data.qftSpectral.flowW /\
  data.stringMassShell.spinJ = data.qftMassShell.spinJ /\
  data.stringMassShell.mQuantum = data.qftMassShell.mQuantum /\
  data.stringMassShell.adsDescendantLevel = data.qftMassShell.adsDescendantLevel /\
  data.stringMassShell.suDescendantLevel = data.qftMassShell.suDescendantLevel /\
  data.stringMassShell.internalWeight = data.qftMassShell.internalWeight /\
  data.stringMassShell.suSpin = data.qftMassShell.suSpin /\
  data.stringMassShell.j0Three = data.qftMassShell.j0Three

/-- Operator-level bridge package for `(NS,NS)` AdS3 superstring mass shell:
string-side data aligned with QFT-side operator-valued supersymmetric
`hatSL(2)_k` spectral-flow constraints. -/
def AdS3NsnsMassShellOperatorBridgePackage
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : AdS3NsnsMassShellOperatorBridgeData H) : Prop :=
  AdS3NSNSSuperstringMassShellPackage data.stringMassShell /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSl2SpectralFlowOperatorAutomorphism data.qftSpectral /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSuperstringMassShellBpsPackage data.qftMassShell /\
  data.stringMassShell.levelK = data.qftMassShell.levelK /\
  data.stringMassShell.levelK = data.qftSpectral.levelK /\
  data.stringMassShell.flowW = data.qftMassShell.flowW /\
  data.stringMassShell.flowW = data.qftSpectral.flowW /\
  data.stringMassShell.spinJ = data.qftMassShell.spinJ /\
  data.stringMassShell.mQuantum = data.qftMassShell.mQuantum /\
  data.stringMassShell.adsDescendantLevel = data.qftMassShell.adsDescendantLevel /\
  data.stringMassShell.suDescendantLevel = data.qftMassShell.suDescendantLevel /\
  data.stringMassShell.internalWeight = data.qftMassShell.internalWeight /\
  data.stringMassShell.suSpin = data.qftMassShell.suSpin /\
  data.stringMassShell.j0Three = data.qftMassShell.j0Three

/-- Assumption-discharge definition for bridge package for `(NS,NS)` AdS3 supersymmetric spectral-flow/mass-shell data. -/
theorem ads3_nsns_mass_shell_bridge_package
    (data : AdS3NsnsMassShellBridgeData)
    (h_string_mass : PhysicsAssumption
      AssumptionId.stringAdS3NsnsSuperstringMassShell
      (AdS3NSNSSuperstringMassShellPackage data.stringMassShell))
    (h_qft_spectral : PhysicsAssumption
      AssumptionId.cft2dAds3NsnsSl2SpectralFlowAutomorphism
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSl2SpectralFlowAutomorphism data.qftSpectral))
    (h_qft_mass : PhysicsAssumption
      AssumptionId.cft2dAds3NsnsSuperstringMassShellBps
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSuperstringMassShellBpsPackage data.qftMassShell))
    (h_k_mass : data.stringMassShell.levelK = data.qftMassShell.levelK)
    (h_k_spectral : data.stringMassShell.levelK = data.qftSpectral.levelK)
    (h_w_mass : data.stringMassShell.flowW = data.qftMassShell.flowW)
    (h_w_spectral : data.stringMassShell.flowW = data.qftSpectral.flowW)
    (h_j : data.stringMassShell.spinJ = data.qftMassShell.spinJ)
    (h_m : data.stringMassShell.mQuantum = data.qftMassShell.mQuantum)
    (h_n : data.stringMassShell.adsDescendantLevel = data.qftMassShell.adsDescendantLevel)
    (h_nsu : data.stringMassShell.suDescendantLevel = data.qftMassShell.suDescendantLevel)
    (h_hint : data.stringMassShell.internalWeight = data.qftMassShell.internalWeight)
    (h_jprime : data.stringMassShell.suSpin = data.qftMassShell.suSpin)
    (h_j0 : data.stringMassShell.j0Three = data.qftMassShell.j0Three) :
    AdS3NsnsMassShellBridgePackage data := by
  have h_string_mass_pkg : AdS3NSNSSuperstringMassShellPackage data.stringMassShell :=
    ads3_nsns_superstring_mass_shell_package_via_assumption data.stringMassShell h_string_mass
  have h_qft_spectral_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSl2SpectralFlowAutomorphism data.qftSpectral :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_nsns_sl2_spectral_flow_automorphism_via_assumption
      data.qftSpectral h_qft_spectral
  have h_qft_mass_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSuperstringMassShellBpsPackage data.qftMassShell :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_nsns_superstring_mass_shell_bps_package_via_assumption
      data.qftMassShell h_qft_mass
  exact ⟨h_string_mass_pkg, h_qft_spectral_pkg, h_qft_mass_pkg, h_k_mass, h_k_spectral,
    h_w_mass, h_w_spectral, h_j, h_m, h_n, h_nsu, h_hint, h_jprime, h_j0⟩

/-- Assumption-discharge definition for operator-level bridge package for `(NS,NS)` AdS3 supersymmetric
spectral-flow/mass-shell data. -/
theorem ads3_nsns_mass_shell_operator_bridge_package
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : AdS3NsnsMassShellOperatorBridgeData H)
    (h_string_mass : PhysicsAssumption
      AssumptionId.stringAdS3NsnsSuperstringMassShell
      (AdS3NSNSSuperstringMassShellPackage data.stringMassShell))
    (h_qft_spectral : PhysicsAssumption
      AssumptionId.cft2dAds3NsnsSl2SpectralFlowAutomorphism
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSl2SpectralFlowOperatorAutomorphism data.qftSpectral))
    (h_qft_mass : PhysicsAssumption
      AssumptionId.cft2dAds3NsnsSuperstringMassShellBps
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSuperstringMassShellBpsPackage data.qftMassShell))
    (h_k_mass : data.stringMassShell.levelK = data.qftMassShell.levelK)
    (h_k_spectral : data.stringMassShell.levelK = data.qftSpectral.levelK)
    (h_w_mass : data.stringMassShell.flowW = data.qftMassShell.flowW)
    (h_w_spectral : data.stringMassShell.flowW = data.qftSpectral.flowW)
    (h_j : data.stringMassShell.spinJ = data.qftMassShell.spinJ)
    (h_m : data.stringMassShell.mQuantum = data.qftMassShell.mQuantum)
    (h_n : data.stringMassShell.adsDescendantLevel = data.qftMassShell.adsDescendantLevel)
    (h_nsu : data.stringMassShell.suDescendantLevel = data.qftMassShell.suDescendantLevel)
    (h_hint : data.stringMassShell.internalWeight = data.qftMassShell.internalWeight)
    (h_jprime : data.stringMassShell.suSpin = data.qftMassShell.suSpin)
    (h_j0 : data.stringMassShell.j0Three = data.qftMassShell.j0Three) :
    AdS3NsnsMassShellOperatorBridgePackage data := by
  have h_string_mass_pkg : AdS3NSNSSuperstringMassShellPackage data.stringMassShell :=
    ads3_nsns_superstring_mass_shell_package_via_assumption data.stringMassShell h_string_mass
  have h_qft_spectral_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSl2SpectralFlowOperatorAutomorphism data.qftSpectral :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_nsns_sl2_spectral_flow_operator_automorphism_via_assumption
      data.qftSpectral h_qft_spectral
  have h_qft_mass_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3NsnsSuperstringMassShellBpsPackage data.qftMassShell :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_nsns_superstring_mass_shell_bps_package_via_assumption
      data.qftMassShell h_qft_mass
  exact ⟨h_string_mass_pkg, h_qft_spectral_pkg, h_qft_mass_pkg, h_k_mass, h_k_spectral,
    h_w_mass, h_w_spectral, h_j, h_m, h_n, h_nsu, h_hint, h_jprime, h_j0⟩

/-- Cross-lane data for AdS3 mixed-flux worldsheet deformation and pulsating spectrum. -/
structure AdS3MixedFluxBridgeData where
  stringFlux : AdS3MixedFluxData
  stringPulsating : AdS3MixedFluxPulsatingData
  qftFlux : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxWorldsheetData
  qftPulsating : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingSpectrumData

/-- Bridge package:
string-side mixed-flux parameter/spectrum packages aligned with QFT-side
worldsheet-deformation and pulsating-spectrum constraints. -/
def AdS3MixedFluxBridgePackage
    (data : AdS3MixedFluxBridgeData) : Prop :=
  AdS3MixedFluxPackage data.stringFlux /\
  AdS3MixedFluxPulsatingPackage data.stringPulsating /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxWorldsheetDeformationPackage data.qftFlux /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingSpectrumPackage data.qftPulsating /\
  data.stringFlux.stringCoupling = data.qftFlux.stringCoupling /\
  data.stringFlux.alphaPrime = data.qftFlux.alphaPrime /\
  data.stringFlux.nsFluxK5 = data.qftFlux.nsFluxK5 /\
  data.stringFlux.rrFluxQ5 = data.qftFlux.rrFluxQ5 /\
  data.stringFlux.radius = data.qftFlux.radius /\
  data.stringFlux.mu = data.qftFlux.mu /\
  data.stringPulsating.n = data.qftPulsating.excitationNumber /\
  data.stringPulsating.k = data.qftPulsating.levelK /\
  data.stringPulsating.mu = data.qftPulsating.mu /\
  data.stringPulsating.delta = data.qftPulsating.delta

/-- Assumption-discharge definition for bridge package for AdS3 mixed-flux worldsheet and pulsating-spectrum data. -/
theorem ads3_mixed_flux_bridge_package
    (data : AdS3MixedFluxBridgeData)
    (h_string_flux : PhysicsAssumption
      AssumptionId.stringAdS3MixedFluxParameterization
      (AdS3MixedFluxPackage data.stringFlux))
    (h_string_pulsating : PhysicsAssumption
      AssumptionId.stringAdS3MixedFluxPulsatingShift
      (AdS3MixedFluxPulsatingPackage data.stringPulsating))
    (h_qft_flux : PhysicsAssumption
      AssumptionId.cft2dAds3MixedFluxWorldsheetDeformation
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxWorldsheetDeformationPackage data.qftFlux))
    (h_qft_pulsating : PhysicsAssumption
      AssumptionId.cft2dAds3MixedFluxPulsatingSpectrumShift
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingSpectrumPackage data.qftPulsating))
    (h_g : data.stringFlux.stringCoupling = data.qftFlux.stringCoupling)
    (h_alpha : data.stringFlux.alphaPrime = data.qftFlux.alphaPrime)
    (h_k5 : data.stringFlux.nsFluxK5 = data.qftFlux.nsFluxK5)
    (h_q5 : data.stringFlux.rrFluxQ5 = data.qftFlux.rrFluxQ5)
    (h_r : data.stringFlux.radius = data.qftFlux.radius)
    (h_mu_flux : data.stringFlux.mu = data.qftFlux.mu)
    (h_n : data.stringPulsating.n = data.qftPulsating.excitationNumber)
    (h_k : data.stringPulsating.k = data.qftPulsating.levelK)
    (h_mu_pulsating : data.stringPulsating.mu = data.qftPulsating.mu)
    (h_delta : data.stringPulsating.delta = data.qftPulsating.delta) :
    AdS3MixedFluxBridgePackage data := by
  have h_string_flux_pkg : AdS3MixedFluxPackage data.stringFlux :=
    ads3_mixed_flux_package_via_assumption data.stringFlux h_string_flux
  have h_string_pulsating_pkg : AdS3MixedFluxPulsatingPackage data.stringPulsating :=
    ads3_mixed_flux_pulsating_package_via_assumption data.stringPulsating h_string_pulsating
  have h_qft_flux_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxWorldsheetDeformationPackage data.qftFlux :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_worldsheet_deformation_package_via_assumption
      data.qftFlux h_qft_flux
  have h_qft_pulsating_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingSpectrumPackage data.qftPulsating :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_pulsating_spectrum_package_via_assumption
      data.qftPulsating h_qft_pulsating
  exact ⟨h_string_flux_pkg, h_string_pulsating_pkg, h_qft_flux_pkg, h_qft_pulsating_pkg,
    h_g, h_alpha, h_k5, h_q5, h_r, h_mu_flux, h_n, h_k, h_mu_pulsating, h_delta⟩

/-- Cross-lane data for the mixed-flux parameter-definition block `mu = g_B Q5 / K5`,
`k = K5`. -/
structure AdS3MixedFluxMuKDefinitionBridgeData where
  stringMuK : AdS3MixedFluxMuKDefinitionData
  qftMuK : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxMuKDefinitionCftData

/-- Bridge package:
string-side and QFT-side mixed-flux `mu`/`k` definition data aligned
field-by-field. -/
def AdS3MixedFluxMuKDefinitionBridgePackage
    (data : AdS3MixedFluxMuKDefinitionBridgeData) : Prop :=
  AdS3MixedFluxMuKDefinitionPackage data.stringMuK /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxMuKDefinitionCftPackage data.qftMuK /\
  data.stringMuK.stringCoupling = data.qftMuK.stringCoupling /\
  data.stringMuK.rrFluxQ5 = data.qftMuK.rrFluxQ5 /\
  data.stringMuK.nsFluxK5 = data.qftMuK.nsFluxK5 /\
  data.stringMuK.mu = data.qftMuK.mu /\
  data.stringMuK.levelK = data.qftMuK.levelK

/-- Assumption-discharge definition for bridge package for mixed-flux `mu`/`k` definition data. -/
theorem ads3_mixed_flux_mu_k_definition_bridge_package
    (data : AdS3MixedFluxMuKDefinitionBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3MixedFluxMuKDefinition
      (AdS3MixedFluxMuKDefinitionPackage data.stringMuK))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dAds3MixedFluxMuKDefinition
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxMuKDefinitionCftPackage
        data.qftMuK))
    (h_g : data.stringMuK.stringCoupling = data.qftMuK.stringCoupling)
    (h_q5 : data.stringMuK.rrFluxQ5 = data.qftMuK.rrFluxQ5)
    (h_k5 : data.stringMuK.nsFluxK5 = data.qftMuK.nsFluxK5)
    (h_mu : data.stringMuK.mu = data.qftMuK.mu)
    (h_k : data.stringMuK.levelK = data.qftMuK.levelK) :
    AdS3MixedFluxMuKDefinitionBridgePackage data := by
  have h_string_pkg : AdS3MixedFluxMuKDefinitionPackage data.stringMuK :=
    ads3_mixed_flux_mu_k_definition_package_via_assumption data.stringMuK h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxMuKDefinitionCftPackage
        data.qftMuK :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_mu_k_definition_cft_package_via_assumption
      data.qftMuK h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_g, h_q5, h_k5, h_mu, h_k⟩

/-- Cross-lane data for the mixed-flux pulsating turning-point relation. -/
structure AdS3MixedFluxPulsatingTurningPointBridgeData where
  stringTurningPoint : AdS3MixedFluxPulsatingTurningPointData
  qftTurningPoint :
    PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingTurningPointCftData

/-- Bridge package:
string-side and QFT-side mixed-flux pulsating turning-point data aligned
field-by-field. -/
def AdS3MixedFluxPulsatingTurningPointBridgePackage
    (data : AdS3MixedFluxPulsatingTurningPointBridgeData) : Prop :=
  AdS3MixedFluxPulsatingTurningPointPackage data.stringTurningPoint /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingTurningPointCftPackage
    data.qftTurningPoint /\
  data.stringTurningPoint.alphaPrime = data.qftTurningPoint.alphaPrime /\
  data.stringTurningPoint.radiusSquared = data.qftTurningPoint.radiusSquared /\
  data.stringTurningPoint.k5Flux = data.qftTurningPoint.k5Flux /\
  data.stringTurningPoint.maximalRadius = data.qftTurningPoint.maximalRadius /\
  data.stringTurningPoint.turningPointScalingDimension = data.qftTurningPoint.turningPointScalingDimension /\
  data.stringTurningPoint.radialVelocityAtTurningPoint =
    data.qftTurningPoint.radialVelocityAtTurningPoint /\
  PhysicsLogic.SourceClaimAlignment data.stringTurningPoint.maximalRadiusIsTurningPoint
    data.qftTurningPoint.maximalRadiusIsTurningPoint

/-- Assumption-discharge definition for bridge package for mixed-flux pulsating turning-point data. -/
theorem ads3_mixed_flux_pulsating_turning_point_bridge_package
    (data : AdS3MixedFluxPulsatingTurningPointBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3MixedFluxPulsatingTurningPoint
      (AdS3MixedFluxPulsatingTurningPointPackage data.stringTurningPoint))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dAds3MixedFluxPulsatingTurningPoint
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingTurningPointCftPackage
        data.qftTurningPoint))
    (h_alpha : data.stringTurningPoint.alphaPrime = data.qftTurningPoint.alphaPrime)
    (h_r2 : data.stringTurningPoint.radiusSquared = data.qftTurningPoint.radiusSquared)
    (h_k5 : data.stringTurningPoint.k5Flux = data.qftTurningPoint.k5Flux)
    (h_r0 : data.stringTurningPoint.maximalRadius = data.qftTurningPoint.maximalRadius)
    (h_delta : data.stringTurningPoint.turningPointScalingDimension = data.qftTurningPoint.turningPointScalingDimension)
    (h_rdot :
      data.stringTurningPoint.radialVelocityAtTurningPoint =
        data.qftTurningPoint.radialVelocityAtTurningPoint)
    (h_turning :
      PhysicsLogic.SourceClaimAlignment data.stringTurningPoint.maximalRadiusIsTurningPoint
        data.qftTurningPoint.maximalRadiusIsTurningPoint) :
    AdS3MixedFluxPulsatingTurningPointBridgePackage data := by
  have h_string_pkg :
      AdS3MixedFluxPulsatingTurningPointPackage data.stringTurningPoint :=
    ads3_mixed_flux_pulsating_turning_point_package_via_assumption data.stringTurningPoint h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingTurningPointCftPackage
        data.qftTurningPoint :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_pulsating_turning_point_cft_package_via_assumption
      data.qftTurningPoint h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_alpha, h_r2, h_k5, h_r0, h_delta, h_rdot, h_turning⟩

/-- Cross-lane data for mixed-flux pulsating integral quantization. -/
structure AdS3MixedFluxPulsatingIntegralQuantizationBridgeData where
  stringIntegral : AdS3MixedFluxPulsatingIntegralQuantizationData
  qftIntegral :
    PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingIntegralQuantizationCftData

/-- Bridge package:
string-side and QFT-side mixed-flux pulsating integral-quantization data
aligned field-by-field. -/
def AdS3MixedFluxPulsatingIntegralQuantizationBridgePackage
    (data : AdS3MixedFluxPulsatingIntegralQuantizationBridgeData) : Prop :=
  AdS3MixedFluxPulsatingIntegralQuantizationPackage data.stringIntegral /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingIntegralQuantizationCftPackage
    data.qftIntegral /\
  data.stringIntegral.alphaPrime = data.qftIntegral.alphaPrime /\
  data.stringIntegral.radiusSquared = data.qftIntegral.radiusSquared /\
  data.stringIntegral.excitationNumber = data.qftIntegral.excitationNumber /\
  data.stringIntegral.maximalRadius = data.qftIntegral.maximalRadius /\
  data.stringIntegral.bohrSommerfeldPeriod = data.qftIntegral.bohrSommerfeldPeriod /\
  PhysicsLogic.SourceClaimAlignment data.stringIntegral.bohrSommerfeldPeriodRepresentsTwoPi
    data.qftIntegral.bohrSommerfeldPeriodRepresentsTwoPi /\
  data.stringIntegral.bohrSommerfeldIntegral = data.qftIntegral.bohrSommerfeldIntegral

/-- Assumption-discharge definition for bridge package for mixed-flux pulsating integral-quantization data. -/
theorem ads3_mixed_flux_pulsating_integral_quantization_bridge_package
    (data : AdS3MixedFluxPulsatingIntegralQuantizationBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3MixedFluxPulsatingIntegralQuantization
      (AdS3MixedFluxPulsatingIntegralQuantizationPackage data.stringIntegral))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dAds3MixedFluxPulsatingIntegralQuantization
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingIntegralQuantizationCftPackage
        data.qftIntegral))
    (h_alpha : data.stringIntegral.alphaPrime = data.qftIntegral.alphaPrime)
    (h_r2 : data.stringIntegral.radiusSquared = data.qftIntegral.radiusSquared)
    (h_n : data.stringIntegral.excitationNumber = data.qftIntegral.excitationNumber)
    (h_r0 : data.stringIntegral.maximalRadius = data.qftIntegral.maximalRadius)
    (h_period : data.stringIntegral.bohrSommerfeldPeriod = data.qftIntegral.bohrSommerfeldPeriod)
    (h_period_two_pi :
      PhysicsLogic.SourceClaimAlignment data.stringIntegral.bohrSommerfeldPeriodRepresentsTwoPi
        data.qftIntegral.bohrSommerfeldPeriodRepresentsTwoPi)
    (h_integral :
      data.stringIntegral.bohrSommerfeldIntegral = data.qftIntegral.bohrSommerfeldIntegral) :
    AdS3MixedFluxPulsatingIntegralQuantizationBridgePackage data := by
  have h_string_pkg : AdS3MixedFluxPulsatingIntegralQuantizationPackage data.stringIntegral :=
    ads3_mixed_flux_pulsating_integral_quantization_package_via_assumption data.stringIntegral h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingIntegralQuantizationCftPackage
        data.qftIntegral :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_pulsating_integral_quantization_cft_package_via_assumption
      data.qftIntegral h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_alpha, h_r2, h_n, h_r0, h_period, h_period_two_pi, h_integral⟩

/-- Cross-lane data for mixed-flux pulsating Bohr-Sommerfeld quantization. -/
structure AdS3MixedFluxPulsatingBohrSommerfeldBridgeData where
  stringBohr : AdS3MixedFluxPulsatingBohrSommerfeldData
  qftBohr : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingBohrSommerfeldCftData

/-- Bridge package:
compositional bridge requiring both turning-point and integral-quantization
sub-bridges, alongside lane-level Bohr-Sommerfeld composition packages. -/
def AdS3MixedFluxPulsatingBohrSommerfeldBridgePackage
    (data : AdS3MixedFluxPulsatingBohrSommerfeldBridgeData) : Prop :=
  AdS3MixedFluxPulsatingBohrSommerfeldPackage data.stringBohr /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingBohrSommerfeldCftPackage
    data.qftBohr /\
  AdS3MixedFluxPulsatingTurningPointBridgePackage
    { stringTurningPoint := data.stringBohr.turningPoint
      qftTurningPoint := data.qftBohr.turningPoint } /\
  AdS3MixedFluxPulsatingIntegralQuantizationBridgePackage
    { stringIntegral := data.stringBohr.integral
      qftIntegral := data.qftBohr.integral }

/-- Assumption-discharge definition for bridge package for mixed-flux pulsating Bohr-Sommerfeld data. -/
theorem ads3_mixed_flux_pulsating_bohr_sommerfeld_bridge_package
    (data : AdS3MixedFluxPulsatingBohrSommerfeldBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3MixedFluxPulsatingBohrSommerfeld
      (AdS3MixedFluxPulsatingBohrSommerfeldPackage data.stringBohr))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dAds3MixedFluxPulsatingBohrSommerfeld
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingBohrSommerfeldCftPackage
        data.qftBohr))
    (h_turn_alpha :
      data.stringBohr.turningPoint.alphaPrime = data.qftBohr.turningPoint.alphaPrime)
    (h_turn_r2 :
      data.stringBohr.turningPoint.radiusSquared = data.qftBohr.turningPoint.radiusSquared)
    (h_turn_k5 :
      data.stringBohr.turningPoint.k5Flux = data.qftBohr.turningPoint.k5Flux)
    (h_turn_r0 :
      data.stringBohr.turningPoint.maximalRadius = data.qftBohr.turningPoint.maximalRadius)
    (h_turn_delta :
      data.stringBohr.turningPoint.turningPointScalingDimension = data.qftBohr.turningPoint.turningPointScalingDimension)
    (h_turn_rdot :
      data.stringBohr.turningPoint.radialVelocityAtTurningPoint =
        data.qftBohr.turningPoint.radialVelocityAtTurningPoint)
    (h_turn_flag :
      PhysicsLogic.SourceClaimAlignment data.stringBohr.turningPoint.maximalRadiusIsTurningPoint
        data.qftBohr.turningPoint.maximalRadiusIsTurningPoint)
    (h_int_alpha :
      data.stringBohr.integral.alphaPrime = data.qftBohr.integral.alphaPrime)
    (h_int_r2 :
      data.stringBohr.integral.radiusSquared = data.qftBohr.integral.radiusSquared)
    (h_int_n :
      data.stringBohr.integral.excitationNumber = data.qftBohr.integral.excitationNumber)
    (h_int_r0 :
      data.stringBohr.integral.maximalRadius = data.qftBohr.integral.maximalRadius)
    (h_int_period :
      data.stringBohr.integral.bohrSommerfeldPeriod = data.qftBohr.integral.bohrSommerfeldPeriod)
    (h_int_period_flag :
      PhysicsLogic.SourceClaimAlignment data.stringBohr.integral.bohrSommerfeldPeriodRepresentsTwoPi
        data.qftBohr.integral.bohrSommerfeldPeriodRepresentsTwoPi)
    (h_int_integral :
      data.stringBohr.integral.bohrSommerfeldIntegral = data.qftBohr.integral.bohrSommerfeldIntegral) :
    AdS3MixedFluxPulsatingBohrSommerfeldBridgePackage data := by
  have h_string_pkg : AdS3MixedFluxPulsatingBohrSommerfeldPackage data.stringBohr :=
    ads3_mixed_flux_pulsating_bohr_sommerfeld_package_via_assumption data.stringBohr h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingBohrSommerfeldCftPackage
        data.qftBohr :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_pulsating_bohr_sommerfeld_cft_package_via_assumption
      data.qftBohr h_qft
  have h_string_bohr_pkg : AdS3MixedFluxPulsatingBohrSommerfeldPackage data.stringBohr :=
    h_string_pkg
  have h_qft_bohr_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingBohrSommerfeldCftPackage
        data.qftBohr :=
    h_qft_pkg
  rcases h_string_pkg with ⟨h_string_turning, h_string_integral, _, _, _⟩
  rcases h_qft_pkg with ⟨h_qft_turning, h_qft_integral, _, _, _⟩
  have h_turning_bridge :
      AdS3MixedFluxPulsatingTurningPointBridgePackage
        { stringTurningPoint := data.stringBohr.turningPoint
          qftTurningPoint := data.qftBohr.turningPoint } := by
    exact ⟨h_string_turning, h_qft_turning, h_turn_alpha, h_turn_r2, h_turn_k5, h_turn_r0,
      h_turn_delta, h_turn_rdot, h_turn_flag⟩
  have h_integral_bridge :
      AdS3MixedFluxPulsatingIntegralQuantizationBridgePackage
        { stringIntegral := data.stringBohr.integral
          qftIntegral := data.qftBohr.integral } := by
    exact ⟨h_string_integral, h_qft_integral, h_int_alpha, h_int_r2, h_int_n, h_int_r0,
      h_int_period, h_int_period_flag, h_int_integral⟩
  exact ⟨h_string_bohr_pkg, h_qft_bohr_pkg, h_turning_bridge, h_integral_bridge⟩

/-- Cross-lane data for compositional reconstruction of the mixed-flux small-`mu`
pulsating spectrum. -/
structure AdS3MixedFluxPulsatingCompositionalBridgeData where
  stringCompositional : AdS3MixedFluxPulsatingCompositionalData
  qftCompositional :
    PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingSpectrumCompositionalData

/-- Bridge package for compositional mixed-flux small-`mu` pulsating spectrum:
lane-level compositional reconstructions with aligned observables
`n`, `k`, `mu`, and `Delta`. -/
def AdS3MixedFluxPulsatingCompositionalBridgePackage
    (data : AdS3MixedFluxPulsatingCompositionalBridgeData) : Prop :=
  AdS3MixedFluxPulsatingPackage data.stringCompositional.pulsating /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingSpectrumPackage
    data.qftCompositional.spectrum /\
  data.stringCompositional.pulsating.n = data.qftCompositional.spectrum.excitationNumber /\
  data.stringCompositional.pulsating.k = data.qftCompositional.spectrum.levelK /\
  data.stringCompositional.pulsating.mu = data.qftCompositional.spectrum.mu /\
  data.stringCompositional.pulsating.delta = data.qftCompositional.spectrum.delta

/-- Reconstruct the cross-lane mixed-flux small-`mu` pulsating spectrum bridge
from compositional lane packages and observable identifications. -/
theorem ads3_mixed_flux_pulsating_compositional_bridge_package
    (data : AdS3MixedFluxPulsatingCompositionalBridgeData)
    (h_string : AdS3MixedFluxPulsatingCompositionalPackage data.stringCompositional)
    (h_qft :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingSpectrumCompositionalPackage
        data.qftCompositional)
    (h_n :
      data.stringCompositional.pulsating.n = data.qftCompositional.spectrum.excitationNumber)
    (h_k :
      data.stringCompositional.pulsating.k = data.qftCompositional.spectrum.levelK)
    (h_mu :
      data.stringCompositional.pulsating.mu = data.qftCompositional.spectrum.mu)
    (h_delta :
      data.stringCompositional.pulsating.delta = data.qftCompositional.spectrum.delta) :
    AdS3MixedFluxPulsatingCompositionalBridgePackage data := by
  have h_string_pkg :
      AdS3MixedFluxPulsatingPackage data.stringCompositional.pulsating :=
    ads3_mixed_flux_pulsating_package_from_compositional data.stringCompositional h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingSpectrumPackage
        data.qftCompositional.spectrum :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_pulsating_spectrum_package_from_compositional
      data.qftCompositional h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_n, h_k, h_mu, h_delta⟩

/-- Cross-lane data for the mixed-flux pulsating-threshold relation. -/
structure AdS3MixedFluxPulsatingThresholdBridgeData where
  stringThreshold : AdS3MixedFluxPulsatingThresholdData
  qftThreshold : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingThresholdCftData

/-- Bridge package:
string-side and QFT-side mixed-flux pulsating-threshold data aligned
field-by-field. -/
def AdS3MixedFluxPulsatingThresholdBridgePackage
    (data : AdS3MixedFluxPulsatingThresholdBridgeData) : Prop :=
  AdS3MixedFluxPulsatingThresholdPackage data.stringThreshold /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingThresholdCftPackage
    data.qftThreshold /\
  data.stringThreshold.excitationNumber = data.qftThreshold.excitationNumber /\
  data.stringThreshold.levelK = data.qftThreshold.levelK /\
  data.stringThreshold.poleExcitationNumber = data.qftThreshold.poleExcitationNumber /\
  data.stringThreshold.muOrderTwoCorrectionDenominator =
    data.qftThreshold.muOrderTwoCorrectionDenominator /\
  data.stringThreshold.shortStringScalingDimensionAtPole = data.qftThreshold.shortStringScalingDimensionAtPole /\
  data.stringThreshold.nsnsLongStringThresholdDimension =
    data.qftThreshold.nsnsLongStringThresholdDimension

/-- Assumption-discharge definition for bridge package for mixed-flux pulsating-threshold data. -/
theorem ads3_mixed_flux_pulsating_threshold_bridge_package
    (data : AdS3MixedFluxPulsatingThresholdBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3MixedFluxPulsatingThresholdPole
      (AdS3MixedFluxPulsatingThresholdPackage data.stringThreshold))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dAds3MixedFluxPulsatingThresholdPole
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingThresholdCftPackage
        data.qftThreshold))
    (h_n : data.stringThreshold.excitationNumber = data.qftThreshold.excitationNumber)
    (h_k : data.stringThreshold.levelK = data.qftThreshold.levelK)
    (h_npole :
      data.stringThreshold.poleExcitationNumber = data.qftThreshold.poleExcitationNumber)
    (h_den :
      data.stringThreshold.muOrderTwoCorrectionDenominator =
        data.qftThreshold.muOrderTwoCorrectionDenominator)
    (h_energy :
      data.stringThreshold.shortStringScalingDimensionAtPole = data.qftThreshold.shortStringScalingDimensionAtPole)
    (h_threshold :
      data.stringThreshold.nsnsLongStringThresholdDimension =
        data.qftThreshold.nsnsLongStringThresholdDimension) :
    AdS3MixedFluxPulsatingThresholdBridgePackage data := by
  have h_string_pkg :
      AdS3MixedFluxPulsatingThresholdPackage data.stringThreshold :=
    ads3_mixed_flux_pulsating_threshold_package_via_assumption data.stringThreshold h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingThresholdCftPackage
        data.qftThreshold :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_pulsating_threshold_cft_package_via_assumption
      data.qftThreshold h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_n, h_k, h_npole, h_den, h_energy, h_threshold⟩

/-- Cross-lane data for mixed-flux long-string threshold/discretization transition. -/
structure AdS3MixedFluxLongStringTransitionBridgeData where
  stringTransition : AdS3MixedFluxLongStringTransitionData
  qftFlux : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxWorldsheetData

/-- Bridge package:
string-side and QFT-side mixed-flux long-string transition data aligned across
threshold, continuum/discrete behavior, and boundary-reaching conditions. -/
def AdS3MixedFluxLongStringTransitionBridgePackage
    (data : AdS3MixedFluxLongStringTransitionBridgeData) : Prop :=
  AdS3MixedFluxLongStringTransitionPackage data.stringTransition /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxWorldsheetDeformationPackage data.qftFlux /\
  data.stringTransition.nsFluxK5 = data.qftFlux.nsFluxK5 /\
  data.stringTransition.mu = data.qftFlux.mu /\
  PhysicsLogic.SourceClaimAlignment data.stringTransition.longStringContinuumPresent
    data.qftFlux.longStringContinuumPresent /\
  PhysicsLogic.SourceClaimAlignment data.stringTransition.longStringSpectrumDiscrete
    data.qftFlux.longStringSpectrumDiscrete /\
  PhysicsLogic.SourceClaimAlignment data.stringTransition.shortLongDistinctionSharp
    data.qftFlux.shortLongDistinctionSharp /\
  PhysicsLogic.SourceClaimAlignment data.stringTransition.longStringsReachBoundaryAtFiniteEnergy
    data.qftFlux.longStringsReachBoundaryAtFiniteEnergy /\
  data.stringTransition.nsnsLongStringThresholdDimension =
    data.qftFlux.nsnsLongStringThresholdDimension

/-- Assumption-discharge definition for bridge package for mixed-flux long-string transition data. -/
theorem ads3_mixed_flux_long_string_transition_bridge_package
    (data : AdS3MixedFluxLongStringTransitionBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3MixedFluxLongStringSpectrumTransition
      (AdS3MixedFluxLongStringTransitionPackage data.stringTransition))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dAds3MixedFluxWorldsheetDeformation
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxWorldsheetDeformationPackage
        data.qftFlux))
    (h_k5 : data.stringTransition.nsFluxK5 = data.qftFlux.nsFluxK5)
    (h_mu : data.stringTransition.mu = data.qftFlux.mu)
    (h_cont :
      PhysicsLogic.SourceClaimAlignment data.stringTransition.longStringContinuumPresent
        data.qftFlux.longStringContinuumPresent)
    (h_disc :
      PhysicsLogic.SourceClaimAlignment data.stringTransition.longStringSpectrumDiscrete
        data.qftFlux.longStringSpectrumDiscrete)
    (h_sharp :
      PhysicsLogic.SourceClaimAlignment data.stringTransition.shortLongDistinctionSharp
        data.qftFlux.shortLongDistinctionSharp)
    (h_boundary :
      PhysicsLogic.SourceClaimAlignment data.stringTransition.longStringsReachBoundaryAtFiniteEnergy
        data.qftFlux.longStringsReachBoundaryAtFiniteEnergy)
    (h_threshold :
      data.stringTransition.nsnsLongStringThresholdDimension =
        data.qftFlux.nsnsLongStringThresholdDimension) :
    AdS3MixedFluxLongStringTransitionBridgePackage data := by
  have h_string_pkg :
      AdS3MixedFluxLongStringTransitionPackage data.stringTransition :=
    ads3_mixed_flux_long_string_transition_package_via_assumption data.stringTransition h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxWorldsheetDeformationPackage
        data.qftFlux :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_worldsheet_deformation_package_via_assumption
      data.qftFlux h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_k5, h_mu, h_cont, h_disc, h_sharp, h_boundary,
    h_threshold⟩

/-- Cross-lane data for mixed-flux RR-deformation SFT recursion and mass-shift packages. -/
structure AdS3MixedFluxSftMassShiftBridgeData where
  stringSft : AdS3MixedFluxSftRrDeformationData
  stringMassShift : AdS3MixedFluxMassShiftFromFourPointData
  qftSft : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxSftRrDeformationCftData
  qftMassShift :
    PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxMassShiftFromFourPointCftData

/-- Bridge package:
string-side mixed-flux RR-deformation SFT/mass-shift packages aligned with
QFT-side worldsheet-CFT/SFT abstractions of the same data. -/
def AdS3MixedFluxSftMassShiftBridgePackage
    (data : AdS3MixedFluxSftMassShiftBridgeData) : Prop :=
  AdS3MixedFluxSftRrDeformationPackage data.stringSft /\
  AdS3MixedFluxMassShiftFromFourPointPackage data.stringMassShift /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxSftRrDeformationCftPackage data.qftSft /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxMassShiftFromFourPointCftPackage
    data.qftMassShift /\
  data.stringSft.mu = data.qftSft.mu /\
  data.stringSft.levelK = data.qftSft.levelK /\
  PhysicsLogic.SourceClaimAlignment data.stringSft.firstOrderRrVertex
    data.qftSft.firstOrderRrVertex /\
  PhysicsLogic.SourceClaimAlignment data.stringSft.projectedTwoStringBracketVanishesAtFiniteK
    data.qftSft.projectedTwoStringBracketVanishesAtFiniteK /\
  PhysicsLogic.SourceClaimAlignment data.stringSft.secondOrderFieldSetToZero
    data.qftSft.secondOrderFieldSetToZero /\
  PhysicsLogic.SourceClaimAlignment data.stringSft.secondOrderCorrectionUsesSiegelResolvent
    data.qftSft.secondOrderCorrectionUsesSiegelResolvent /\
  data.stringSft.secondOrderEquationCoefficient = data.qftSft.secondOrderEquationCoefficient /\
  PhysicsLogic.SourceClaimAlignment data.stringSft.largeKNormalizationMatching
    data.qftSft.largeKNormalizationMatching /\
  data.stringMassShift.mu = data.qftMassShift.mu /\
  data.stringMassShift.alphaPrime = data.qftMassShift.alphaPrime /\
  data.stringMassShift.scalingDimensionMu = data.qftMassShift.scalingDimensionMu /\
  data.stringMassShift.scalingDimensionZero = data.qftMassShift.scalingDimensionZero /\
  data.stringMassShift.massSquaredShift = data.qftMassShift.massSquaredShift /\
  data.stringMassShift.fourPointAmplitude = data.qftMassShift.fourPointAmplitude /\
  PhysicsLogic.SourceClaimAlignment data.stringMassShift.noZeroWeightInWOneBracket
    data.qftMassShift.noZeroWeightInWOneBracket /\
  PhysicsLogic.SourceClaimAlignment data.stringMassShift.noZeroWeightInNestedBracket
    data.qftMassShift.noZeroWeightInNestedBracket

/-- Assumption-discharge definition for bridge package for mixed-flux RR-deformation SFT recursion and mass-shift data. -/
theorem ads3_mixed_flux_sft_mass_shift_bridge_package
    (data : AdS3MixedFluxSftMassShiftBridgeData)
    (h_string_sft : PhysicsAssumption
      AssumptionId.stringAdS3MixedFluxSftRrDeformation
      (AdS3MixedFluxSftRrDeformationPackage data.stringSft))
    (h_string_mass : PhysicsAssumption
      AssumptionId.stringAdS3MixedFluxMassShiftFromFourPoint
      (AdS3MixedFluxMassShiftFromFourPointPackage data.stringMassShift))
    (h_qft_sft : PhysicsAssumption
      AssumptionId.cft2dAds3MixedFluxSftRrDeformation
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxSftRrDeformationCftPackage
        data.qftSft))
    (h_qft_mass : PhysicsAssumption
      AssumptionId.cft2dAds3MixedFluxMassShiftFromFourPoint
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxMassShiftFromFourPointCftPackage
        data.qftMassShift))
    (h_mu_sft : data.stringSft.mu = data.qftSft.mu)
    (h_k_sft : data.stringSft.levelK = data.qftSft.levelK)
    (h_first_vertex :
      PhysicsLogic.SourceClaimAlignment data.stringSft.firstOrderRrVertex
        data.qftSft.firstOrderRrVertex)
    (h_projected_bracket :
      PhysicsLogic.SourceClaimAlignment data.stringSft.projectedTwoStringBracketVanishesAtFiniteK
        data.qftSft.projectedTwoStringBracketVanishesAtFiniteK)
    (h_second_zero :
      PhysicsLogic.SourceClaimAlignment data.stringSft.secondOrderFieldSetToZero
        data.qftSft.secondOrderFieldSetToZero)
    (h_siegel :
      PhysicsLogic.SourceClaimAlignment data.stringSft.secondOrderCorrectionUsesSiegelResolvent
        data.qftSft.secondOrderCorrectionUsesSiegelResolvent)
    (h_coeff :
      data.stringSft.secondOrderEquationCoefficient = data.qftSft.secondOrderEquationCoefficient)
    (h_largek_sft :
      PhysicsLogic.SourceClaimAlignment data.stringSft.largeKNormalizationMatching
        data.qftSft.largeKNormalizationMatching)
    (h_mu_mass : data.stringMassShift.mu = data.qftMassShift.mu)
    (h_alpha : data.stringMassShift.alphaPrime = data.qftMassShift.alphaPrime)
    (h_delta_mu :
      data.stringMassShift.scalingDimensionMu = data.qftMassShift.scalingDimensionMu)
    (h_delta_zero :
      data.stringMassShift.scalingDimensionZero = data.qftMassShift.scalingDimensionZero)
    (h_dm2 : data.stringMassShift.massSquaredShift = data.qftMassShift.massSquaredShift)
    (h_a04 : data.stringMassShift.fourPointAmplitude = data.qftMassShift.fourPointAmplitude)
    (h_no_w1 :
      PhysicsLogic.SourceClaimAlignment data.stringMassShift.noZeroWeightInWOneBracket
        data.qftMassShift.noZeroWeightInWOneBracket)
    (h_no_nested :
      PhysicsLogic.SourceClaimAlignment data.stringMassShift.noZeroWeightInNestedBracket
        data.qftMassShift.noZeroWeightInNestedBracket) :
    AdS3MixedFluxSftMassShiftBridgePackage data := by
  have h_string_sft_pkg : AdS3MixedFluxSftRrDeformationPackage data.stringSft :=
    ads3_mixed_flux_sft_rr_deformation_package_via_assumption data.stringSft h_string_sft
  have h_string_mass_pkg : AdS3MixedFluxMassShiftFromFourPointPackage data.stringMassShift :=
    ads3_mixed_flux_mass_shift_from_four_point_package_via_assumption data.stringMassShift h_string_mass
  have h_qft_sft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxSftRrDeformationCftPackage data.qftSft :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_sft_rr_deformation_cft_package_via_assumption
      data.qftSft h_qft_sft
  have h_qft_mass_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxMassShiftFromFourPointCftPackage
        data.qftMassShift :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_mass_shift_from_four_point_cft_package_via_assumption
      data.qftMassShift h_qft_mass
  exact ⟨h_string_sft_pkg, h_string_mass_pkg, h_qft_sft_pkg, h_qft_mass_pkg,
    h_mu_sft, h_k_sft, h_first_vertex, h_projected_bracket, h_second_zero, h_siegel,
    h_coeff, h_largek_sft, h_mu_mass, h_alpha, h_delta_mu, h_delta_zero, h_dm2, h_a04,
    h_no_w1, h_no_nested⟩

/-- Cross-lane data for consistency between semiclassical pulsating shifts and
RR four-point mass-shift relations. -/
structure AdS3MixedFluxPulsatingMassShiftConsistencyBridgeData where
  stringConsistency : AdS3MixedFluxPulsatingMassShiftConsistencyData
  qftConsistency :
    PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingMassShiftConsistencyCftData

/-- Bridge package:
string-side and QFT-side pulsating/mass-shift consistency packages aligned
across shared physical observables. -/
def AdS3MixedFluxPulsatingMassShiftConsistencyBridgePackage
    (data : AdS3MixedFluxPulsatingMassShiftConsistencyBridgeData) : Prop :=
  AdS3MixedFluxPulsatingMassShiftConsistencyPackage data.stringConsistency /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingMassShiftConsistencyCftPackage
    data.qftConsistency /\
  data.stringConsistency.pulsating.n = data.qftConsistency.spectrum.excitationNumber /\
  data.stringConsistency.pulsating.k = data.qftConsistency.spectrum.levelK /\
  data.stringConsistency.pulsating.mu = data.qftConsistency.spectrum.mu /\
  data.stringConsistency.pulsating.delta = data.qftConsistency.spectrum.delta /\
  data.stringConsistency.massShift.scalingDimensionZero =
    data.qftConsistency.massShift.scalingDimensionZero /\
  data.stringConsistency.massShift.massSquaredShift =
    data.qftConsistency.massShift.massSquaredShift /\
  data.stringConsistency.massShift.fourPointAmplitude =
    data.qftConsistency.massShift.fourPointAmplitude /\
  PhysicsLogic.SourceClaimAlignment data.stringConsistency.massShift.noZeroWeightInWOneBracket
    data.qftConsistency.massShift.noZeroWeightInWOneBracket /\
  PhysicsLogic.SourceClaimAlignment data.stringConsistency.massShift.noZeroWeightInNestedBracket
    data.qftConsistency.massShift.noZeroWeightInNestedBracket

/-- Assemble the cross-lane pulsating/mass-shift consistency bridge from lane
packages and observable identifications. -/
theorem ads3_mixed_flux_pulsating_mass_shift_consistency_bridge_package
    (data : AdS3MixedFluxPulsatingMassShiftConsistencyBridgeData)
    (h_string : AdS3MixedFluxPulsatingMassShiftConsistencyPackage data.stringConsistency)
    (h_qft :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingMassShiftConsistencyCftPackage
        data.qftConsistency)
    (h_n : data.stringConsistency.pulsating.n = data.qftConsistency.spectrum.excitationNumber)
    (h_k : data.stringConsistency.pulsating.k = data.qftConsistency.spectrum.levelK)
    (h_mu : data.stringConsistency.pulsating.mu = data.qftConsistency.spectrum.mu)
    (h_delta : data.stringConsistency.pulsating.delta = data.qftConsistency.spectrum.delta)
    (h_delta_zero :
      data.stringConsistency.massShift.scalingDimensionZero =
        data.qftConsistency.massShift.scalingDimensionZero)
    (h_dm2 :
      data.stringConsistency.massShift.massSquaredShift =
        data.qftConsistency.massShift.massSquaredShift)
    (h_a04 :
      data.stringConsistency.massShift.fourPointAmplitude =
        data.qftConsistency.massShift.fourPointAmplitude)
    (h_no_w1 :
      PhysicsLogic.SourceClaimAlignment data.stringConsistency.massShift.noZeroWeightInWOneBracket
        data.qftConsistency.massShift.noZeroWeightInWOneBracket)
    (h_no_nested :
      PhysicsLogic.SourceClaimAlignment data.stringConsistency.massShift.noZeroWeightInNestedBracket
        data.qftConsistency.massShift.noZeroWeightInNestedBracket) :
    AdS3MixedFluxPulsatingMassShiftConsistencyBridgePackage data := by
  exact ⟨h_string, h_qft, h_n, h_k, h_mu, h_delta, h_delta_zero, h_dm2, h_a04,
    h_no_w1, h_no_nested⟩

/-- Cross-lane data for finite-`k` WZW four-point reduction in mixed-flux AdS3. -/
structure AdS3MixedFluxFiniteKWzwReductionBridgeData where
  stringReduction : AdS3MixedFluxFiniteKWzwFourPointReductionData
  qftReduction :
    PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxFiniteKWzwFourPointReductionCftData

/-- Bridge package:
string-side finite-`k` mixed-flux WZW four-point reduction aligned with
QFT-side finite-`k` reduction package. -/
def AdS3MixedFluxFiniteKWzwReductionBridgePackage
    (data : AdS3MixedFluxFiniteKWzwReductionBridgeData) : Prop :=
  AdS3MixedFluxFiniteKWzwFourPointReductionPackage data.stringReduction /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxFiniteKWzwFourPointReductionCftPackage
    data.qftReduction /\
  data.stringReduction.levelK = data.qftReduction.levelK /\
  data.stringReduction.mu = data.qftReduction.mu /\
  data.stringReduction.slBosonicLevel = data.qftReduction.slBosonicLevel /\
  data.stringReduction.suBosonicLevel = data.qftReduction.suBosonicLevel /\
  PhysicsLogic.SourceClaimAlignment data.stringReduction.usesSlFundamentalPair
    data.qftReduction.usesSlFundamentalPair /\
  PhysicsLogic.SourceClaimAlignment data.stringReduction.usesSuFundamentalPair
    data.qftReduction.usesSuFundamentalPair /\
  PhysicsLogic.SourceClaimAlignment data.stringReduction.usesSlGenericPair
    data.qftReduction.usesSlGenericPair /\
  PhysicsLogic.SourceClaimAlignment data.stringReduction.usesSuGenericPair
    data.qftReduction.usesSuGenericPair /\
  PhysicsLogic.SourceClaimAlignment data.stringReduction.reductionToSlFourPointFunctions
    data.qftReduction.reductionToSlFourPointFunctions /\
  PhysicsLogic.SourceClaimAlignment data.stringReduction.reductionToSuFourPointFunctions
    data.qftReduction.reductionToSuFourPointFunctions /\
  PhysicsLogic.SourceClaimAlignment data.stringReduction.largeKFiniteNOverKAgreementWithSemiclassical
    data.qftReduction.largeKFiniteNOverKAgreementWithSemiclassical

/-- Assumption-discharge definition for bridge package for finite-`k` WZW four-point reduction data. -/
theorem ads3_mixed_flux_finite_k_wzw_reduction_bridge_package
    (data : AdS3MixedFluxFiniteKWzwReductionBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3MixedFluxFiniteKWzwFourPointReduction
      (AdS3MixedFluxFiniteKWzwFourPointReductionPackage data.stringReduction))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dAds3MixedFluxFiniteKWzwFourPointReduction
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxFiniteKWzwFourPointReductionCftPackage
        data.qftReduction))
    (h_k : data.stringReduction.levelK = data.qftReduction.levelK)
    (h_mu : data.stringReduction.mu = data.qftReduction.mu)
    (h_sl : data.stringReduction.slBosonicLevel = data.qftReduction.slBosonicLevel)
    (h_su : data.stringReduction.suBosonicLevel = data.qftReduction.suBosonicLevel)
    (h_sl_fund :
      PhysicsLogic.SourceClaimAlignment data.stringReduction.usesSlFundamentalPair
        data.qftReduction.usesSlFundamentalPair)
    (h_su_fund :
      PhysicsLogic.SourceClaimAlignment data.stringReduction.usesSuFundamentalPair
        data.qftReduction.usesSuFundamentalPair)
    (h_sl_generic :
      PhysicsLogic.SourceClaimAlignment data.stringReduction.usesSlGenericPair
        data.qftReduction.usesSlGenericPair)
    (h_su_generic :
      PhysicsLogic.SourceClaimAlignment data.stringReduction.usesSuGenericPair
        data.qftReduction.usesSuGenericPair)
    (h_sl_reduction :
      PhysicsLogic.SourceClaimAlignment data.stringReduction.reductionToSlFourPointFunctions
        data.qftReduction.reductionToSlFourPointFunctions)
    (h_su_reduction :
      PhysicsLogic.SourceClaimAlignment data.stringReduction.reductionToSuFourPointFunctions
        data.qftReduction.reductionToSuFourPointFunctions)
    (h_largek :
      PhysicsLogic.SourceClaimAlignment data.stringReduction.largeKFiniteNOverKAgreementWithSemiclassical
        data.qftReduction.largeKFiniteNOverKAgreementWithSemiclassical) :
    AdS3MixedFluxFiniteKWzwReductionBridgePackage data := by
  have h_string_pkg : AdS3MixedFluxFiniteKWzwFourPointReductionPackage data.stringReduction :=
    ads3_mixed_flux_finite_k_wzw_four_point_reduction_package_via_assumption data.stringReduction h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxFiniteKWzwFourPointReductionCftPackage
        data.qftReduction :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_finite_k_wzw_four_point_reduction_cft_package_via_assumption
      data.qftReduction h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_k, h_mu, h_sl, h_su, h_sl_fund, h_su_fund,
    h_sl_generic, h_su_generic, h_sl_reduction, h_su_reduction, h_largek⟩

/-- Cross-lane data for finite-`k` mixed-flux WZW OPE-constant normalization. -/
structure AdS3MixedFluxWzwOpeConstantBridgeData where
  stringOpe : AdS3MixedFluxWzwOpeStructureConstantData
  qftOpe : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxWzwOpeStructureConstantCftData

/-- Bridge package:
string-side finite-`k` mixed-flux WZW OPE constants aligned with QFT-side
finite-`k` OPE-constant package. -/
def AdS3MixedFluxWzwOpeConstantBridgePackage
    (data : AdS3MixedFluxWzwOpeConstantBridgeData) : Prop :=
  AdS3MixedFluxWzwOpeStructureConstantPackage data.stringOpe /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxWzwOpeStructureConstantCftPackage data.qftOpe /\
  data.stringOpe.levelK = data.qftOpe.levelK /\
  data.stringOpe.cSuHalfHalfOne = data.qftOpe.cSuHalfHalfOne /\
  data.stringOpe.cSlMinusHalfMinusHalfMinusOne = data.qftOpe.cSlMinusHalfMinusHalfMinusOne /\
  data.stringOpe.suIdentityOpeCoefficient = data.qftOpe.suIdentityOpeCoefficient /\
  data.stringOpe.slIdentityOpeCoefficient = data.qftOpe.slIdentityOpeCoefficient /\
  data.stringOpe.cSuLargeKAsymptoticValue = data.qftOpe.cSuLargeKAsymptoticValue /\
  data.stringOpe.cSlLargeKAsymptoticValue = data.qftOpe.cSlLargeKAsymptoticValue

/-- Assumption-discharge definition for bridge package for finite-`k` mixed-flux WZW OPE-constant data. -/
theorem ads3_mixed_flux_wzw_ope_constant_bridge_package
    (data : AdS3MixedFluxWzwOpeConstantBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3MixedFluxWzwOpeStructureConstants
      (AdS3MixedFluxWzwOpeStructureConstantPackage data.stringOpe))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dAds3MixedFluxWzwOpeStructureConstants
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxWzwOpeStructureConstantCftPackage
        data.qftOpe))
    (h_k : data.stringOpe.levelK = data.qftOpe.levelK)
    (h_c_su : data.stringOpe.cSuHalfHalfOne = data.qftOpe.cSuHalfHalfOne)
    (h_c_sl :
      data.stringOpe.cSlMinusHalfMinusHalfMinusOne = data.qftOpe.cSlMinusHalfMinusHalfMinusOne)
    (h_su_id :
      data.stringOpe.suIdentityOpeCoefficient = data.qftOpe.suIdentityOpeCoefficient)
    (h_sl_id :
      data.stringOpe.slIdentityOpeCoefficient = data.qftOpe.slIdentityOpeCoefficient)
    (h_asym_su :
      data.stringOpe.cSuLargeKAsymptoticValue = data.qftOpe.cSuLargeKAsymptoticValue)
    (h_asym_sl :
      data.stringOpe.cSlLargeKAsymptoticValue = data.qftOpe.cSlLargeKAsymptoticValue) :
    AdS3MixedFluxWzwOpeConstantBridgePackage data := by
  have h_string_pkg : AdS3MixedFluxWzwOpeStructureConstantPackage data.stringOpe :=
    ads3_mixed_flux_wzw_ope_structure_constant_package_via_assumption data.stringOpe h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxWzwOpeStructureConstantCftPackage
        data.qftOpe :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_wzw_ope_structure_constant_cft_package_via_assumption
      data.qftOpe h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_k, h_c_su, h_c_sl, h_su_id, h_sl_id, h_asym_su, h_asym_sl⟩

/-- Cross-lane data for mixed-flux RR-deformation two-string bracket structure. -/
structure AdS3MixedFluxRrTwoStringBracketBridgeData where
  stringBracket : AdS3MixedFluxRrTwoStringBracketData
  qftBracket : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxRrTwoStringBracketCftData

/-- Bridge package:
string-side and QFT-side explicit mixed-flux RR-deformation two-string-bracket
structures aligned field-by-field. -/
def AdS3MixedFluxRrTwoStringBracketBridgePackage
    (data : AdS3MixedFluxRrTwoStringBracketBridgeData) : Prop :=
  AdS3MixedFluxRrTwoStringBracketPackage data.stringBracket /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxRrTwoStringBracketCftPackage data.qftBracket /\
  data.stringBracket.levelK = data.qftBracket.levelK /\
  data.stringBracket.mu = data.qftBracket.mu /\
  data.stringBracket.z0Abs = data.qftBracket.z0Abs /\
  data.stringBracket.normalizationN1 = data.qftBracket.normalizationN1 /\
  data.stringBracket.overallCoefficient = data.qftBracket.overallCoefficient /\
  data.stringBracket.cSlMinusHalfMinusHalfMinusOne = data.qftBracket.cSlMinusHalfMinusHalfMinusOne /\
  data.stringBracket.cSuHalfHalfOne = data.qftBracket.cSuHalfHalfOne /\
  data.stringBracket.slPower = data.qftBracket.slPower /\
  data.stringBracket.suPower = data.qftBracket.suPower /\
  data.stringBracket.slRelativeSign = data.qftBracket.slRelativeSign /\
  data.stringBracket.suRelativeSign = data.qftBracket.suRelativeSign /\
  PhysicsLogic.SourceClaimAlignment data.stringBracket.projectedZeroWeightVanishesAtFiniteK
    data.qftBracket.projectedZeroWeightVanishesAtFiniteK

/-- Assumption-discharge definition for bridge package for mixed-flux RR-deformation two-string-bracket data. -/
theorem ads3_mixed_flux_rr_two_string_bracket_bridge_package
    (data : AdS3MixedFluxRrTwoStringBracketBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringAdS3MixedFluxRrTwoStringBracketStructure
      (AdS3MixedFluxRrTwoStringBracketPackage data.stringBracket))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dAds3MixedFluxRrTwoStringBracketStructure
      (PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxRrTwoStringBracketCftPackage
        data.qftBracket))
    (h_k : data.stringBracket.levelK = data.qftBracket.levelK)
    (h_mu : data.stringBracket.mu = data.qftBracket.mu)
    (h_z0 : data.stringBracket.z0Abs = data.qftBracket.z0Abs)
    (h_n1 : data.stringBracket.normalizationN1 = data.qftBracket.normalizationN1)
    (h_coeff : data.stringBracket.overallCoefficient = data.qftBracket.overallCoefficient)
    (h_c_sl :
      data.stringBracket.cSlMinusHalfMinusHalfMinusOne = data.qftBracket.cSlMinusHalfMinusHalfMinusOne)
    (h_c_su : data.stringBracket.cSuHalfHalfOne = data.qftBracket.cSuHalfHalfOne)
    (h_pow_sl : data.stringBracket.slPower = data.qftBracket.slPower)
    (h_pow_su : data.stringBracket.suPower = data.qftBracket.suPower)
    (h_sign_sl : data.stringBracket.slRelativeSign = data.qftBracket.slRelativeSign)
    (h_sign_su : data.stringBracket.suRelativeSign = data.qftBracket.suRelativeSign)
    (h_proj :
      PhysicsLogic.SourceClaimAlignment data.stringBracket.projectedZeroWeightVanishesAtFiniteK
        data.qftBracket.projectedZeroWeightVanishesAtFiniteK) :
    AdS3MixedFluxRrTwoStringBracketBridgePackage data := by
  have h_string_pkg : AdS3MixedFluxRrTwoStringBracketPackage data.stringBracket :=
    ads3_mixed_flux_rr_two_string_bracket_package_via_assumption data.stringBracket h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxRrTwoStringBracketCftPackage
        data.qftBracket :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_rr_two_string_bracket_cft_package_via_assumption
      data.qftBracket h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_k, h_mu, h_z0, h_n1, h_coeff, h_c_sl, h_c_su,
    h_pow_sl, h_pow_su, h_sign_sl, h_sign_su, h_proj⟩

/-- Cross-lane data for compositional reconstruction of the mixed-flux
RR-deformation SFT second-order block. -/
structure AdS3MixedFluxSftRrSecondOrderCompositionalBridgeData where
  stringSecondOrder : AdS3MixedFluxSftRrSecondOrderCompositionalData
  qftSecondOrder :
    PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxSftRrSecondOrderCompositionalCftData

/-- Compositional bridge package for mixed-flux RR-deformation SFT second-order
data. -/
def AdS3MixedFluxSftRrSecondOrderCompositionalBridgePackage
    (data : AdS3MixedFluxSftRrSecondOrderCompositionalBridgeData) : Prop :=
  AdS3MixedFluxSftRrSecondOrderCompositionalPackage data.stringSecondOrder /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxSftRrSecondOrderCompositionalCftPackage
    data.qftSecondOrder /\
  data.stringSecondOrder.sft.mu = data.qftSecondOrder.sft.mu /\
  data.stringSecondOrder.sft.levelK = data.qftSecondOrder.sft.levelK /\
  PhysicsLogic.SourceClaimAlignment
    data.stringSecondOrder.sft.firstOrderRrVertex
    data.qftSecondOrder.sft.firstOrderRrVertex /\
  PhysicsLogic.SourceClaimAlignment
    data.stringSecondOrder.sft.projectedTwoStringBracketVanishesAtFiniteK
    data.qftSecondOrder.sft.projectedTwoStringBracketVanishesAtFiniteK /\
  PhysicsLogic.SourceClaimAlignment
    data.stringSecondOrder.sft.secondOrderFieldSetToZero
    data.qftSecondOrder.sft.secondOrderFieldSetToZero /\
  PhysicsLogic.SourceClaimAlignment
    data.stringSecondOrder.sft.secondOrderCorrectionUsesSiegelResolvent
    data.qftSecondOrder.sft.secondOrderCorrectionUsesSiegelResolvent /\
  data.stringSecondOrder.sft.secondOrderEquationCoefficient =
    data.qftSecondOrder.sft.secondOrderEquationCoefficient /\
  PhysicsLogic.SourceClaimAlignment
    data.stringSecondOrder.sft.largeKNormalizationMatching
    data.qftSecondOrder.sft.largeKNormalizationMatching

/-- Bridge package for mixed-flux RR-deformation SFT second-order data, built
from the compositional second-order units in both lanes. -/
def AdS3MixedFluxSftRrSecondOrderBridgePackage
    (data : AdS3MixedFluxSftRrSecondOrderCompositionalBridgeData) : Prop :=
  AdS3MixedFluxSftRrDeformationPackage data.stringSecondOrder.sft /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxSftRrDeformationCftPackage
    data.qftSecondOrder.sft /\
  data.stringSecondOrder.sft.mu = data.qftSecondOrder.sft.mu /\
  data.stringSecondOrder.sft.levelK = data.qftSecondOrder.sft.levelK /\
  PhysicsLogic.SourceClaimAlignment
    data.stringSecondOrder.sft.firstOrderRrVertex
    data.qftSecondOrder.sft.firstOrderRrVertex /\
  PhysicsLogic.SourceClaimAlignment
    data.stringSecondOrder.sft.projectedTwoStringBracketVanishesAtFiniteK
    data.qftSecondOrder.sft.projectedTwoStringBracketVanishesAtFiniteK /\
  PhysicsLogic.SourceClaimAlignment
    data.stringSecondOrder.sft.secondOrderFieldSetToZero
    data.qftSecondOrder.sft.secondOrderFieldSetToZero /\
  PhysicsLogic.SourceClaimAlignment
    data.stringSecondOrder.sft.secondOrderCorrectionUsesSiegelResolvent
    data.qftSecondOrder.sft.secondOrderCorrectionUsesSiegelResolvent /\
  data.stringSecondOrder.sft.secondOrderEquationCoefficient =
    data.qftSecondOrder.sft.secondOrderEquationCoefficient /\
  PhysicsLogic.SourceClaimAlignment
    data.stringSecondOrder.sft.largeKNormalizationMatching
    data.qftSecondOrder.sft.largeKNormalizationMatching

/-- Reconstruct the mixed-flux RR-deformation SFT second-order bridge package
from compositional second-order units. -/
theorem ads3_mixed_flux_sft_rr_second_order_bridge_package_from_compositional
    (data : AdS3MixedFluxSftRrSecondOrderCompositionalBridgeData)
    (h_comp : AdS3MixedFluxSftRrSecondOrderCompositionalBridgePackage data) :
    AdS3MixedFluxSftRrSecondOrderBridgePackage data := by
  rcases h_comp with
    ⟨h_string_comp, h_qft_comp, h_mu, h_k, h_first, h_proj, h_second_zero,
      h_siegel, h_coeff, h_largek⟩
  have h_string_sft : AdS3MixedFluxSftRrDeformationPackage data.stringSecondOrder.sft :=
    ads3_mixed_flux_sft_rr_deformation_from_second_order_compositional
      data.stringSecondOrder h_string_comp
  have h_qft_sft :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxSftRrDeformationCftPackage
        data.qftSecondOrder.sft :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_sft_rr_deformation_from_second_order_compositional_cft
      data.qftSecondOrder h_qft_comp
  exact ⟨h_string_sft, h_qft_sft, h_mu, h_k, h_first, h_proj, h_second_zero,
    h_siegel, h_coeff, h_largek⟩

/-- Cross-lane data for compositional reconstruction of mixed-flux RR-spectrum
correction. -/
structure AdS3MixedFluxRrSpectrumCorrectionCompositionalBridgeData where
  stringCompositional : AdS3MixedFluxRrSpectrumCorrectionCompositionalData
  qftCompositional :
    PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxRrSpectrumCorrectionCompositionalCftData

/-- Bridge package for compositional mixed-flux RR-spectrum correction:
lane-level compositional reconstructions with aligned four-point mass-shift
observables. -/
def AdS3MixedFluxRrSpectrumCorrectionCompositionalBridgePackage
    (data : AdS3MixedFluxRrSpectrumCorrectionCompositionalBridgeData) : Prop :=
  AdS3MixedFluxMassShiftFromFourPointPackage data.stringCompositional.massShift /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxMassShiftFromFourPointCftPackage
    data.qftCompositional.massShift /\
  data.stringCompositional.massShift.mu = data.qftCompositional.massShift.mu /\
  data.stringCompositional.massShift.alphaPrime = data.qftCompositional.massShift.alphaPrime /\
  data.stringCompositional.massShift.scalingDimensionMu =
    data.qftCompositional.massShift.scalingDimensionMu /\
  data.stringCompositional.massShift.scalingDimensionZero =
    data.qftCompositional.massShift.scalingDimensionZero /\
  data.stringCompositional.massShift.massSquaredShift =
    data.qftCompositional.massShift.massSquaredShift /\
  data.stringCompositional.massShift.fourPointAmplitude =
    data.qftCompositional.massShift.fourPointAmplitude

/-- Reconstruct the cross-lane mixed-flux RR-spectrum mass-shift bridge from
compositional lane packages and mass-shift observable identifications. -/
theorem ads3_mixed_flux_rr_spectrum_correction_compositional_bridge_package
    (data : AdS3MixedFluxRrSpectrumCorrectionCompositionalBridgeData)
    (h_string :
      AdS3MixedFluxRrSpectrumCorrectionCompositionalPackage data.stringCompositional)
    (h_qft :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxRrSpectrumCorrectionCompositionalCftPackage
        data.qftCompositional)
    (h_mu :
      data.stringCompositional.massShift.mu = data.qftCompositional.massShift.mu)
    (h_alpha :
      data.stringCompositional.massShift.alphaPrime = data.qftCompositional.massShift.alphaPrime)
    (h_delta_mu :
      data.stringCompositional.massShift.scalingDimensionMu =
        data.qftCompositional.massShift.scalingDimensionMu)
    (h_delta_zero :
      data.stringCompositional.massShift.scalingDimensionZero =
        data.qftCompositional.massShift.scalingDimensionZero)
    (h_dm2 :
      data.stringCompositional.massShift.massSquaredShift =
        data.qftCompositional.massShift.massSquaredShift)
    (h_a04 :
      data.stringCompositional.massShift.fourPointAmplitude =
        data.qftCompositional.massShift.fourPointAmplitude) :
    AdS3MixedFluxRrSpectrumCorrectionCompositionalBridgePackage data := by
  have h_string_pkg :
      AdS3MixedFluxMassShiftFromFourPointPackage data.stringCompositional.massShift :=
    ads3_mixed_flux_mass_shift_from_compositional data.stringCompositional h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxMassShiftFromFourPointCftPackage
        data.qftCompositional.massShift :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_mass_shift_from_compositional_cft
      data.qftCompositional h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_mu, h_alpha, h_delta_mu, h_delta_zero, h_dm2, h_a04⟩

/-- Cross-lane data for mixed-flux RR-spectrum correction sourced from
second-order RR-SFT compositional units. -/
structure AdS3MixedFluxRrSpectrumFromSecondOrderBridgeData where
  stringFromSecondOrder : AdS3MixedFluxRrSpectrumFromSecondOrderData
  qftFromSecondOrder :
    PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxRrSpectrumFromSecondOrderCftData

/-- Bridge package for mixed-flux RR-spectrum correction sourced from
second-order RR-SFT compositional units. -/
def AdS3MixedFluxRrSpectrumFromSecondOrderBridgePackage
    (data : AdS3MixedFluxRrSpectrumFromSecondOrderBridgeData) : Prop :=
  AdS3MixedFluxMassShiftFromFourPointPackage data.stringFromSecondOrder.massShift /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxMassShiftFromFourPointCftPackage
    data.qftFromSecondOrder.massShift /\
  data.stringFromSecondOrder.massShift.mu = data.qftFromSecondOrder.massShift.mu /\
  data.stringFromSecondOrder.massShift.alphaPrime = data.qftFromSecondOrder.massShift.alphaPrime /\
  data.stringFromSecondOrder.massShift.scalingDimensionMu =
    data.qftFromSecondOrder.massShift.scalingDimensionMu /\
  data.stringFromSecondOrder.massShift.scalingDimensionZero =
    data.qftFromSecondOrder.massShift.scalingDimensionZero /\
  data.stringFromSecondOrder.massShift.massSquaredShift =
    data.qftFromSecondOrder.massShift.massSquaredShift /\
  data.stringFromSecondOrder.massShift.fourPointAmplitude =
    data.qftFromSecondOrder.massShift.fourPointAmplitude

/-- Reconstruct the cross-lane mixed-flux RR-spectrum mass-shift bridge from
second-order RR-SFT compositional units. -/
theorem ads3_mixed_flux_rr_spectrum_from_second_order_bridge_package
    (data : AdS3MixedFluxRrSpectrumFromSecondOrderBridgeData)
    (h_string : AdS3MixedFluxRrSpectrumFromSecondOrderPackage data.stringFromSecondOrder)
    (h_qft :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxRrSpectrumFromSecondOrderCftPackage
        data.qftFromSecondOrder)
    (h_mu : data.stringFromSecondOrder.massShift.mu = data.qftFromSecondOrder.massShift.mu)
    (h_alpha :
      data.stringFromSecondOrder.massShift.alphaPrime = data.qftFromSecondOrder.massShift.alphaPrime)
    (h_delta_mu :
      data.stringFromSecondOrder.massShift.scalingDimensionMu =
        data.qftFromSecondOrder.massShift.scalingDimensionMu)
    (h_delta_zero :
      data.stringFromSecondOrder.massShift.scalingDimensionZero =
        data.qftFromSecondOrder.massShift.scalingDimensionZero)
    (h_dm2 :
      data.stringFromSecondOrder.massShift.massSquaredShift =
        data.qftFromSecondOrder.massShift.massSquaredShift)
    (h_a04 :
      data.stringFromSecondOrder.massShift.fourPointAmplitude =
        data.qftFromSecondOrder.massShift.fourPointAmplitude) :
    AdS3MixedFluxRrSpectrumFromSecondOrderBridgePackage data := by
  have h_string_pkg :
      AdS3MixedFluxMassShiftFromFourPointPackage data.stringFromSecondOrder.massShift :=
    ads3_mixed_flux_mass_shift_from_second_order_compositional data.stringFromSecondOrder h_string
  have h_qft_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxMassShiftFromFourPointCftPackage
        data.qftFromSecondOrder.massShift :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_mass_shift_from_second_order_compositional_cft
      data.qftFromSecondOrder h_qft
  exact ⟨h_string_pkg, h_qft_pkg, h_mu, h_alpha, h_delta_mu, h_delta_zero, h_dm2, h_a04⟩

/-- Convert second-order-sourced cross-lane RR-spectrum reconstruction into
the generic compositional RR-spectrum bridge package. -/
theorem ads3_mixed_flux_rr_spectrum_compositional_bridge_from_second_order
    (data : AdS3MixedFluxRrSpectrumFromSecondOrderBridgeData)
    (h_string : AdS3MixedFluxRrSpectrumFromSecondOrderPackage data.stringFromSecondOrder)
    (h_qft :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxRrSpectrumFromSecondOrderCftPackage
        data.qftFromSecondOrder)
    (h_mu : data.stringFromSecondOrder.massShift.mu = data.qftFromSecondOrder.massShift.mu)
    (h_alpha :
      data.stringFromSecondOrder.massShift.alphaPrime = data.qftFromSecondOrder.massShift.alphaPrime)
    (h_delta_mu :
      data.stringFromSecondOrder.massShift.scalingDimensionMu =
        data.qftFromSecondOrder.massShift.scalingDimensionMu)
    (h_delta_zero :
      data.stringFromSecondOrder.massShift.scalingDimensionZero =
        data.qftFromSecondOrder.massShift.scalingDimensionZero)
    (h_dm2 :
      data.stringFromSecondOrder.massShift.massSquaredShift =
        data.qftFromSecondOrder.massShift.massSquaredShift)
    (h_a04 :
      data.stringFromSecondOrder.massShift.fourPointAmplitude =
        data.qftFromSecondOrder.massShift.fourPointAmplitude) :
    AdS3MixedFluxRrSpectrumCorrectionCompositionalBridgePackage
      { stringCompositional :=
          { sft := data.stringFromSecondOrder.secondOrder.sft
            bracket := data.stringFromSecondOrder.secondOrder.bracket
            reduction := data.stringFromSecondOrder.reduction
            ope := data.stringFromSecondOrder.ope
            massShift := data.stringFromSecondOrder.massShift }
        qftCompositional :=
          { sft := data.qftFromSecondOrder.secondOrder.sft
            bracket := data.qftFromSecondOrder.secondOrder.bracket
            reduction := data.qftFromSecondOrder.reduction
            ope := data.qftFromSecondOrder.ope
            massShift := data.qftFromSecondOrder.massShift } } := by
  have h_string_comp :
      AdS3MixedFluxRrSpectrumCorrectionCompositionalPackage
        { sft := data.stringFromSecondOrder.secondOrder.sft
          bracket := data.stringFromSecondOrder.secondOrder.bracket
          reduction := data.stringFromSecondOrder.reduction
          ope := data.stringFromSecondOrder.ope
          massShift := data.stringFromSecondOrder.massShift } :=
    ads3_mixed_flux_rr_spectrum_compositional_from_second_order
      data.stringFromSecondOrder h_string
  have h_qft_comp :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxRrSpectrumCorrectionCompositionalCftPackage
        { sft := data.qftFromSecondOrder.secondOrder.sft
          bracket := data.qftFromSecondOrder.secondOrder.bracket
          reduction := data.qftFromSecondOrder.reduction
          ope := data.qftFromSecondOrder.ope
          massShift := data.qftFromSecondOrder.massShift } :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_rr_spectrum_compositional_from_second_order_cft
      data.qftFromSecondOrder h_qft
  exact ads3_mixed_flux_rr_spectrum_correction_compositional_bridge_package
    { stringCompositional :=
        { sft := data.stringFromSecondOrder.secondOrder.sft
          bracket := data.stringFromSecondOrder.secondOrder.bracket
          reduction := data.stringFromSecondOrder.reduction
          ope := data.stringFromSecondOrder.ope
          massShift := data.stringFromSecondOrder.massShift }
      qftCompositional :=
        { sft := data.qftFromSecondOrder.secondOrder.sft
          bracket := data.qftFromSecondOrder.secondOrder.bracket
          reduction := data.qftFromSecondOrder.reduction
          ope := data.qftFromSecondOrder.ope
          massShift := data.qftFromSecondOrder.massShift } }
    h_string_comp h_qft_comp h_mu h_alpha h_delta_mu h_delta_zero h_dm2 h_a04

/-- Cross-lane data for end-to-end matching of semiclassical pulsating and
quantum RR-spectrum correction packages. -/
structure AdS3MixedFluxSemiclassicalQuantumMatchBridgeData where
  stringMatch : AdS3MixedFluxSemiclassicalQuantumMatchData
  qftMatch : PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxSemiclassicalQuantumMatchCftData

/-- Bridge package for end-to-end semiclassical/quantum match:
lane-level match packages together with cross-lane identification of shared
pulsating and mass-shift observables. -/
def AdS3MixedFluxSemiclassicalQuantumMatchBridgePackage
    (data : AdS3MixedFluxSemiclassicalQuantumMatchBridgeData) : Prop :=
  AdS3MixedFluxSemiclassicalQuantumMatchPackage data.stringMatch /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxSemiclassicalQuantumMatchCftPackage
    data.qftMatch /\
  data.stringMatch.consistency.pulsating.n = data.qftMatch.consistency.spectrum.excitationNumber /\
  data.stringMatch.consistency.pulsating.k = data.qftMatch.consistency.spectrum.levelK /\
  data.stringMatch.consistency.pulsating.mu = data.qftMatch.consistency.spectrum.mu /\
  data.stringMatch.consistency.pulsating.delta = data.qftMatch.consistency.spectrum.delta /\
  data.stringMatch.consistency.massShift.scalingDimensionZero =
    data.qftMatch.consistency.massShift.scalingDimensionZero /\
  data.stringMatch.consistency.massShift.massSquaredShift =
    data.qftMatch.consistency.massShift.massSquaredShift /\
  data.stringMatch.consistency.massShift.fourPointAmplitude =
    data.qftMatch.consistency.massShift.fourPointAmplitude /\
  PhysicsLogic.SourceClaimAlignment
    data.stringMatch.consistency.massShift.noZeroWeightInWOneBracket
    data.qftMatch.consistency.massShift.noZeroWeightInWOneBracket /\
  PhysicsLogic.SourceClaimAlignment
    data.stringMatch.consistency.massShift.noZeroWeightInNestedBracket
    data.qftMatch.consistency.massShift.noZeroWeightInNestedBracket

/-- Derive cross-lane pulsating/mass-shift consistency from end-to-end
semiclassical/quantum match packages. -/
theorem ads3_mixed_flux_semiclassical_quantum_match_bridge_consistency_package
    (data : AdS3MixedFluxSemiclassicalQuantumMatchBridgeData)
    (h_match : AdS3MixedFluxSemiclassicalQuantumMatchBridgePackage data) :
    AdS3MixedFluxPulsatingMassShiftConsistencyBridgePackage
      { stringConsistency := data.stringMatch.consistency
        qftConsistency := data.qftMatch.consistency } := by
  rcases h_match with
    ⟨h_string_match, h_qft_match, h_n, h_k, h_mu, h_delta, h_delta_zero, h_dm2, h_a04,
      h_no_w1, h_no_nested⟩
  have h_string_cons :
      AdS3MixedFluxPulsatingMassShiftConsistencyPackage data.stringMatch.consistency :=
    ads3_mixed_flux_semiclassical_quantum_match_consistency_from_compositional
      data.stringMatch h_string_match
  have h_qft_cons :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingMassShiftConsistencyCftPackage
        data.qftMatch.consistency :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_semiclassical_quantum_match_consistency_from_compositional_cft
      data.qftMatch h_qft_match
  exact ads3_mixed_flux_pulsating_mass_shift_consistency_bridge_package
    { stringConsistency := data.stringMatch.consistency
      qftConsistency := data.qftMatch.consistency }
    h_string_cons h_qft_cons h_n h_k h_mu h_delta h_delta_zero h_dm2 h_a04 h_no_w1 h_no_nested

/-- Cross-lane data for end-to-end matching of semiclassical pulsating and
quantum RR-spectrum correction packages sourced from second-order RR-SFT data. -/
structure AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderBridgeData where
  stringMatchFromSecondOrder : AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderData
  qftMatchFromSecondOrder :
    PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderCftData

/-- Bridge package for end-to-end semiclassical/quantum match sourced from
second-order RR-SFT data. -/
def AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderBridgePackage
    (data : AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderBridgeData) : Prop :=
  AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderPackage data.stringMatchFromSecondOrder /\
  PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderCftPackage
    data.qftMatchFromSecondOrder /\
  data.stringMatchFromSecondOrder.consistency.pulsating.n =
    data.qftMatchFromSecondOrder.consistency.spectrum.excitationNumber /\
  data.stringMatchFromSecondOrder.consistency.pulsating.k =
    data.qftMatchFromSecondOrder.consistency.spectrum.levelK /\
  data.stringMatchFromSecondOrder.consistency.pulsating.mu =
    data.qftMatchFromSecondOrder.consistency.spectrum.mu /\
  data.stringMatchFromSecondOrder.consistency.pulsating.delta =
    data.qftMatchFromSecondOrder.consistency.spectrum.delta /\
  data.stringMatchFromSecondOrder.consistency.massShift.scalingDimensionZero =
    data.qftMatchFromSecondOrder.consistency.massShift.scalingDimensionZero /\
  data.stringMatchFromSecondOrder.consistency.massShift.massSquaredShift =
    data.qftMatchFromSecondOrder.consistency.massShift.massSquaredShift /\
  data.stringMatchFromSecondOrder.consistency.massShift.fourPointAmplitude =
    data.qftMatchFromSecondOrder.consistency.massShift.fourPointAmplitude /\
  PhysicsLogic.SourceClaimAlignment
    data.stringMatchFromSecondOrder.consistency.massShift.noZeroWeightInWOneBracket
    data.qftMatchFromSecondOrder.consistency.massShift.noZeroWeightInWOneBracket /\
  PhysicsLogic.SourceClaimAlignment
    data.stringMatchFromSecondOrder.consistency.massShift.noZeroWeightInNestedBracket
    data.qftMatchFromSecondOrder.consistency.massShift.noZeroWeightInNestedBracket

/-- Convert end-to-end cross-lane mixed-flux semiclassical/quantum match data
sourced from second-order RR-SFT blocks into the generic compositional
bridge package. -/
theorem ads3_mixed_flux_semiclassical_quantum_match_bridge_compositional_from_second_order
    (data : AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderBridgeData)
    (h_match : AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderBridgePackage data) :
    AdS3MixedFluxSemiclassicalQuantumMatchBridgePackage
      { stringMatch :=
          { pulsatingCompositional := data.stringMatchFromSecondOrder.pulsatingCompositional
            rrCompositional :=
              { sft := data.stringMatchFromSecondOrder.rrFromSecondOrder.secondOrder.sft
                bracket := data.stringMatchFromSecondOrder.rrFromSecondOrder.secondOrder.bracket
                reduction := data.stringMatchFromSecondOrder.rrFromSecondOrder.reduction
                ope := data.stringMatchFromSecondOrder.rrFromSecondOrder.ope
                massShift := data.stringMatchFromSecondOrder.rrFromSecondOrder.massShift }
            consistency := data.stringMatchFromSecondOrder.consistency }
        qftMatch :=
          { spectrumCompositional := data.qftMatchFromSecondOrder.spectrumCompositional
            rrCompositional :=
              { sft := data.qftMatchFromSecondOrder.rrFromSecondOrder.secondOrder.sft
                bracket := data.qftMatchFromSecondOrder.rrFromSecondOrder.secondOrder.bracket
                reduction := data.qftMatchFromSecondOrder.rrFromSecondOrder.reduction
                ope := data.qftMatchFromSecondOrder.rrFromSecondOrder.ope
                massShift := data.qftMatchFromSecondOrder.rrFromSecondOrder.massShift }
            consistency := data.qftMatchFromSecondOrder.consistency } } := by
  rcases h_match with
    ⟨h_string_match, h_qft_match, h_n, h_k, h_mu, h_delta, h_delta_zero, h_dm2, h_a04,
      h_no_w1, h_no_nested⟩
  have h_string_comp :
      AdS3MixedFluxSemiclassicalQuantumMatchPackage
        { pulsatingCompositional := data.stringMatchFromSecondOrder.pulsatingCompositional
          rrCompositional :=
            { sft := data.stringMatchFromSecondOrder.rrFromSecondOrder.secondOrder.sft
              bracket := data.stringMatchFromSecondOrder.rrFromSecondOrder.secondOrder.bracket
              reduction := data.stringMatchFromSecondOrder.rrFromSecondOrder.reduction
              ope := data.stringMatchFromSecondOrder.rrFromSecondOrder.ope
              massShift := data.stringMatchFromSecondOrder.rrFromSecondOrder.massShift }
          consistency := data.stringMatchFromSecondOrder.consistency } :=
    ads3_mixed_flux_semiclassical_quantum_match_compositional_from_second_order
      data.stringMatchFromSecondOrder h_string_match
  have h_qft_comp :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxSemiclassicalQuantumMatchCftPackage
        { spectrumCompositional := data.qftMatchFromSecondOrder.spectrumCompositional
          rrCompositional :=
            { sft := data.qftMatchFromSecondOrder.rrFromSecondOrder.secondOrder.sft
              bracket := data.qftMatchFromSecondOrder.rrFromSecondOrder.secondOrder.bracket
              reduction := data.qftMatchFromSecondOrder.rrFromSecondOrder.reduction
              ope := data.qftMatchFromSecondOrder.rrFromSecondOrder.ope
              massShift := data.qftMatchFromSecondOrder.rrFromSecondOrder.massShift }
          consistency := data.qftMatchFromSecondOrder.consistency } :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_semiclassical_quantum_match_compositional_from_second_order_cft
      data.qftMatchFromSecondOrder h_qft_match
  exact ⟨h_string_comp, h_qft_comp, h_n, h_k, h_mu, h_delta, h_delta_zero, h_dm2, h_a04,
    h_no_w1, h_no_nested⟩

/-- Derive cross-lane pulsating/mass-shift consistency from end-to-end
semiclassical/quantum match packages sourced from second-order RR-SFT data. -/
theorem ads3_mixed_flux_semiclassical_quantum_match_from_second_order_bridge_consistency_package
    (data : AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderBridgeData)
    (h_match : AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderBridgePackage data) :
    AdS3MixedFluxPulsatingMassShiftConsistencyBridgePackage
      { stringConsistency := data.stringMatchFromSecondOrder.consistency
        qftConsistency := data.qftMatchFromSecondOrder.consistency } := by
  rcases h_match with
    ⟨h_string_match, h_qft_match, h_n, h_k, h_mu, h_delta, h_delta_zero, h_dm2, h_a04,
      h_no_w1, h_no_nested⟩
  have h_string_cons :
      AdS3MixedFluxPulsatingMassShiftConsistencyPackage
        data.stringMatchFromSecondOrder.consistency :=
    ads3_mixed_flux_semiclassical_quantum_match_consistency_from_second_order
      data.stringMatchFromSecondOrder h_string_match
  have h_qft_cons :
      PhysicsLogic.QFT.CFT.TwoDimensional.AdS3MixedFluxPulsatingMassShiftConsistencyCftPackage
        data.qftMatchFromSecondOrder.consistency :=
    PhysicsLogic.QFT.CFT.TwoDimensional.ads3_mixed_flux_semiclassical_quantum_match_consistency_from_second_order_cft
      data.qftMatchFromSecondOrder h_qft_match
  exact ads3_mixed_flux_pulsating_mass_shift_consistency_bridge_package
    { stringConsistency := data.stringMatchFromSecondOrder.consistency
      qftConsistency := data.qftMatchFromSecondOrder.consistency }
    h_string_cons h_qft_cons h_n h_k h_mu h_delta h_delta_zero h_dm2 h_a04 h_no_w1 h_no_nested

end PhysicsLogic.StringTheory
