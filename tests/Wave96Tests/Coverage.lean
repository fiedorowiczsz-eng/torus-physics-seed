import SeedCore.V5.EYMH.EYMHBirkhoff_probe
import SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe
import SeedCore.V5.Hydrogen.HydrogenHilbertFock_probe
import SeedCore.V5.Monopole.BPSTopologicalDegree_probe
import SeedCore.V5.Optics.FermatAndCFLBoundary_probe
import SeedCore.V5.Unification.B1Unification_probe
import SeedCore.V5.YangMills.DynamicSU2YMH_probe
import SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe
import SeedCoreV2PortalIndex
import Wave91Tests.B3Boundary
import Wave91Tests.B3Flux
import Wave91Tests.B3Hom
import Wave91Tests.B3Int
import Wave91Tests.B7Rel
import Wave91Tests.B8Delta
import Wave91Tests.B8Green
import Wave91Tests.B8Inversion
import Wave91Tests.B8Multiplier
import Wave91Tests.B8PhysicalGreen
import Wave91Tests.B8Riemann
import Wave92Tests.B6Compact
import Wave92Tests.B6Cover
import Wave92Tests.B6Fock
import Wave92Tests.B6Hilbert
import Wave92Tests.B6Sphere
import Wave92Tests.B6Spin
import Wave92Tests.B7Applied
import Wave92Tests.B7Color
import Wave92Tests.B7Wilson
import Wave93Tests.B4Birk
import Wave93Tests.B4EY
import Wave93Tests.B4Metric
import Wave93Tests.B4Optics
import Wave93Tests.B5Bend
import Wave93Tests.B5CFL
import Wave93Tests.B5Ray
import Wave93Tests.B5Shapiro
import Wave93Tests.B5Stationary
import Wave94Tests.AxisFTests
import Wave94Tests.B1Charged
import Wave94Tests.B1Restrict
import Wave94Tests.B1YM
import Wave94Tests.B2Scalar
import Wave94Tests.BchATests
import Wave94Tests.CPTestTests
import Wave94Tests.ChargeCTests
import Wave94Tests.FaceBTests
import Wave94Tests.GaugeUTests
import Wave94Tests.GrowthUTests
import Wave94Tests.JacBTests
import Wave94Tests.JetFiniteTests
import Wave94Tests.LieATests
import Wave94Tests.LightUTests
import Wave94Tests.LocalFTests
import Wave94Tests.LockUTests
import Wave94Tests.PullGridTests
import Wave94Tests.RadialUTests
import Wave94Tests.SpinUTests
import Wave94Tests.WardUTests
import Wave95Tests.B8Courant
import Wave95Tests.B8Energy
import Wave95Tests.B8Physical
import Wave95Tests.B8Sharp
import Wave95Tests.B8Transport
import Wave96Tests.B1Cap
import Wave96Tests.CoreTests
import Wave96Tests.PairNTests
import Wave96Tests.UnificationTests

/-!
External graph certificate. For every direct edge the kernel checks a
strict decrease of rank and a non-increasing layer. The audit compares
the labels of all edges with the headers of the compiled objects.
-/
set_option autoImplicit false
namespace SeedCore.V5.Coverage

structure Node where
  name : String
  layer : ℕ
  depth : ℕ

def Node.rank (v : Node) := 1000 * v.layer + v.depth

structure Edge where
  src : Node
  dst : Node
  desc : dst.rank < src.rank
  respects : dst.layer ≤ src.layer

def batch000 : List Edge := [
  ⟨⟨"Leaves.M12_ConditionalFieldProbe",3,3⟩,⟨"SeedCore.Spine",3,2⟩,by decide,by decide⟩,
  ⟨⟨"Plane",0,1⟩,⟨"SeedCore.L0_Seed",0,0⟩,by decide,by decide⟩,
  ⟨⟨"Pulse",0,2⟩,⟨"Plane",0,1⟩,by decide,by decide⟩,
  ⟨⟨"ReferencePulse",0,3⟩,⟨"Pulse",0,2⟩,by decide,by decide⟩,
  ⟨⟨"SID_Canonical.Act0_UnifiedPrimitives",0,1⟩,⟨"SeedCore.L0_Seed",0,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedAlternatives",3,5⟩,⟨"SID_Canonical.Act0_UnifiedPrimitives",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedAlternatives",3,5⟩,⟨"SeedCore.Bridges.Condense_CanonicalCharts_Bridge",3,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedAlternatives",3,5⟩,⟨"SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge",3,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedAlternatives",3,5⟩,⟨"SeedCore.Bridges.Matter_InvariantMass_Bridge",3,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Book_LekcjaModulo_CircleBridge",1,1⟩,⟨"SeedCore.L1_Clock12_60",1,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Condense_CanonicalCharts_Bridge",3,4⟩,⟨"SeedCore.Bridges.Book_LekcjaModulo_CircleBridge",1,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Condense_CanonicalCharts_Bridge",3,4⟩,⟨"SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge",3,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Condense_CanonicalCharts_Bridge",3,4⟩,⟨"SeedCore.Spine",3,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge",3,3⟩,⟨"SeedCore.Spine",3,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge",3,4⟩,⟨"SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge",3,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge",3,4⟩,⟨"SeedCore.Bridges.Hilbert_PauliQubit_Bridge",0,1⟩,by decide,by decide⟩
]

def batch001 : List Edge := [
  ⟨⟨"SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge",3,4⟩,⟨"SeedCore.Spine",3,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Gravity_ClockRedshift_Bridge",0,1⟩,⟨"SeedCore.L0_Seed",0,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Hilbert_PauliQubit_Bridge",0,1⟩,⟨"SeedCore.L0_Seed",0,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_BandMass_Bridge",3,9⟩,⟨"SeedCore.Bridges.Matter_SpatialMode_Bridge",3,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_ChangingGeometry_Bridge",3,12⟩,⟨"SeedCore.Bridges.Matter_WalkGenerator_Bridge",3,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_ClockDirac_Bridge",3,14⟩,⟨"SeedCore.Bridges.Matter_ClockInertia_Bridge",3,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_ClockDirac_Bridge",3,14⟩,⟨"SeedCore.Bridges.Matter_ThreeAxisBand_Bridge",3,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_ClockDirac_Bridge",3,14⟩,⟨"SeedCore.Bridges.TDM240_BrickwallGenerator_Bridge",3,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_ClockInertia_Bridge",3,13⟩,⟨"SeedCore.Bridges.Matter_ChangingGeometry_Bridge",3,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_ClockInertia_Bridge",3,13⟩,⟨"SeedCore.Bridges.Matter_SelfClock_Bridge",3,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_DelayGeometry_Bridge",3,7⟩,⟨"SeedCore.Bridges.Book_LekcjaModulo_CircleBridge",1,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_DelayGeometry_Bridge",3,7⟩,⟨"SeedCore.Bridges.Gravity_ClockRedshift_Bridge",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_DelayGeometry_Bridge",3,7⟩,⟨"SeedCore.Bridges.Matter_InvariantMass_Bridge",3,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_DelayGeometry_Bridge",3,7⟩,⟨"SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge",3,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_GeometricGap_Bridge",3,10⟩,⟨"SeedCore.Bridges.Gravity_ClockRedshift_Bridge",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_GeometricGap_Bridge",3,10⟩,⟨"SeedCore.Bridges.Matter_BandMass_Bridge",3,9⟩,by decide,by decide⟩
]

def batch002 : List Edge := [
  ⟨⟨"SeedCore.Bridges.Matter_GeometricGap_Bridge",3,10⟩,⟨"SeedCore.Bridges.Matter_Inertia_Bridge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_Inertia_Bridge",3,5⟩,⟨"SeedCore.Bridges.Matter_RestFrame_Bridge",3,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_InvariantMass_Bridge",3,3⟩,⟨"SeedCore.Spine",3,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_RestFrame_Bridge",3,4⟩,⟨"SeedCore.Bridges.Matter_InvariantMass_Bridge",3,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_SelfClock_Bridge",3,8⟩,⟨"SeedCore.Bridges.Matter_DelayGeometry_Bridge",3,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_SpatialMode_Bridge",3,8⟩,⟨"SeedCore.Bridges.Matter_InvariantMass_Bridge",3,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_SpatialMode_Bridge",3,8⟩,⟨"SeedCore.Bridges.TDM240_GlobalTransport_Bridge",3,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_ThreeAxisBand_Bridge",3,12⟩,⟨"SeedCore.Bridges.Book_LekcjaModulo_CircleBridge",1,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_ThreeAxisBand_Bridge",3,12⟩,⟨"SeedCore.Bridges.Matter_WalkGenerator_Bridge",3,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.Matter_WalkGenerator_Bridge",3,11⟩,⟨"SeedCore.Bridges.Matter_GeometricGap_Bridge",3,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.TDM240_BrickwallGenerator_Bridge",3,7⟩,⟨"SeedCore.Bridges.TDM240_ContinuumDiracWalk_Bridge",3,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.TDM240_BrickwallGenerator_Bridge",3,7⟩,⟨"SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge",3,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.TDM240_BrickwallGenerator_Bridge",3,7⟩,⟨"SeedCore.Spine",3,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.TDM240_CoexistingSites_Discharge",3,4⟩,⟨"Leaves.M12_ConditionalFieldProbe",3,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.TDM240_CoexistingSites_Discharge",3,4⟩,⟨"SeedCore.Spine",3,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.TDM240_ContinuumDiracWalk_Bridge",3,3⟩,⟨"SeedCore.Spine",3,2⟩,by decide,by decide⟩
]

def batch003 : List Edge := [
  ⟨⟨"SeedCore.Bridges.TDM240_CoupledEcho_VacuumBridge",3,5⟩,⟨"SeedCore.Bridges.TDM240_CoexistingSites_Discharge",3,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.TDM240_CoupledEcho_VacuumBridge",3,5⟩,⟨"SeedCore.Spine",3,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.TDM240_GlobalTransport_Bridge",3,7⟩,⟨"SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge",3,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.TDM240_GlobalTransport_Bridge",3,7⟩,⟨"SeedCore.Spine",3,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge",3,6⟩,⟨"SeedCore.Bridges.TDM240_CoexistingSites_Discharge",3,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge",3,6⟩,⟨"SeedCore.Bridges.TDM240_CoupledEcho_VacuumBridge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge",3,6⟩,⟨"SeedCore.Spine",3,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Gates",3,1⟩,⟨"SeedCore.L3_LinkTransport",3,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L0_Abstract",0,4⟩,⟨"ReferencePulse",0,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L0_Abstract",0,4⟩,⟨"SID_Canonical.Act0_UnifiedPrimitives",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L0_Abstract",0,4⟩,⟨"SeedCore.L0_Seed",0,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L0_HilbertExchangeAndFlavorBounds",0,2⟩,⟨"SeedCore.L0_RayActionAndPhaseSymmetry",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L0_RayActionAndPhaseSymmetry",0,1⟩,⟨"SeedCore.L0_Seed",0,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L0_SU2Characterization",0,5⟩,⟨"SeedCore.L0_Abstract",0,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L0_SU2Characterization",0,5⟩,⟨"SeedCore.L0_SpinorLorentz",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L0_SpinorLorentz",0,1⟩,⟨"SeedCore.L0_Seed",0,0⟩,by decide,by decide⟩
]

def batch004 : List Edge := [
  ⟨⟨"SeedCore.L1_AxisSamplingAndDimension",1,2⟩,⟨"SeedCore.L1_GeometricExtremaToClock",1,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L1_Clock12_60",1,0⟩,⟨"SeedCore.L0_Seed",0,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L1_GeometricExtremaToClock",1,1⟩,⟨"SeedCore.L0_RayActionAndPhaseSymmetry",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L1_GeometricExtremaToClock",1,1⟩,⟨"SeedCore.L1_Clock12_60",1,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L1_PhaseSplitAndPeriodSignature",1,2⟩,⟨"SeedCore.L1_GeometricExtremaToClock",1,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L2_DirectionHistoryMemory",2,1⟩,⟨"SeedCore.L0_RayActionAndPhaseSymmetry",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L2_DirectionHistoryMemory",2,1⟩,⟨"SeedCore.L2_Memory240",2,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L2_HistoryCoding240",2,1⟩,⟨"SeedCore.L0_Seed",0,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L2_HistoryCoding240",2,1⟩,⟨"SeedCore.L1_AxisSamplingAndDimension",1,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L2_HistoryCoding240",2,1⟩,⟨"SeedCore.L1_GeometricExtremaToClock",1,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L2_HistoryCoding240",2,1⟩,⟨"SeedCore.L2_Memory240",2,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L2_Memory240",2,0⟩,⟨"SeedCore.L1_Clock12_60",1,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L2_OddAxisObstructionAndSheets",2,1⟩,⟨"SeedCore.L1_GeometricExtremaToClock",1,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L2_OddAxisObstructionAndSheets",2,1⟩,⟨"SeedCore.L2_Memory240",2,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L2_OptimalPackingAndTetraReadout",2,2⟩,⟨"SeedCore.L1_GeometricExtremaToClock",1,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L2_OptimalPackingAndTetraReadout",2,2⟩,⟨"SeedCore.L1_PhaseSplitAndPeriodSignature",1,2⟩,by decide,by decide⟩
]

def batch005 : List Edge := [
  ⟨⟨"SeedCore.L2_OptimalPackingAndTetraReadout",2,2⟩,⟨"SeedCore.L2_HistoryCoding240",2,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L2_OptimalPackingAndTetraReadout",2,2⟩,⟨"SeedCore.L2_OddAxisObstructionAndSheets",2,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L3_BondTransferAndWeightedLaplacian",3,6⟩,⟨"SeedCore.L0_RayActionAndPhaseSymmetry",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L3_BondTransferAndWeightedLaplacian",3,6⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L3_BondTransferAndWeightedLaplacian",3,6⟩,⟨"SeedCore.L3_LinkTransport",3,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L3_GraphPhaseReductionAndFaceSigns",3,7⟩,⟨"SeedCore.L2_Memory240",2,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L3_GraphPhaseReductionAndFaceSigns",3,7⟩,⟨"SeedCore.L3_BondTransferAndWeightedLaplacian",3,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L3_LatticeHodge",3,5⟩,⟨"SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge",3,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L3_LatticeNonAbelian",3,6⟩,⟨"SeedAlternatives",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L3_LatticeNonAbelian",3,6⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L3_LinkTransport",3,0⟩,⟨"SeedCore.L2_Memory240",2,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L3_R63Hodge",3,7⟩,⟨"SeedCore.L3_BondTransferAndWeightedLaplacian",3,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L3_SL2CGravity",3,7⟩,⟨"SeedCore.L0_SpinorLorentz",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L3_SL2CGravity",3,7⟩,⟨"SeedCore.L3_LatticeNonAbelian",3,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L4_ClockDiracWilson",4,2⟩,⟨"SeedCore.Bridges.Matter_ClockDirac_Bridge",3,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L4_ClockDiracWilson",4,2⟩,⟨"SeedCore.L3_LinkTransport",3,0⟩,by decide,by decide⟩
]

def batch006 : List Edge := [
  ⟨⟨"SeedCore.L4_ClockDiracWilson",4,2⟩,⟨"SeedCore.L4_DiracWilsonMaxwell",4,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L4_DiracKramersAndWilsonSelection",4,3⟩,⟨"SeedCore.L4_ClockDiracWilson",4,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L4_DiracKramersAndWilsonSelection",4,3⟩,⟨"SeedCore.L4_DiracWilsonMaxwell",4,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L4_DiracMaxwellBridge",4,0⟩,⟨"SID_Canonical.Act0_UnifiedPrimitives",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L4_DiracMaxwellBridge",4,0⟩,⟨"SeedAlternatives",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L4_DiracMaxwellBridge",4,0⟩,⟨"SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge",3,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L4_DiracMaxwellBridge",4,0⟩,⟨"SeedCore.L0_Seed",0,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L4_DiracWilsonConservation",4,2⟩,⟨"SeedCore.L4_DiracWilsonMaxwell",4,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L4_DiracWilsonMaxwell",4,1⟩,⟨"SeedCore.L4_DiracMaxwellBridge",4,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L4_DiracWilsonWellPosed",4,3⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L4_DiracWilsonWellPosed",4,3⟩,⟨"SeedCore.L4_DiracWilsonConservation",4,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSConnection",5,19⟩,⟨"SeedCore.L5_BPSHedgehog",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSConnection",5,19⟩,⟨"SeedCore.L5_BPSProfiles",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSHedgehog",5,18⟩,⟨"SeedCore.L5_BPSTail",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSHedgehog",5,18⟩,⟨"SeedCore.L5_BargmannPhaseAndBlochFiber",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSHedgehog",5,18⟩,⟨"SeedCore.L5_HiggsSelectionAndDerrickScale",5,16⟩,by decide,by decide⟩
]

def batch007 : List Edge := [
  ⟨⟨"SeedCore.L5_BPSIntegralAndRNAsymptotics",5,15⟩,⟨"SeedCore.L5_BlochHiggsJackiwRebbi",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSIntegralAndRNAsymptotics",5,15⟩,⟨"SeedCore.L5_UnifiedEYMHPlebanski",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSLocalization",5,21⟩,⟨"SeedCore.L5_BPSConnection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSLocalization",5,21⟩,⟨"SeedCore.L5_BPSHedgehog",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSLocalization",5,21⟩,⟨"SeedCore.L5_BPSMinimum3D",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSMinimum3D",5,20⟩,⟨"SeedCore.L5_BPSConnection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSMinimum3D",5,20⟩,⟨"SeedCore.L5_BPSProfiles",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSMinimum3D",5,20⟩,⟨"SeedCore.L5_BPSTail",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSMinimum3D",5,20⟩,⟨"SeedCore.L5_CurvedJRAndLandauG2",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSMinimum3D",5,20⟩,⟨"SeedCore.L5_HiggsSelectionAndDerrickScale",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSProfiles",5,16⟩,⟨"SeedCore.L5_BPSIntegralAndRNAsymptotics",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BPSTail",5,17⟩,⟨"SeedCore.L5_BPSProfiles",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BargmannChargeAndTwistedJR",5,8⟩,⟨"SeedCore.L5_BargmannPhaseAndBlochFiber",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BargmannChargeAndTwistedJR",5,8⟩,⟨"SeedCore.L5_JR3DSymmetriesAnd4DBeta",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BargmannCounterexampleAndOpticsLink",5,9⟩,⟨"SeedCore.L5_BargmannChargeAndTwistedJR",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BargmannCounterexampleAndOpticsLink",5,9⟩,⟨"SeedCore.L5_WeakFieldOpticsIntegrals",5,5⟩,by decide,by decide⟩
]

def batch008 : List Edge := [
  ⟨⟨"SeedCore.L5_BargmannPhaseAndBlochFiber",5,7⟩,⟨"SeedCore.L5_THooftProjectorAndResidualU1",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BargmannTriangleAndKoideNoGo",5,8⟩,⟨"SeedCore.L0_Abstract",0,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BargmannTriangleAndKoideNoGo",5,8⟩,⟨"SeedCore.L0_RayActionAndPhaseSymmetry",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BargmannTriangleAndKoideNoGo",5,8⟩,⟨"SeedCore.L5_BargmannPhaseAndBlochFiber",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BlochHiggsJackiwRebbi",5,2⟩,⟨"SeedCore.L0_SpinorLorentz",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BlochHiggsJackiwRebbi",5,2⟩,⟨"SeedCore.L3_LatticeNonAbelian",3,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BlochHiggsJackiwRebbi",5,2⟩,⟨"SeedCore.L4_DiracWilsonMaxwell",4,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_BlochHiggsJackiwRebbi",5,2⟩,⟨"SeedCore.L5_SpinMagneticAndNoether",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_CFLInstabilityAndNonlinearFermat",5,13⟩,⟨"SeedCore.L5_SharpCFLAndFermatRay",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_CoulombAndGreen",5,2⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_CoulombAndGreen",5,2⟩,⟨"SeedCore.L5_DiracMaxwellTwoSpecies",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_CoulombCasimir",5,5⟩,⟨"SeedCore.L5_HydrogenLevels",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_CoulombCasimir",5,5⟩,⟨"SeedCore.L5_SO4Lie",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_CoulombCasimir",5,5⟩,⟨"SeedCore.L5_SO4Shell",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_CurvedJRAndLandauG2",5,16⟩,⟨"SeedCore.L5_BPSIntegralAndRNAsymptotics",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_CurvedJRAndLandauG2",5,16⟩,⟨"SeedCore.L5_BlochHiggsJackiwRebbi",5,2⟩,by decide,by decide⟩
]

def batch009 : List Edge := [
  ⟨⟨"SeedCore.L5_DiracMaxwellPhysics",5,0⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_DiracMaxwellPhysics",5,0⟩,⟨"SeedCore.L4_DiracWilsonWellPosed",4,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_DiracMaxwellTwoSpecies",5,1⟩,⟨"SeedCore.L5_DiracMaxwellPhysics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_DiracQuantizationAndColorCenter",5,9⟩,⟨"SeedCore.L0_SU2Characterization",0,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_DiracQuantizationAndColorCenter",5,9⟩,⟨"SeedCore.L5_BargmannChargeAndTwistedJR",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_DiracQuantizationAndColorCenter",5,9⟩,⟨"SeedCore.L5_SU3YangMillsDynamics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_DiscreteConsistency",5,3⟩,⟨"SeedCore.L5_DiscreteIntegrator",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_DiscreteConsistency",5,3⟩,⟨"SeedCore.L5_SU3YangMillsDynamics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_DiscreteIntegrator",5,2⟩,⟨"SeedCore.L5_DiracMaxwellTwoSpecies",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_DiscreteOpticalInvariants",5,10⟩,⟨"SeedCore.L5_BargmannCounterexampleAndOpticsLink",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_DiscreteOpticalInvariants",5,10⟩,⟨"SeedCore.L5_OpticalMaxwellLattice",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,⟨"SeedCore.L5_JRCurrent",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_Euclidean4DWilsonMC",5,1⟩,⟨"SeedCore.L5_WilsonLoopsAndConfinementBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_FockSphereAndMadelungBounds",5,0⟩,⟨"SeedCore.L0_RayActionAndPhaseSymmetry",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_GeorgiGlashowSpectrum",5,3⟩,⟨"SeedCore.L5_BlochHiggsJackiwRebbi",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_HiggsSelectionAndDerrickScale",5,16⟩,⟨"SeedCore.L0_SU2Characterization",0,5⟩,by decide,by decide⟩
]

def batch010 : List Edge := [
  ⟨⟨"SeedCore.L5_HiggsSelectionAndDerrickScale",5,16⟩,⟨"SeedCore.L5_BPSIntegralAndRNAsymptotics",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_HopfEmbedding",5,7⟩,⟨"SeedCore.L0_SU2Characterization",0,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_HopfEmbedding",5,7⟩,⟨"SeedCore.L5_DiscreteIntegrator",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_HopfEmbedding",5,7⟩,⟨"SeedCore.L5_THooftProjectorAndResidualU1",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_HydrogenLevels",5,1⟩,⟨"SeedCore.L5_FockSphereAndMadelungBounds",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_HydrogenOperator",5,6⟩,⟨"SeedCore.L5_CoulombCasimir",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_JR3DSymmetriesAnd4DBeta",5,3⟩,⟨"SeedCore.L5_BlochHiggsJackiwRebbi",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_JR3DSymmetriesAnd4DBeta",5,3⟩,⟨"SeedCore.L5_Euclidean4DWilsonMC",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_JRChiralReduction",5,8⟩,⟨"SeedCore.L5_HopfEmbedding",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_JRCurrent",5,9⟩,⟨"SeedCore.L5_JRChiralReduction",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_LandauAbsAndHellmannFeynman",5,17⟩,⟨"SeedCore.L5_CurvedJRAndLandauG2",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_LinearChargeProbeAndDipoleBounds",5,10⟩,⟨"SeedCore.L5_CoulombAndGreen",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_LinearChargeProbeAndDipoleBounds",5,10⟩,⟨"SeedCore.L5_DiracQuantizationAndColorCenter",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_MonopoleBianchiBridge",5,4⟩,⟨"SeedCore.L5_GeorgiGlashowSpectrum",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_MonopoleBianchiBridge",5,4⟩,⟨"SeedCore.L5_MonopoleChargeBianchi",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_MonopoleChargeBianchi",5,3⟩,⟨"SeedCore.L5_BlochHiggsJackiwRebbi",5,2⟩,by decide,by decide⟩
]

def batch011 : List Edge := [
  ⟨⟨"SeedCore.L5_MonopoleChargeBianchi",5,3⟩,⟨"SeedCore.L5_DiracMaxwellPhysics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_OpticalMaxwellLattice",5,5⟩,⟨"SeedCore.L4_DiracMaxwellBridge",4,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_OpticalMaxwellLattice",5,5⟩,⟨"SeedCore.L5_DiracMaxwellPhysics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_OpticalMaxwellLattice",5,5⟩,⟨"SeedCore.L5_SUNConfinementAndOpticalMetric",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_OpticalStabilityAndRemainder",5,11⟩,⟨"SeedCore.L5_DiscreteOpticalInvariants",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_R63Optical",5,11⟩,⟨"SeedCore.L3_R63Hodge",3,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_R63Optical",5,11⟩,⟨"SeedCore.L5_DiscreteOpticalInvariants",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_SO4Lie",5,4⟩,⟨"SeedCore.L5_FockSphereAndMadelungBounds",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_SO4Lie",5,4⟩,⟨"SeedCore.L5_GeorgiGlashowSpectrum",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_SO4Shell",5,1⟩,⟨"SeedCore.L5_SO4Spin",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_SU3YangMillsDynamics",5,0⟩,⟨"SeedCore.L3_LatticeNonAbelian",3,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_SUNConfinementAndOpticalMetric",5,4⟩,⟨"SeedCore.L5_JR3DSymmetriesAnd4DBeta",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_SeedLorentzLinks",5,2⟩,⟨"SeedCore.Bridges.Matter_InvariantMass_Bridge",3,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_SeedLorentzLinks",5,2⟩,⟨"SeedCore.L0_SpinorLorentz",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_SeedLorentzLinks",5,2⟩,⟨"SeedCore.L5_SpinMagneticAndNoether",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_SeedSelectionHypotheses",5,17⟩,⟨"SeedCore.L4_DiracKramersAndWilsonSelection",4,3⟩,by decide,by decide⟩
]

def batch012 : List Edge := [
  ⟨⟨"SeedCore.L5_SeedSelectionHypotheses",5,17⟩,⟨"SeedCore.L5_DiracQuantizationAndColorCenter",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_SeedSelectionHypotheses",5,17⟩,⟨"SeedCore.L5_HiggsSelectionAndDerrickScale",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_SharpCFLAndFermatRay",5,12⟩,⟨"SeedCore.L5_OpticalStabilityAndRemainder",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_SolitonNoGo",5,3⟩,⟨"SeedCore.L5_CoulombAndGreen",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_SpinMagneticAndNoether",5,1⟩,⟨"SeedCore.L5_SU3YangMillsDynamics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_SpinorLLLAndChiralHF",5,18⟩,⟨"SeedCore.L5_LandauAbsAndHellmannFeynman",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_THooftProjectionAndDirac1D",5,5⟩,⟨"SeedCore.L5_MonopoleBianchiBridge",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_THooftProjectorAndResidualU1",5,6⟩,⟨"SeedCore.L5_THooftProjectionAndDirac1D",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_TransverseMaxwellAndOpticsImpact",5,6⟩,⟨"SeedCore.L5_DiracMaxwellPhysics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_TransverseMaxwellAndOpticsImpact",5,6⟩,⟨"SeedCore.L5_OpticalMaxwellLattice",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_TransverseMaxwellAndOpticsImpact",5,6⟩,⟨"SeedCore.L5_WeakFieldOpticsIntegrals",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_UnifiedEYMHPlebanski",5,14⟩,⟨"SeedCore.L5_CFLInstabilityAndNonlinearFermat",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_WeakFieldOpticsIntegrals",5,5⟩,⟨"SeedCore.L5_SUNConfinementAndOpticalMetric",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L5_WilsonLoopsAndConfinementBase",5,0⟩,⟨"SeedCore.L3_LatticeNonAbelian",3,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_FourierSymbols",6,2⟩,⟨"SeedCore.L5_TransverseMaxwellAndOpticsImpact",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_FourierSymbols",6,2⟩,⟨"SeedCore.L6_UnifiedGatesV2",6,1⟩,by decide,by decide⟩
]

def batch013 : List Edge := [
  ⟨⟨"SeedCore.L6_LinearContinuum",6,3⟩,⟨"SeedCore.L5_DiscreteIntegrator",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_LinearContinuum",6,3⟩,⟨"SeedCore.L6_FourierSymbols",6,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_LinearGauss",6,4⟩,⟨"SeedCore.L6_LinearContinuum",6,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_LocalConsistency",6,3⟩,⟨"SeedCore.L6_FourierSymbols",6,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_LocalizationCriterion",6,3⟩,⟨"SeedCore.L6_StandingModes",6,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_NonlinearCoupledContinuumGate",6,6⟩,⟨"SeedCore.L6_LinearContinuum",6,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_NonlinearCoupledContinuumGate",6,6⟩,⟨"SeedCore.L6_VariantB",6,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_StandingModes",6,2⟩,⟨"SeedCore.L5_DiscreteIntegrator",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_StandingModes",6,2⟩,⟨"SeedCore.L6_UnifiedGatesV2",6,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_UnifiedGates",6,0⟩,⟨"SeedCore.L0_Abstract",0,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_UnifiedGates",6,0⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_UnifiedGates",6,0⟩,⟨"SeedCore.L3_LatticeNonAbelian",3,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_UnifiedGates",6,0⟩,⟨"SeedCore.L4_DiracWilsonWellPosed",4,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_UnifiedGates",6,0⟩,⟨"SeedCore.L5_CoulombAndGreen",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_UnifiedGates",6,0⟩,⟨"SeedCore.L5_DiracMaxwellPhysics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_UnifiedGates",6,0⟩,⟨"SeedCore.L5_DiracMaxwellTwoSpecies",5,1⟩,by decide,by decide⟩
]

def batch014 : List Edge := [
  ⟨⟨"SeedCore.L6_UnifiedGates",6,0⟩,⟨"SeedCore.L5_DiscreteConsistency",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_UnifiedGates",6,0⟩,⟨"SeedCore.L5_DiscreteIntegrator",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_UnifiedGates",6,0⟩,⟨"SeedCore.L5_SU3YangMillsDynamics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_UnifiedGates",6,0⟩,⟨"SeedCore.L5_SolitonNoGo",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_UnifiedGates",6,0⟩,⟨"SeedCore.L5_SpinMagneticAndNoether",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_UnifiedGates",6,0⟩,⟨"SeedCore.Spine",3,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_UnifiedGatesV2",6,1⟩,⟨"SeedCore.L6_UnifiedGates",6,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_VariantB",6,5⟩,⟨"SeedCore.L6_LinearContinuum",6,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L6_VariantB",6,5⟩,⟨"SeedCore.L6_LinearGauss",6,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_BlockPassage",7,3⟩,⟨"SeedCore.L6_LocalConsistency",6,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_BlockPassage",7,3⟩,⟨"SeedCore.L7_MeshCauchy",7,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_CanonicalFlow",7,1⟩,⟨"SeedCore.L6_NonlinearCoupledContinuumGate",6,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_CanonicalFlow",7,1⟩,⟨"SeedCore.L7_OneFlowTrajectory",7,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_MeshCauchy",7,2⟩,⟨"SeedCore.L7_CanonicalFlow",7,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_NeutralTrace",7,5⟩,⟨"SeedCore.L6_LinearContinuum",6,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_NeutralTrace",7,5⟩,⟨"SeedCore.L7_SpatialCriterion",7,4⟩,by decide,by decide⟩
]

def batch015 : List Edge := [
  ⟨⟨"SeedCore.L7_OneFlowTrajectory",7,0⟩,⟨"SeedCore.L6_UnifiedGatesV2",6,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_SeedUniverse",7,0⟩,⟨"SeedCore.L6_UnifiedGates",6,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_SpatialCriterion",7,4⟩,⟨"SeedCore.L7_BlockPassage",7,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L0_Abstract",0,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L0_HilbertExchangeAndFlavorBounds",0,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L0_RayActionAndPhaseSymmetry",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L0_SU2Characterization",0,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L0_SpinorLorentz",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L1_AxisSamplingAndDimension",1,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L1_GeometricExtremaToClock",1,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L1_PhaseSplitAndPeriodSignature",1,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L2_DirectionHistoryMemory",2,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L2_HistoryCoding240",2,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L2_OddAxisObstructionAndSheets",2,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L2_OptimalPackingAndTetraReadout",2,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L3_BondTransferAndWeightedLaplacian",3,6⟩,by decide,by decide⟩
]

def batch016 : List Edge := [
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L3_GraphPhaseReductionAndFaceSigns",3,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L3_LatticeNonAbelian",3,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L3_R63Hodge",3,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L3_SL2CGravity",3,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L4_ClockDiracWilson",4,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L4_DiracKramersAndWilsonSelection",4,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L4_DiracWilsonConservation",4,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L4_DiracWilsonMaxwell",4,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L4_DiracWilsonWellPosed",4,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_BPSIntegralAndRNAsymptotics",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_BargmannChargeAndTwistedJR",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_BargmannCounterexampleAndOpticsLink",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_BargmannPhaseAndBlochFiber",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_BargmannTriangleAndKoideNoGo",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_BlochHiggsJackiwRebbi",5,2⟩,by decide,by decide⟩
]

def batch017 : List Edge := [
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_CFLInstabilityAndNonlinearFermat",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_CoulombAndGreen",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_CurvedJRAndLandauG2",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_DiracMaxwellPhysics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_DiracMaxwellTwoSpecies",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_DiracQuantizationAndColorCenter",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_DiscreteConsistency",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_DiscreteIntegrator",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_DiscreteOpticalInvariants",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_Euclidean4DWilsonMC",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_FockSphereAndMadelungBounds",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_GeorgiGlashowSpectrum",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_HiggsSelectionAndDerrickScale",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_HopfEmbedding",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_JR3DSymmetriesAnd4DBeta",5,3⟩,by decide,by decide⟩
]

def batch018 : List Edge := [
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_JRChiralReduction",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_JRCurrent",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_LandauAbsAndHellmannFeynman",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_LinearChargeProbeAndDipoleBounds",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_MonopoleBianchiBridge",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_MonopoleChargeBianchi",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_OpticalMaxwellLattice",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_OpticalStabilityAndRemainder",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_R63Optical",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_SU3YangMillsDynamics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_SUNConfinementAndOpticalMetric",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_SeedLorentzLinks",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_SeedSelectionHypotheses",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_SharpCFLAndFermatRay",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_SolitonNoGo",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_SpinMagneticAndNoether",5,1⟩,by decide,by decide⟩
]

def batch019 : List Edge := [
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_SpinorLLLAndChiralHF",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_THooftProjectionAndDirac1D",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_THooftProjectorAndResidualU1",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_TransverseMaxwellAndOpticsImpact",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_UnifiedEYMHPlebanski",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_WeakFieldOpticsIntegrals",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L5_WilsonLoopsAndConfinementBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L6_UnifiedGates",6,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L6_UnifiedGatesV2",6,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L7_OneFlowTrajectory",7,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,⟨"SeedCore.L7_SeedUniverse",7,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L5_BPSConnection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L5_BPSHedgehog",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L5_BPSLocalization",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L5_BPSMinimum3D",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L5_BPSProfiles",5,16⟩,by decide,by decide⟩
]

def batch020 : List Edge := [
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L5_BPSTail",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L5_CoulombCasimir",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L5_HydrogenLevels",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L5_HydrogenOperator",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L5_SO4Lie",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L5_SO4Shell",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L5_SO4Spin",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L6_FourierSymbols",6,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L6_LinearContinuum",6,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L6_LinearGauss",6,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L6_LocalConsistency",6,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L6_LocalizationCriterion",6,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L6_NonlinearCoupledContinuumGate",6,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L6_StandingModes",6,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L6_VariantB",6,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L7_BlockPassage",7,3⟩,by decide,by decide⟩
]

def batch021 : List Edge := [
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L7_CanonicalFlow",7,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L7_MeshCauchy",7,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L7_NeutralTrace",7,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L7_SpatialCriterion",7,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L8_LegacyCompat",8,0⟩,⟨"SeedCore.Bridges.Hilbert_PauliQubit_Bridge",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L8_LegacyCompat",8,0⟩,⟨"SeedCore.Bridges.TDM240_ContinuumDiracWalk_Bridge",3,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.L8_LegacyCompat",8,0⟩,⟨"SeedCore.L7_SeedUniverse",7,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Spine",3,2⟩,⟨"SeedCore.Gates",3,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Spine",3,2⟩,⟨"SeedCore.L0_Seed",0,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Spine",3,2⟩,⟨"SeedCore.L1_Clock12_60",1,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Spine",3,2⟩,⟨"SeedCore.L2_Memory240",2,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.Spine",3,2⟩,⟨"SeedCore.L3_LinkTransport",3,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Architecture.UniArchitecture",5,39⟩,⟨"SeedCore.V5.FaceFlux.UniFaceGlobal",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Architecture.UniArchitecture",5,39⟩,⟨"SeedCore.V5.LiePotential.LieAAxisHamilton",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Architecture.UniArchitecture",5,39⟩,⟨"SeedCore.V5.LiePotential.LieAGauss",5,23⟩,by decide,by decide⟩
]

def batch022 : List Edge := [
  ⟨⟨"SeedCore.V5.Architecture.UniArchitecture",5,39⟩,⟨"SeedCore.V5.LiePotential.UniCoverBarrier",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCAction",5,15⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCAction",5,15⟩,⟨"SeedCore.V5.Charge.ChargeCCharacter",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCAction",5,15⟩,⟨"SeedCore.V5.Charge.ChargeCForms",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCActive",5,26⟩,⟨"SeedCore.V5.Charge.ChargeCMissing",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCActive",5,26⟩,⟨"SeedCore.V5.Charge.ChargeCVariation",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCAdjoint",5,17⟩,⟨"SeedCore.V5.Charge.ChargeCHiggsEnergy",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCAllHiggs",5,35⟩,⟨"SeedCore.V5.Charge.ChargeCSignHiggs",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCAlternating",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCSharp",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCAlternating",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCStagger",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCArithmetic",5,39⟩,⟨"SeedCore.V5.Charge.ChargeCDivisor",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCAxial",5,19⟩,⟨"SeedCore.V5.Charge.ChargeCWilson",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCBackground",5,20⟩,⟨"SeedCore.V5.Charge.ChargeCAxial",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCBackground",5,20⟩,⟨"SeedCore.V5.Charge.ChargeCDetect",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCBackgroundEnergy",5,22⟩,⟨"SeedCore.V5.Charge.ChargeCBonds",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCBackgroundEnergy",5,22⟩,⟨"SeedCore.V5.Charge.ChargeCCanonical",5,16⟩,by decide,by decide⟩
]

def batch023 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCBalance",5,29⟩,⟨"SeedCore.V5.Charge.ChargeCCriterion",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCBalance",5,29⟩,⟨"SeedCore.V5.Charge.ChargeCSharp",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCBlocks",5,13⟩,⟨"SeedCore.V5.Charge.ChargeCWeyl",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCBonds",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCBackground",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCBonds",5,21⟩,⟨"SeedCore.V5.YangMills.B1RestrictSpin",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCBranchBound",5,25⟩,⟨"SeedCore.V5.Charge.ChargeCTangent",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCCanonical",5,16⟩,⟨"SeedCore.V5.Charge.ChargeCAction",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCCharacter",5,11⟩,⟨"SeedCore.V5.Charge.ChargeCFundamental",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCChiral",5,20⟩,⟨"SeedCore.V5.Charge.ChargeCNoGo",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCClifford",5,24⟩,⟨"SeedCore.V5.Charge.ChargeCNaive",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCColour",5,11⟩,⟨"SeedCore.V5.Charge.ChargeCFundamental",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCCompensation",5,24⟩,⟨"SeedCore.V5.Charge.ChargeCResidual",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCCopies",5,23⟩,⟨"SeedCore.V5.Charge.ChargeCTrace",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCCopies",5,23⟩,⟨"SeedCore.V5.Charge.ChargeCUniversal",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCCopySignal",5,31⟩,⟨"SeedCore.V5.Charge.ChargeCMinimum",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCCopySignal",5,31⟩,⟨"SeedCore.V5.Charge.ChargeCShiftedPair",5,30⟩,by decide,by decide⟩
]

def batch024 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCCriterion",5,28⟩,⟨"SeedCore.V5.Charge.ChargeCPeriodic",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCCurrentBound",5,36⟩,⟨"SeedCore.V5.Charge.ChargeCDataRigidity",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCCurrentExact",5,37⟩,⟨"SeedCore.V5.Charge.ChargeCCopySignal",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCCurrentExact",5,37⟩,⟨"SeedCore.V5.Charge.ChargeCCurrentBound",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCCycle",5,39⟩,⟨"SeedCore.V5.Charge.ChargeCSphereBound",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCCycle",5,39⟩,⟨"SeedCore.V5.Charge.ChargeCTwoEnds",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCCycleBound",5,40⟩,⟨"SeedCore.V5.Charge.ChargeCCurrentExact",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCCycleBound",5,40⟩,⟨"SeedCore.V5.Charge.ChargeCCycle",5,39⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCDataLift",5,33⟩,⟨"SeedCore.V5.Charge.ChargeCFit",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCDataLift",5,33⟩,⟨"SeedCore.V5.Charge.ChargeCVacuumLift",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCDataRigidity",5,35⟩,⟨"SeedCore.V5.Charge.ChargeCDipoles",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCDataRigidity",5,35⟩,⟨"SeedCore.V5.Charge.ChargeCPadding",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCDetect",5,17⟩,⟨"SeedCore.V5.Charge.ChargeCProbes",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCDilation",5,18⟩,⟨"SeedCore.V5.Charge.ChargeCAdjoint",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCDilationEnergy",5,19⟩,⟨"SeedCore.V5.Charge.ChargeCDilation",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCDipoleCurve",5,34⟩,⟨"SeedCore.V5.Charge.ChargeCOrbitBase",5,33⟩,by decide,by decide⟩
]

def batch025 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCDipoleCurve",5,34⟩,⟨"SeedCore.V5.Charge.ChargeCVacuumLift",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCDipoles",5,34⟩,⟨"SeedCore.V5.Charge.ChargeCDataLift",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCDivisor",5,38⟩,⟨"SeedCore.V5.Charge.ChargeCStateExact",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCEdgeEnergy",5,24⟩,⟨"SeedCore.V5.Charge.ChargeCRealLinear",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCEdgeEnergy",5,24⟩,⟨"SeedCore.V5.Charge.ChargeCRigidity",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCEnergy",5,18⟩,⟨"SeedCore.V5.Charge.ChargeCJR",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCEnergy",5,18⟩,⟨"SeedCore.V5.Charge.ChargeCProduct",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCEnergy",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictSpin",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCExact",5,36⟩,⟨"SeedCore.V5.Charge.ChargeCExtension",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCExact",5,36⟩,⟨"SeedCore.V5.Charge.ChargeCPartners",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCExtension",5,35⟩,⟨"SeedCore.V5.Charge.ChargeCGradedGauge",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCExtension",5,35⟩,⟨"SeedCore.V5.Charge.ChargeCWeighted",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCFibreMetric",5,27⟩,⟨"SeedCore.L5_DiracMaxwellTwoSpecies",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCFibreMetric",5,27⟩,⟨"SeedCore.V5.Charge.ChargeCFlavourBonds",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCFibreMetric",5,27⟩,⟨"SeedCore.V5.Charge.ChargeCRealBound",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCFiniteOrbit",5,13⟩,⟨"SeedCore.V5.Charge.ChargeCHiggs",5,12⟩,by decide,by decide⟩
]

def batch026 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCFit",5,32⟩,⟨"SeedCore.V5.Charge.ChargeCSwap",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCFlavour",5,19⟩,⟨"SeedCore.V5.Charge.ChargeCGauss",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCFlavour",5,19⟩,⟨"SeedCore.V5.Charge.ChargeCTransport",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCFlavourBonds",5,26⟩,⟨"SeedCore.V5.Charge.ChargeCVariation",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCForms",5,14⟩,⟨"SeedCore.V5.Charge.ChargeCBlocks",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCFourVectors",5,29⟩,⟨"SeedCore.V5.Charge.ChargeCQuadratic",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCFrames",5,18⟩,⟨"SeedCore.V5.Charge.ChargeCGauss",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCFrames",5,18⟩,⟨"SeedCore.V5.Charge.ChargeCOperator",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCFrequency",5,12⟩,⟨"SeedCore.V5.Charge.ChargeCCharacter",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCFrontier",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCChiral",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCFrontier",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCSharp",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCFundamental",5,10⟩,⟨"SeedCore.L5_JRCurrent",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCGauss",5,17⟩,⟨"SeedCore.V5.Charge.ChargeCGenerator",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCGenerator",5,16⟩,⟨"SeedCore.V5.Charge.ChargeCAction",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCGlobalExact",5,48⟩,⟨"SeedCore.V5.Charge.ChargeCPlacements",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCGradedGauge",5,34⟩,⟨"SeedCore.V5.Charge.ChargeCSpectral",5,33⟩,by decide,by decide⟩
]

def batch027 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCGradedVariation",5,37⟩,⟨"SeedCore.V5.Charge.ChargeCExact",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCGrading",5,32⟩,⟨"SeedCore.V5.Charge.ChargeCProjectors",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCGroupScale",5,35⟩,⟨"SeedCore.V5.Charge.ChargeCMarker",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCGroupScale",5,35⟩,⟨"SeedCore.V5.Charge.ChargeCSupport",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCHarmonic",5,21⟩,⟨"SeedCore.L5_DiracMaxwellTwoSpecies",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCHarmonic",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCFrequency",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCHarmonic",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCHiggs",5,12⟩,⟨"SeedCore.V5.Charge.ChargeCFundamental",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCHiggs",5,12⟩,⟨"SeedCore.V5.YangMills.B1YMColor",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCHiggsEnergy",5,16⟩,⟨"SeedCore.V5.Charge.ChargeCFiniteOrbit",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCHiggsEnergy",5,16⟩,⟨"SeedCore.V5.Charge.ChargeCHiggsProbe",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCHiggsLink",5,17⟩,⟨"SeedCore.V5.Charge.ChargeCHiggsEnergy",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCHiggsLink",5,17⟩,⟨"SeedCore.V5.Charge.ChargeCProbes",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCHiggsProbe",5,15⟩,⟨"SeedCore.V5.Charge.ChargeCHiggs",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCHiggsProbe",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMEnergy",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCHopSquare",5,28⟩,⟨"SeedCore.V5.Charge.ChargeCFibreMetric",5,27⟩,by decide,by decide⟩
]

def batch028 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCHopSquare",5,28⟩,⟨"SeedCore.V5.Charge.ChargeCWilson",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCIsometry",5,30⟩,⟨"SeedCore.V5.Charge.ChargeCSaturation",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCJR",5,17⟩,⟨"SeedCore.V5.Charge.ChargeCProbes",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCJoint",5,31⟩,⟨"SeedCore.V5.Charge.ChargeCJointBond",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCJointBond",5,30⟩,⟨"SeedCore.V5.Charge.ChargeCHiggsLink",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCJointBond",5,30⟩,⟨"SeedCore.V5.Charge.ChargeCLocalUnique",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCJointLaw",5,32⟩,⟨"SeedCore.V5.Charge.ChargeCJoint",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCJointLaw",5,32⟩,⟨"SeedCore.V5.Charge.ChargeCWeighted",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCJointVacuum",5,33⟩,⟨"SeedCore.V5.Charge.ChargeCJointLaw",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCKinetic",5,31⟩,⟨"SeedCore.V5.Charge.ChargeCQuadratic",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCKinetic",5,31⟩,⟨"SeedCore.V5.Charge.ChargeCShiftedPair",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCKramers",5,18⟩,⟨"SeedCore.L4_DiracKramersAndWilsonSelection",4,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCKramers",5,18⟩,⟨"SeedCore.V5.Charge.ChargeCPolar",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCLineModel",5,25⟩,⟨"SeedCore.V5.Charge.ChargeCMinimum",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCLines",5,20⟩,⟨"SeedCore.V5.Charge.ChargeCFlavour",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCLinkTest",5,28⟩,⟨"SeedCore.V5.Charge.ChargeCFibreMetric",5,27⟩,by decide,by decide⟩
]

def batch029 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCLinkTest",5,28⟩,⟨"SeedCore.V5.Charge.ChargeCHarmonic",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCLocalAction",5,28⟩,⟨"SeedCore.V5.Charge.ChargeCPinning",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCLocalGauss",5,20⟩,⟨"SeedCore.V5.Charge.ChargeCGauss",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCLocalGauss",5,20⟩,⟨"SeedCore.V5.Charge.ChargeCRigidity",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCLocalUnique",5,29⟩,⟨"SeedCore.V5.Charge.ChargeCLocalAction",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCLoopSign",5,37⟩,⟨"SeedCore.V5.Charge.ChargeCSignTwist",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCMarker",5,34⟩,⟨"SeedCore.V5.Charge.ChargeCOrbitBase",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCMinimum",5,24⟩,⟨"SeedCore.V5.Charge.ChargeCCopies",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCMissing",5,25⟩,⟨"SeedCore.V5.Charge.ChargeCClifford",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCMissing",5,25⟩,⟨"SeedCore.V5.Charge.ChargeCPolar",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCMoment",5,18⟩,⟨"SeedCore.V5.Charge.ChargeCGauss",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCMultiplicity",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCCharacter",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCMultiplicity",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCPolar",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCMultiplicity",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCNaive",5,23⟩,⟨"SeedCore.V5.Charge.ChargeCParity",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCNeutralSite",5,30⟩,⟨"SeedCore.V5.Charge.ChargeCBalance",5,29⟩,by decide,by decide⟩
]

def batch030 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCNoGo",5,19⟩,⟨"SeedCore.V5.Charge.ChargeCEnergy",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCNoGo",5,19⟩,⟨"SeedCore.V5.Charge.ChargeCHiggs",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCNoGo",5,19⟩,⟨"SeedCore.V5.Charge.ChargeCMoment",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCNoGo",5,19⟩,⟨"SeedCore.V5.Charge.ChargeCTransport",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCNonlinear",5,27⟩,⟨"SeedCore.V5.Charge.ChargeCKramers",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCNonlinear",5,27⟩,⟨"SeedCore.V5.Charge.ChargeCVacuumLift",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCNonlocal",5,35⟩,⟨"SeedCore.V5.Charge.ChargeCDipoleCurve",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCNonlocalPair",5,45⟩,⟨"SeedCore.V5.Charge.ChargeCNonlocal",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCNonlocalPair",5,45⟩,⟨"SeedCore.V5.Charge.ChargeCObservableExact",5,44⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCObservableExact",5,44⟩,⟨"SeedCore.V5.Charge.ChargeCPairLines",5,43⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCOnsite",5,26⟩,⟨"SeedCore.V5.Charge.ChargeCVariation",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCOperator",5,15⟩,⟨"SeedCore.V5.Charge.ChargeCForms",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCOrbit",5,30⟩,⟨"SeedCore.L5_DiracMaxwellTwoSpecies",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCOrbit",5,30⟩,⟨"SeedCore.V5.Charge.ChargeCLocalUnique",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCOrbit",5,30⟩,⟨"SeedCore.V5.Charge.ChargeCPartners",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCOrbitBase",5,33⟩,⟨"SeedCore.V5.Charge.ChargeCOrbitPeriod",5,32⟩,by decide,by decide⟩
]

def batch031 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCOrbitMap",5,36⟩,⟨"SeedCore.V5.Charge.ChargeCGroupScale",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCOrbitMap",5,36⟩,⟨"SeedCore.V5.Charge.ChargeCRadial",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCOrbitPeriod",5,32⟩,⟨"SeedCore.V5.Charge.ChargeCStatePack",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCPadding",5,34⟩,⟨"SeedCore.V5.Charge.ChargeCDataLift",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCPairLines",5,43⟩,⟨"SeedCore.V5.Charge.ChargeCLineModel",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCPairLines",5,43⟩,⟨"SeedCore.V5.Charge.ChargeCSinglePair",5,42⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCParameter",5,33⟩,⟨"SeedCore.V5.Charge.ChargeCCompensation",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCParameter",5,33⟩,⟨"SeedCore.V5.Charge.ChargeCJointLaw",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCParity",5,22⟩,⟨"SeedCore.V5.Charge.ChargeCScalarSite",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCPartners",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCSharp",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCPartners",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCPencil",5,12⟩,⟨"SeedCore.V5.Charge.ChargeCColour",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCPeriodic",5,27⟩,⟨"SeedCore.V5.Charge.ChargeCActive",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCPinning",5,27⟩,⟨"SeedCore.V5.Charge.ChargeCFlavourBonds",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCPlacements",5,47⟩,⟨"SeedCore.V5.Charge.ChargeCRegularCode",5,46⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCPolar",5,17⟩,⟨"SeedCore.V5.Charge.ChargeCCanonical",5,16⟩,by decide,by decide⟩
]

def batch032 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCPolar",5,17⟩,⟨"SeedCore.V5.YangMills.B1YMCoupling",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCProbes",5,16⟩,⟨"SeedCore.V5.Charge.ChargeCOperator",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCProduct",5,17⟩,⟨"SeedCore.V5.Charge.ChargeCGenerator",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCProjectors",5,31⟩,⟨"SeedCore.V5.Charge.ChargeCNeutralSite",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCPureLines",5,16⟩,⟨"SeedCore.V5.Charge.ChargeCAction",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCPureLines",5,16⟩,⟨"SeedCore.V5.Charge.ChargeCPencil",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCQuadratic",5,28⟩,⟨"SeedCore.V5.Charge.ChargeCFibreMetric",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCRadial",5,34⟩,⟨"SeedCore.V5.Charge.ChargeCOrbitBase",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCReal",5,12⟩,⟨"SeedCore.V5.Charge.ChargeCCharacter",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCReal",5,12⟩,⟨"SeedCore.V5.Charge.ChargeCColour",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCRealBound",5,22⟩,⟨"SeedCore.V5.Charge.ChargeCMultiplicity",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCRealBound",5,22⟩,⟨"SeedCore.V5.Charge.ChargeCPencil",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCRealBound",5,22⟩,⟨"SeedCore.V5.Charge.ChargeCReal",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCRealLinear",5,23⟩,⟨"SeedCore.V5.Charge.ChargeCBackgroundEnergy",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCRegular",5,27⟩,⟨"SeedCore.V5.Charge.ChargeCOnsite",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCRegularCode",5,46⟩,⟨"SeedCore.V5.Charge.ChargeCNonlocalPair",5,45⟩,by decide,by decide⟩
]

def batch033 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCResidual",5,23⟩,⟨"SeedCore.V5.Charge.ChargeCBackgroundEnergy",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResidual",5,23⟩,⟨"SeedCore.V5.Charge.ChargeCUnified",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCAlternating",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCArithmetic",5,39⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCDilationEnergy",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCFrames",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCFrontier",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCGlobalExact",5,48⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCLineModel",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCLoopSign",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCNonlinear",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCObservableExact",5,44⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCParameter",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCPureLines",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCSeparation",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCVacuum",5,22⟩,by decide,by decide⟩
]

def batch034 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCRigidity",5,19⟩,⟨"SeedCore.V5.Charge.ChargeCWilson",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSaturation",5,29⟩,⟨"SeedCore.V5.Charge.ChargeCHopSquare",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCScalarSite",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCBackground",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCScalarSite",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCLocalGauss",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCScalarSite",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCStagger",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSelfLink",5,41⟩,⟨"SeedCore.V5.Charge.ChargeCCycleBound",5,40⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSelfLink",5,41⟩,⟨"SeedCore.V5.Charge.ChargeCPartners",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSeparation",5,38⟩,⟨"SeedCore.V5.Charge.ChargeCGradedVariation",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSeparation",5,38⟩,⟨"SeedCore.V5.Charge.ChargeCLocalUnique",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSharp",5,18⟩,⟨"SeedCore.V5.Charge.ChargeCGauss",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSharp",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauss",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCShiftedPair",5,30⟩,⟨"SeedCore.V5.Charge.ChargeCLinkTest",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCShiftedPair",5,30⟩,⟨"SeedCore.V5.Charge.ChargeCSaturation",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSignHiggs",5,34⟩,⟨"SeedCore.V5.Charge.ChargeCJointVacuum",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSignTwist",5,36⟩,⟨"SeedCore.V5.Charge.ChargeCAllHiggs",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSignTwist",5,36⟩,⟨"SeedCore.V5.Charge.ChargeCSharp",5,18⟩,by decide,by decide⟩
]

def batch035 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCSinglePair",5,42⟩,⟨"SeedCore.V5.Charge.ChargeCSelfLink",5,41⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSite",5,17⟩,⟨"SeedCore.V5.Charge.ChargeCProbes",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSources",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCLines",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSources",5,21⟩,⟨"SeedCore.V5.YangMills.B1RestrictColour",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSpectral",5,33⟩,⟨"SeedCore.V5.Charge.ChargeCGrading",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSphereBound",5,38⟩,⟨"SeedCore.V5.Charge.ChargeCSphereLine",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSphereLine",5,37⟩,⟨"SeedCore.V5.Charge.ChargeCCurrentBound",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSphereLine",5,37⟩,⟨"SeedCore.V5.Charge.ChargeCSpherePhase",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSpherePhase",5,34⟩,⟨"SeedCore.V5.Charge.ChargeCOrbitBase",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSpherePhase",5,34⟩,⟨"SeedCore.V5.Charge.ChargeCShiftedPair",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSpherePhase",5,34⟩,⟨"SeedCore.V5.Charge.ChargeCSphereTest",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSphereTest",5,30⟩,⟨"SeedCore.V5.Charge.ChargeCCopies",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSphereTest",5,30⟩,⟨"SeedCore.V5.Charge.ChargeCFourVectors",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCStagger",5,20⟩,⟨"SeedCore.V5.Charge.ChargeCAxial",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCStagger",5,20⟩,⟨"SeedCore.V5.Charge.ChargeCRigidity",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCStateBound",5,33⟩,⟨"SeedCore.V5.Charge.ChargeCOrbitPeriod",5,32⟩,by decide,by decide⟩
]

def batch036 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCStateExact",5,37⟩,⟨"SeedCore.V5.Charge.ChargeCOrbitMap",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCStatePack",5,31⟩,⟨"SeedCore.V5.Charge.ChargeCNonlinear",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCStatePack",5,31⟩,⟨"SeedCore.V5.Charge.ChargeCOrbit",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSupport",5,34⟩,⟨"SeedCore.V5.Charge.ChargeCStateBound",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSwap",5,31⟩,⟨"SeedCore.V5.Charge.ChargeCIsometry",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCSwap",5,31⟩,⟨"SeedCore.V5.Charge.ChargeCShiftedPair",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCTangent",5,24⟩,⟨"SeedCore.V5.Charge.ChargeCCopies",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCTangent",5,24⟩,⟨"SeedCore.V5.Charge.ChargeCRealBound",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCTrace",5,22⟩,⟨"SeedCore.V5.Charge.ChargeCSources",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCTransport",5,18⟩,⟨"SeedCore.V5.Charge.ChargeCProduct",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCTwoEnds",5,37⟩,⟨"SeedCore.V5.Charge.ChargeCCurrentBound",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCTwoEnds",5,37⟩,⟨"SeedCore.V5.Charge.ChargeCKinetic",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCUnified",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCGauss",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCUnified",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCJR",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCUnified",5,21⟩,⟨"SeedCore.V5.Charge.ChargeCTransport",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCUnified",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩
]

def batch037 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.ChargeCUniversal",5,22⟩,⟨"SeedCore.L5_DiracMaxwellTwoSpecies",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCUniversal",5,22⟩,⟨"SeedCore.V5.Charge.ChargeCMultiplicity",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCVacuum",5,22⟩,⟨"SeedCore.V5.Charge.ChargeCPartners",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCVacuum",5,22⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCVacuumLift",5,26⟩,⟨"SeedCore.V5.Charge.ChargeCBranchBound",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCVacuumLift",5,26⟩,⟨"SeedCore.V5.Charge.ChargeCMinimum",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCVariation",5,25⟩,⟨"SeedCore.V5.Charge.ChargeCEdgeEnergy",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCVariation",5,25⟩,⟨"SeedCore.V5.Charge.ChargeCResidual",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCVariation",5,25⟩,⟨"SeedCore.V5.Charge.ChargeCScalarSite",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCWeighted",5,28⟩,⟨"SeedCore.V5.Charge.ChargeCMoment",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCWeighted",5,28⟩,⟨"SeedCore.V5.Charge.ChargeCRegular",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCWeyl",5,12⟩,⟨"SeedCore.V5.Charge.ChargeCColour",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.ChargeCWilson",5,18⟩,⟨"SeedCore.V5.Charge.ChargeCSite",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniLocalMaps",5,25⟩,⟨"SeedCore.V5.Charge.UniRankSharp",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRank",5,23⟩,⟨"SeedCore.V5.Charge.UniRankSpin",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankCoefficients",5,34⟩,⟨"SeedCore.V5.Charge.ChargeCDataLift",5,33⟩,by decide,by decide⟩
]

def batch038 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.UniRankCoefficients",5,34⟩,⟨"SeedCore.V5.Charge.UniRankJet",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankCoefficients",5,34⟩,⟨"SeedCore.V5.Charge.UniRankResponse",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankDuo",5,52⟩,⟨"SeedCore.V5.Charge.ChargeCPartners",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankDuo",5,52⟩,⟨"SeedCore.V5.Charge.UniRankFailure",5,51⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankExtent",5,36⟩,⟨"SeedCore.V5.Charge.UniRankObservation",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankExtent",5,36⟩,⟨"SeedCore.V5.Witness.PullGridPeriod",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankFailure",5,51⟩,⟨"SeedCore.V5.Charge.UniRankMinimum",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankGauge",5,50⟩,⟨"SeedCore.V5.Charge.ChargeCPeriodic",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankGauge",5,50⟩,⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankJet",5,31⟩,⟨"SeedCore.V5.Sector.OnsetJet",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankJet",5,31⟩,⟨"SeedCore.V5.Unification.UniMaxwell",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankMagnetic",5,49⟩,⟨"SeedCore.V5.Charge.ChargeCGlobalExact",5,48⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankMagnetic",5,49⟩,⟨"SeedCore.V5.Charge.UniRankObservation",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankMinimum",5,50⟩,⟨"SeedCore.V5.Charge.UniRankMagnetic",5,49⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankObservation",5,35⟩,⟨"SeedCore.V5.Charge.UniRankCoefficients",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankOrbit",5,50⟩,⟨"SeedCore.V5.Charge.ChargeCArithmetic",5,39⟩,by decide,by decide⟩
]

def batch039 : List Edge := [
  ⟨⟨"SeedCore.V5.Charge.UniRankOrbit",5,50⟩,⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankOrbit",5,50⟩,⟨"SeedCore.V5.Unification.UniFlavour",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankOscillation",5,29⟩,⟨"SeedCore.V5.Charge.ChargeCLinkTest",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankResponse",5,30⟩,⟨"SeedCore.V5.Charge.UniRankOscillation",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankResponse",5,30⟩,⟨"SeedCore.V5.Charge.UniRankSamples",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankSamples",5,29⟩,⟨"SeedCore.V5.Charge.ChargeCLinkTest",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankSharp",5,24⟩,⟨"SeedCore.V5.Charge.UniRank",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRankSpin",5,22⟩,⟨"SeedCore.V5.Unification.UniFlavour",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRepresentation",5,53⟩,⟨"SeedCore.V5.Charge.ChargeCStateBound",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRepresentation",5,53⟩,⟨"SeedCore.V5.Charge.UniLocalMaps",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRepresentation",5,53⟩,⟨"SeedCore.V5.Charge.UniRankDuo",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRepresentation",5,53⟩,⟨"SeedCore.V5.Charge.UniRankExtent",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRepresentation",5,53⟩,⟨"SeedCore.V5.Charge.UniRankGauge",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Charge.UniRepresentation",5,53⟩,⟨"SeedCore.V5.Charge.UniRankOrbit",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkCharts",5,2⟩,⟨"SeedCore.V5.EYMH.B4BirkDerivatives",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkConstraints",5,3⟩,⟨"SeedCore.V5.EYMH.B4BirkDerivatives",5,1⟩,by decide,by decide⟩
]

def batch040 : List Edge := [
  ⟨⟨"SeedCore.V5.EYMH.B4BirkConstraints",5,3⟩,⟨"SeedCore.V5.EYMH.B4BirkEinstein",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkConverse",5,5⟩,⟨"SeedCore.V5.EYMH.B4BirkMass",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkCoordinates",5,5⟩,⟨"SeedCore.V5.EYMH.B4BirkCharts",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkCoordinates",5,5⟩,⟨"SeedCore.V5.EYMH.B4BirkForms",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkCurvature",5,1⟩,⟨"SeedCore.V5.EYMH.B4BirkMetric",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkDerivatives",5,1⟩,⟨"SeedCore.V5.EYMH.B4BirkMetric",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkDiagonal",5,8⟩,⟨"SeedCore.V5.EYMH.B4BirkTheorem",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkEinstein",5,2⟩,⟨"SeedCore.V5.EYMH.B4BirkCurvature",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkElectrovac",5,9⟩,⟨"SeedCore.V5.EYMH.B4BirkField",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkElectrovac",5,9⟩,⟨"SeedCore.V5.EYMH.B4BirkGeometric",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkExact",5,7⟩,⟨"SeedCore.V5.EYMH.B4BirkConverse",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkExact",5,7⟩,⟨"SeedCore.V5.EYMH.B4BirkNormal",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkExamples",5,9⟩,⟨"SeedCore.V5.EYMH.B4BirkDiagonal",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkExamples",5,9⟩,⟨"SeedCore.V5.EYMH.B4BirkExact",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkField",5,8⟩,⟨"SeedCore.V5.EYMH.B4BirkMaxwell",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkField",5,8⟩,⟨"SeedCore.V5.EYMH.B4BirkTheorem",5,7⟩,by decide,by decide⟩
]

def batch041 : List Edge := [
  ⟨⟨"SeedCore.V5.EYMH.B4BirkForms",5,4⟩,⟨"SeedCore.V5.EYMH.B4BirkConstraints",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkGeometric",5,4⟩,⟨"SeedCore.V5.EYMH.B4BirkConstraints",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkKilling",5,8⟩,⟨"SeedCore.V5.EYMH.B4BirkGeometric",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkKilling",5,8⟩,⟨"SeedCore.V5.EYMH.B4BirkTheorem",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkMass",5,4⟩,⟨"SeedCore.V5.EYMH.B4BirkConstraints",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkMaxwell",5,5⟩,⟨"SeedCore.V5.EYMH.B4BirkMass",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkMaxwell",5,5⟩,⟨"SeedCore.V5.EYMH.B4BirkStress",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkNormal",5,6⟩,⟨"SeedCore.V5.EYMH.B4BirkCoordinates",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkNormal",5,6⟩,⟨"SeedCore.V5.EYMH.B4BirkMass",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkOptics",5,23⟩,⟨"SeedCore.V5.EYMH.B4OpticalCharge",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkSeed",5,16⟩,⟨"SeedCore.L5_BPSIntegralAndRNAsymptotics",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkSeed",5,16⟩,⟨"SeedCore.V5.EYMH.B4BirkMass",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkStress",5,3⟩,⟨"SeedCore.V5.EYMH.B4BirkEinstein",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkTheorem",5,7⟩,⟨"SeedCore.V5.EYMH.B4BirkDerivatives",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4BirkTheorem",5,7⟩,⟨"SeedCore.V5.EYMH.B4BirkNormal",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4Dyon",5,21⟩,⟨"SeedCore.V5.EYMH.B4BirkElectrovac",5,9⟩,by decide,by decide⟩
]

def batch042 : List Edge := [
  ⟨⟨"SeedCore.V5.EYMH.B4Dyon",5,21⟩,⟨"SeedCore.V5.EYMH.B4ExteriorChart",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4Dyon",5,21⟩,⟨"SeedCore.V5.EYMH.B4MetricCoulomb",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYBFM",5,15⟩,⟨"SeedCore.L5_UnifiedEYMHPlebanski",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYBFM",5,15⟩,⟨"SeedCore.V5.EYMH.B4EYEuler",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYBPS",5,18⟩,⟨"SeedCore.L5_BPSIntegralAndRNAsymptotics",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYBPS",5,18⟩,⟨"SeedCore.V5.EYMH.B4EYProbe",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYBoundary",5,6⟩,⟨"SeedCore.V5.EYMH.B4EYParts",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYBoundary",5,6⟩,⟨"SeedCore.V5.EYMH.B4EYStationary",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYBridge",5,16⟩,⟨"SeedCore.V5.EYMH.B4EYBFM",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYBridge",5,16⟩,⟨"SeedCore.V5.EYMH.B4EYStationary",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYC1",5,1⟩,⟨"SeedCore.V5.EYMH.B4EYBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYCompact",5,6⟩,⟨"SeedCore.V5.EYMH.B4EYParts",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYCompact",5,6⟩,⟨"SeedCore.V5.EYMH.B4EYSmoothWeak",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYCompact",5,6⟩,⟨"SeedCore.V5.EYMH.B4EYStationary",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYComponents",5,4⟩,⟨"SeedCore.V5.EYMH.B4EYEuler",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYComponents",5,4⟩,⟨"SeedCore.V5.EYMH.B4EYVariation",5,3⟩,by decide,by decide⟩
]

def batch043 : List Edge := [
  ⟨⟨"SeedCore.V5.EYMH.B4EYConsequences",5,17⟩,⟨"SeedCore.V5.EYMH.B4EYBridge",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYConsequences",5,17⟩,⟨"SeedCore.V5.EYMH.B4EYCompact",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYConsequences",5,17⟩,⟨"SeedCore.V5.EYMH.B4EYSolved",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYContinuity",5,2⟩,⟨"SeedCore.V5.EYMH.B4EYJet",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYCounter",5,18⟩,⟨"SeedCore.V5.EYMH.B4EYProbe",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYCounter",5,18⟩,⟨"SeedCore.V5.EYMH.B4EYSolved",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYEuler",5,2⟩,⟨"SeedCore.V5.EYMH.B4EYJet",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYFlux",5,1⟩,⟨"SeedCore.V5.EYMH.B4EYBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYHessian",5,2⟩,⟨"SeedCore.V5.EYMH.B4EYJet",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYJet",5,1⟩,⟨"SeedCore.V5.EYMH.B4EYBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYMain",5,18⟩,⟨"SeedCore.V5.EYMH.B4EYBoundary",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYMain",5,18⟩,⟨"SeedCore.V5.EYMH.B4EYConsequences",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYMain",5,18⟩,⟨"SeedCore.V5.EYMH.B4EYHessian",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYMain",5,18⟩,⟨"SeedCore.V5.EYMH.B4EYProbe",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYMain",5,18⟩,⟨"SeedCore.V5.EYMH.B4EYStatic",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYOrigin",5,1⟩,⟨"SeedCore.V5.EYMH.B4EYBase",5,0⟩,by decide,by decide⟩
]

def batch044 : List Edge := [
  ⟨⟨"SeedCore.V5.EYMH.B4EYParts",5,5⟩,⟨"SeedCore.V5.EYMH.B4EYComponents",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYParts",5,5⟩,⟨"SeedCore.V5.EYMH.B4EYWeak",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYProbe",5,17⟩,⟨"SeedCore.V5.EYMH.B4EYBridge",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYProbe",5,17⟩,⟨"SeedCore.V5.EYMH.B4EYSplit",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYRN",5,17⟩,⟨"SeedCore.V5.EYMH.B4EYBridge",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYReduction",5,16⟩,⟨"SeedCore.V5.EYMH.B4EYBFM",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYReduction",5,16⟩,⟨"SeedCore.V5.EYMH.B4EYFlux",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYReduction",5,16⟩,⟨"SeedCore.V5.EYMH.B4EYSplit",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYSmoothTest",5,2⟩,⟨"SeedCore.V5.EYMH.B4EYWeak",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYSmoothWeak",5,3⟩,⟨"SeedCore.V5.EYMH.B4EYSmoothTest",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYSolved",5,16⟩,⟨"SeedCore.V5.EYMH.B4EYBFM",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYSolved",5,16⟩,⟨"SeedCore.V5.EYMH.B4EYFlux",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYSplit",5,4⟩,⟨"SeedCore.V5.EYMH.B4EYVariation",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYStatic",5,16⟩,⟨"SeedCore.V5.EYMH.B4EYBFM",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYStatic",5,16⟩,⟨"SeedCore.V5.EYMH.B4EYC1",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYStationary",5,5⟩,⟨"SeedCore.V5.EYMH.B4EYComponents",5,4⟩,by decide,by decide⟩
]

def batch045 : List Edge := [
  ⟨⟨"SeedCore.V5.EYMH.B4EYStationary",5,5⟩,⟨"SeedCore.V5.EYMH.B4EYWeak",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYVariation",5,3⟩,⟨"SeedCore.V5.EYMH.B4EYC1",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYVariation",5,3⟩,⟨"SeedCore.V5.EYMH.B4EYContinuity",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYVariation",5,3⟩,⟨"SeedCore.V5.EYMH.B4EYParametric",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYWeak",5,1⟩,⟨"SeedCore.V5.EYMH.B4EYBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4EYWeak",5,1⟩,⟨"SeedCore.V5.EYMH.B4EYFundamental",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4ExteriorChart",5,20⟩,⟨"SeedCore.V5.EYMH.B4ExteriorRegion",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4ExteriorRegion",5,19⟩,⟨"SeedCore.V5.EYMH.B4GlobalOptics",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4ExteriorRegion",5,19⟩,⟨"SeedCore.V5.EYMH.B4MetricSchwarzschild",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4GlobalOptics",5,18⟩,⟨"SeedCore.V5.EYMH.B4GlobalRadius",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4GlobalRadius",5,17⟩,⟨"SeedCore.V5.EYMH.B4MetricInverse",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricCoordinates",5,1⟩,⟨"SeedCore.V5.EYMH.B4MetricTensor",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricCoulomb",5,6⟩,⟨"SeedCore.V5.EYMH.B4MetricReduction",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricCovariance",5,4⟩,⟨"SeedCore.V5.EYMH.B4MetricPull",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricExterior",5,8⟩,⟨"SeedCore.V5.EYMH.B4MetricIsotropy",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricFlat",5,4⟩,⟨"SeedCore.V5.EYMH.B4MetricFlow",5,3⟩,by decide,by decide⟩
]

def batch046 : List Edge := [
  ⟨⟨"SeedCore.V5.EYMH.B4MetricFlow",5,3⟩,⟨"SeedCore.V5.EYMH.B4MetricMaxwell",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricFlow",5,3⟩,⟨"SeedCore.V5.EYMH.B4MetricRegularity",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricFrame",5,1⟩,⟨"SeedCore.V5.EYMH.B4MetricTensor",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricInverse",5,16⟩,⟨"SeedCore.V5.EYMH.B4MetricSeed",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricIsotropy",5,7⟩,⟨"SeedCore.V5.EYMH.B4MetricReparametrize",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricIsotropy",5,7⟩,⟨"SeedCore.V5.EYMH.B4MetricRigidity",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricJacobian",5,1⟩,⟨"SeedCore.V5.EYMH.B4MetricTensor",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricMaxwell",5,2⟩,⟨"SeedCore.V5.EYMH.B4MetricCoordinates",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricMedium",5,2⟩,⟨"SeedCore.V5.EYMH.B4MetricFrame",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricPull",5,3⟩,⟨"SeedCore.V5.EYMH.B4MetricMaxwell",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricPull",5,3⟩,⟨"SeedCore.V5.EYMH.B4MetricRadial",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricQuadrature",5,8⟩,⟨"SeedCore.V5.EYMH.B4MetricIsotropy",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricRadial",5,2⟩,⟨"SeedCore.V5.EYMH.B4MetricCoordinates",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricRadial",5,2⟩,⟨"SeedCore.V5.EYMH.B4MetricJacobian",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricReduction",5,5⟩,⟨"SeedCore.V5.EYMH.B4MetricFlat",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricReduction",5,5⟩,⟨"SeedCore.V5.EYMH.B4MetricMedium",5,2⟩,by decide,by decide⟩
]

def batch047 : List Edge := [
  ⟨⟨"SeedCore.V5.EYMH.B4MetricRegularity",5,2⟩,⟨"SeedCore.V5.EYMH.B4MetricCoordinates",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricRegularity",5,2⟩,⟨"SeedCore.V5.EYMH.B4MetricFrame",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricReparametrize",5,6⟩,⟨"SeedCore.V5.EYMH.B4MetricCovariance",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricReparametrize",5,6⟩,⟨"SeedCore.V5.EYMH.B4MetricReduction",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricRigidity",5,3⟩,⟨"SeedCore.V5.EYMH.B4MetricMedium",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricSampling",5,16⟩,⟨"SeedCore.L5_OpticalMaxwellLattice",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricSampling",5,16⟩,⟨"SeedCore.V5.EYMH.B4MetricSeed",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricSchwarzschild",5,16⟩,⟨"SeedCore.V5.EYMH.B4MetricExterior",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricSchwarzschild",5,16⟩,⟨"SeedCore.V5.EYMH.B4MetricSeed",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricSeed",5,15⟩,⟨"SeedCore.L5_UnifiedEYMHPlebanski",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4MetricSeed",5,15⟩,⟨"SeedCore.V5.EYMH.B4MetricQuadrature",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4OpticalCharge",5,22⟩,⟨"SeedCore.V5.EYMH.B4Dyon",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4StaticAction",5,20⟩,⟨"SeedCore.V5.EYMH.B4StaticScalar",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4StaticAction",5,20⟩,⟨"SeedCore.V5.EYMH.B4StaticTest",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4StaticCoordinate",5,18⟩,⟨"SeedCore.V5.EYMH.B4StaticJet",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4StaticFactor",5,18⟩,⟨"SeedCore.V5.EYMH.B4StaticJet",5,17⟩,by decide,by decide⟩
]

def batch048 : List Edge := [
  ⟨⟨"SeedCore.V5.EYMH.B4StaticJet",5,17⟩,⟨"SeedCore.V5.EYMH.B4BirkGeometric",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4StaticJet",5,17⟩,⟨"SeedCore.V5.EYMH.B4EYReduction",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4StaticScalar",5,19⟩,⟨"SeedCore.V5.EYMH.B4StaticCoordinate",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4StaticScalar",5,19⟩,⟨"SeedCore.V5.EYMH.B4StaticFactor",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4StaticTest",5,19⟩,⟨"SeedCore.V5.EYMH.B4EYMain",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.B4StaticTest",5,19⟩,⟨"SeedCore.V5.EYMH.B4StaticJet",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.EYMHBirkhoff_probe",5,24⟩,⟨"SeedCore.V5.EYMH.B4BirkExamples",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.EYMHBirkhoff_probe",5,24⟩,⟨"SeedCore.V5.EYMH.B4BirkKilling",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.EYMHBirkhoff_probe",5,24⟩,⟨"SeedCore.V5.EYMH.B4BirkOptics",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.EYMHBirkhoff_probe",5,24⟩,⟨"SeedCore.V5.EYMH.B4BirkSeed",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.EYMHBirkhoff_probe",5,24⟩,⟨"SeedCore.V5.EYMH.B4EYBPS",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.EYMHBirkhoff_probe",5,24⟩,⟨"SeedCore.V5.EYMH.B4EYCounter",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.EYMHBirkhoff_probe",5,24⟩,⟨"SeedCore.V5.EYMH.B4EYOrigin",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.EYMHBirkhoff_probe",5,24⟩,⟨"SeedCore.V5.EYMH.B4EYRN",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.EYMHBirkhoff_probe",5,24⟩,⟨"SeedCore.V5.EYMH.B4MetricSampling",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.EYMH.EYMHBirkhoff_probe",5,24⟩,⟨"SeedCore.V5.EYMH.B4StaticAction",5,20⟩,by decide,by decide⟩
]

def batch049 : List Edge := [
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBAcceleration",5,24⟩,⟨"SeedCore.V5.FaceFlux.FaceBDefect",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBAdjoint",5,21⟩,⟨"SeedCore.V5.FaceFlux.FaceBCurl",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBAxis",5,22⟩,⟨"SeedCore.V5.FaceFlux.FaceBAdjoint",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBAxisFlow",5,32⟩,⟨"SeedCore.V5.FaceFlux.FaceBGauss",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBAxisFlow",5,32⟩,⟨"SeedCore.V5.FaceFlux.FaceBReduction",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBAxisForces",5,30⟩,⟨"SeedCore.V5.FaceFlux.FaceBAxis",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBAxisForces",5,30⟩,⟨"SeedCore.V5.FaceFlux.FaceBLocal",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBAxisForces",5,30⟩,⟨"SeedCore.V5.YangMills.B1RestrictForces",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBAxisForces",5,30⟩,⟨"SeedCore.V5.YangMills.B1RestrictHiggs",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBAxisLaw",5,33⟩,⟨"SeedCore.V5.FaceFlux.FaceBAxisFlow",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBAxisLaw",5,33⟩,⟨"SeedCore.V5.FaceFlux.FaceBProjection",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBAxisLaw",5,33⟩,⟨"SeedCore.V5.YangMills.B1Gauss",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBCancellation",5,34⟩,⟨"SeedCore.V5.FaceFlux.FaceBStartup",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBCentre",5,24⟩,⟨"SeedCore.V5.FaceFlux.FaceBDefect",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBCentre",5,24⟩,⟨"SeedCore.V5.YangMills.B1YMTilt",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBCompatible",5,34⟩,⟨"SeedCore.V5.FaceFlux.FaceBFrames",5,32⟩,by decide,by decide⟩
]

def batch050 : List Edge := [
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBCompatible",5,34⟩,⟨"SeedCore.V5.FaceFlux.FaceBSmallAngle",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBCompatible",5,34⟩,⟨"SeedCore.V5.FaceFlux.FaceBStartup",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBCorrection",5,33⟩,⟨"SeedCore.V5.FaceFlux.FaceBCentre",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBCorrection",5,33⟩,⟨"SeedCore.V5.FaceFlux.FaceBLocal",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBCorrection",5,33⟩,⟨"SeedCore.V5.FaceFlux.FaceBSurjective",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBCorrection",5,33⟩,⟨"SeedCore.V5.FaceFlux.FaceBWitness",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBCurl",5,20⟩,⟨"SeedCore.V5.FaceFlux.FaceBTransport",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBCurvature",5,31⟩,⟨"SeedCore.V5.FaceFlux.FaceBAcceleration",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBCurvature",5,31⟩,⟨"SeedCore.V5.FaceFlux.FaceBGauss",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBCurvature",5,31⟩,⟨"SeedCore.V5.FaceFlux.FaceBLocal",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBDefect",5,23⟩,⟨"SeedCore.V5.FaceFlux.FaceBGauge",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBEnergy",5,29⟩,⟨"SeedCore.V5.FaceFlux.FaceBModel",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBFlow",5,30⟩,⟨"SeedCore.V5.FaceFlux.FaceBEnergy",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBFlow",5,30⟩,⟨"SeedCore.V5.FaceFlux.FaceBRegular",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBFrames",5,32⟩,⟨"SeedCore.V5.FaceFlux.FaceBCurvature",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBGauge",5,22⟩,⟨"SeedCore.V5.FaceFlux.FaceBAdjoint",5,21⟩,by decide,by decide⟩
]

def batch051 : List Edge := [
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBGauss",5,30⟩,⟨"SeedCore.V5.FaceFlux.FaceBEnergy",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBGauss",5,30⟩,⟨"SeedCore.V5.FaceFlux.FaceBWard",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBLarge",5,33⟩,⟨"SeedCore.V5.FaceFlux.FaceBAxisFlow",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBLarge",5,33⟩,⟨"SeedCore.V5.YangMills.B1RestrictNoGo",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBLocal",5,29⟩,⟨"SeedCore.V5.FaceFlux.FaceBModel",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBMaxwell",5,23⟩,⟨"SeedCore.V5.FaceFlux.FaceBAxis",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBMaxwell",5,23⟩,⟨"SeedCore.V5.YangMills.B1Windows",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBMaxwell",5,23⟩,⟨"SeedCore.V5.YangMills.B1YMPicard",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBModel",5,28⟩,⟨"SeedCore.V5.FaceFlux.FaceBGauge",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBModel",5,28⟩,⟨"SeedCore.V5.YangMills.B1ModifiedSymmetry",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBNoether",5,31⟩,⟨"SeedCore.V5.FaceFlux.FaceBGauss",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBProjection",5,32⟩,⟨"SeedCore.V5.FaceFlux.FaceBReduction",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBReduction",5,31⟩,⟨"SeedCore.V5.FaceFlux.FaceBAxisForces",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBReduction",5,31⟩,⟨"SeedCore.V5.FaceFlux.FaceBFlow",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBReduction",5,31⟩,⟨"SeedCore.V5.FaceFlux.FaceBMaxwell",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBReduction",5,31⟩,⟨"SeedCore.V5.YangMills.B1Comparison",5,16⟩,by decide,by decide⟩
]

def batch052 : List Edge := [
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBReduction",5,31⟩,⟨"SeedCore.V5.YangMills.B1RestrictVelocity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBRegular",5,22⟩,⟨"SeedCore.V5.FaceFlux.FaceBAdjoint",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBResult",5,36⟩,⟨"SeedCore.V5.FaceFlux.FaceBAxisLaw",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBResult",5,36⟩,⟨"SeedCore.V5.FaceFlux.FaceBCompatible",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBResult",5,36⟩,⟨"SeedCore.V5.FaceFlux.FaceBCorrection",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBResult",5,36⟩,⟨"SeedCore.V5.FaceFlux.FaceBLarge",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBResult",5,36⟩,⟨"SeedCore.V5.FaceFlux.FaceBStationary",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBSecond",5,31⟩,⟨"SeedCore.V5.FaceFlux.FaceBGauss",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBSecond",5,31⟩,⟨"SeedCore.V5.FaceFlux.FaceBRegular",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBSmallAngle",5,25⟩,⟨"SeedCore.V5.FaceFlux.FaceBAcceleration",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBSmallAngle",5,25⟩,⟨"SeedCore.V5.YangMills.B1YMTilt",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBStartup",5,33⟩,⟨"SeedCore.V5.FaceFlux.FaceBSecond",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBStartup",5,33⟩,⟨"SeedCore.V5.FaceFlux.FaceBWitness",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBStationary",5,35⟩,⟨"SeedCore.V5.FaceFlux.FaceBCancellation",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBStationary",5,35⟩,⟨"SeedCore.V5.FaceFlux.FaceBLocal",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBSurjective",5,18⟩,⟨"SeedCore.V5.YangMills.B1YMTilt",5,17⟩,by decide,by decide⟩
]

def batch053 : List Edge := [
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBTransport",5,19⟩,⟨"SeedCore.V5.YangMills.B1YMFlux",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBWard",5,24⟩,⟨"SeedCore.V5.FaceFlux.FaceBDefect",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBWitness",5,32⟩,⟨"SeedCore.V5.FaceFlux.FaceBFlow",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.FaceBWitness",5,32⟩,⟨"SeedCore.V5.FaceFlux.FaceBNoether",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBBalance",5,20⟩,⟨"SeedCore.V5.FaceFlux.JacBLink",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBBalance",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMHomogeneous",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBCandidate",5,20⟩,⟨"SeedCore.V5.FaceFlux.JacBJacobi",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBCounterterm",5,27⟩,⟨"SeedCore.V5.FaceFlux.JacBBalance",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBCounterterm",5,27⟩,⟨"SeedCore.V5.FaceFlux.JacBOrbit",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBCounterterm",5,27⟩,⟨"SeedCore.V5.FaceFlux.JacBSystem",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBFace",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMProbes",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBFace",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMVariation",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBFace",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMWilson",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBForce",5,22⟩,⟨"SeedCore.V5.FaceFlux.JacBFace",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBForce",5,22⟩,⟨"SeedCore.V5.YangMills.B1YMMomentumMap",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBJacobi",5,19⟩,⟨"SeedCore.V5.FaceFlux.JacBFace",5,16⟩,by decide,by decide⟩
]

def batch054 : List Edge := [
  ⟨⟨"SeedCore.V5.FaceFlux.JacBJacobi",5,19⟩,⟨"SeedCore.V5.FaceFlux.JacBLink",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBKinetic",5,20⟩,⟨"SeedCore.V5.FaceFlux.JacBJacobi",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBLink",5,18⟩,⟨"SeedCore.V5.YangMills.B1YMCanonical",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBLink",5,18⟩,⟨"SeedCore.V5.YangMills.B1YMTilt",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBModel",5,23⟩,⟨"SeedCore.V5.FaceFlux.JacBCandidate",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBModel",5,23⟩,⟨"SeedCore.V5.FaceFlux.JacBForce",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBModel",5,23⟩,⟨"SeedCore.V5.FaceFlux.JacBKinetic",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBOrbit",5,23⟩,⟨"SeedCore.V5.FaceFlux.JacBForce",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBOrbit",5,23⟩,⟨"SeedCore.V5.FaceFlux.JacBLink",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBSystem",5,26⟩,⟨"SeedCore.V5.FaceFlux.JacBForce",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.JacBSystem",5,26⟩,⟨"SeedCore.V5.YangMills.B1ModifiedHamilton",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.UniFaceGlobal",5,38⟩,⟨"SeedCore.V5.FaceFlux.UniFaceIdentity",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.UniFaceIdentity",5,37⟩,⟨"SeedCore.V5.FaceFlux.FaceBResult",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.UniFaceIdentity",5,37⟩,⟨"SeedCore.V5.FaceFlux.JacBCounterterm",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.FaceFlux.UniFaceIdentity",5,37⟩,⟨"SeedCore.V5.FaceFlux.JacBModel",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Action",5,8⟩,⟨"SeedCore.V5.Hydrogen.B6CoverLie",5,6⟩,by decide,by decide⟩
]

def batch055 : List Edge := [
  ⟨⟨"SeedCore.V5.Fock.B6Action",5,8⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertMatrix",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Action",5,8⟩,⟨"SeedCore.V5.Hydrogen.B6SpinKernel",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Action",5,8⟩,⟨"SeedCore.V5.Hydrogen.B6SpinLieBridge",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Action",5,8⟩,⟨"SeedCore.V5.Hydrogen.B6SpinStructure",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6AlmostEverywhere",5,28⟩,⟨"SeedCore.V5.Fock.B6MomentumBlock",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Approximation",5,19⟩,⟨"SeedCore.V5.Fock.B6Peak",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Blocks",5,23⟩,⟨"SeedCore.V5.Fock.B6SpinWave",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Character",5,8⟩,⟨"SeedCore.V5.Hydrogen.B6SpinStructure",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6CompactAction",5,11⟩,⟨"SeedCore.V5.Fock.B6Orbits",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6CompactAction",5,11⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertCompact",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6CompactCriterion",5,12⟩,⟨"SeedCore.V5.Fock.B6CompactAction",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Diagonal",5,24⟩,⟨"SeedCore.V5.Fock.B6Blocks",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Diagonal",5,24⟩,⟨"SeedCore.V5.Fock.B6IntegralOperator",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Diagonal",5,24⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertBasis",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockBounds",5,8⟩,⟨"SeedCore.V5.Fock.B6FockKernelMass",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockBridge",5,5⟩,⟨"SeedCore.V5.Fock.B6FockChange",5,4⟩,by decide,by decide⟩
]

def batch056 : List Edge := [
  ⟨⟨"SeedCore.V5.Fock.B6FockBridge",5,5⟩,⟨"SeedCore.V5.Fock.B6FockEquation",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockChange",5,4⟩,⟨"SeedCore.V5.Fock.B6FockCone",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockChange",5,4⟩,⟨"SeedCore.V5.Fock.B6FockSurface",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockCone",5,3⟩,⟨"SeedCore.V5.Fock.B6FockDerivative",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockContinuity",5,9⟩,⟨"SeedCore.V5.Fock.B6FockBounds",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockCoordinates",5,6⟩,⟨"SeedCore.V5.Fock.B6FockBridge",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockDerivative",5,2⟩,⟨"SeedCore.V5.Fock.B6FockGeometry",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockEquation",5,3⟩,⟨"SeedCore.V5.Fock.B6FockSurface",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockExtension",5,11⟩,⟨"SeedCore.V5.Fock.B6FockContinuity",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockExtension",5,11⟩,⟨"SeedCore.V5.Fock.B6FockMomentum",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockExtension",5,11⟩,⟨"SeedCore.V5.Fock.B6FockRegularity",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockGeometry",5,1⟩,⟨"SeedCore.L5_FockSphereAndMadelungBounds",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockKernelMass",5,7⟩,⟨"SeedCore.V5.Fock.B6FockPole",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockKernelMass",5,7⟩,⟨"SeedCore.V5.Fock.B6FockRadial",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockKernelMass",5,7⟩,⟨"SeedCore.V5.Fock.B6FockRotations",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockL2",5,9⟩,⟨"SeedCore.V5.Fock.B6FockBounds",5,8⟩,by decide,by decide⟩
]

def batch057 : List Edge := [
  ⟨⟨"SeedCore.V5.Fock.B6FockL2",5,9⟩,⟨"SeedCore.V5.Fock.B6FockMomentum",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockLevels",5,26⟩,⟨"SeedCore.V5.Fock.B6Quantization",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockLevels",5,26⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertEigen",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockModes",5,13⟩,⟨"SeedCore.V5.Fock.B6FockSolutions",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockMomentum",5,7⟩,⟨"SeedCore.V5.Fock.B6FockPole",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockMomentum",5,7⟩,⟨"SeedCore.V5.Fock.B6FockSymmetry",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockPole",5,6⟩,⟨"SeedCore.V5.Fock.B6FockBridge",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockRadial",5,3⟩,⟨"SeedCore.V5.Fock.B6FockSurface",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockRegularity",5,10⟩,⟨"SeedCore.V5.Fock.B6FockTail",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockRotations",5,3⟩,⟨"SeedCore.V5.Fock.B6FockSurface",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockSolutions",5,12⟩,⟨"SeedCore.V5.Fock.B6FockCoordinates",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockSolutions",5,12⟩,⟨"SeedCore.V5.Fock.B6FockExtension",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockSolutions",5,12⟩,⟨"SeedCore.V5.Fock.B6FockL2",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockSurface",5,2⟩,⟨"SeedCore.V5.Fock.B6FockGeometry",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockSymmetry",5,4⟩,⟨"SeedCore.V5.Fock.B6FockEquation",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6FockSymmetry",5,4⟩,⟨"SeedCore.V5.Fock.B6FockRotations",5,3⟩,by decide,by decide⟩
]

def batch058 : List Edge := [
  ⟨⟨"SeedCore.V5.Fock.B6FockTail",5,9⟩,⟨"SeedCore.V5.Fock.B6FockBounds",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6IntegralOperator",5,22⟩,⟨"SeedCore.V5.Fock.B6Total",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6IntegralSpectrum",5,26⟩,⟨"SeedCore.V5.Fock.B6SpectralTransfer",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6IntegralSpectrum",5,26⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertContinuous",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6MatrixMean",5,15⟩,⟨"SeedCore.V5.Fock.B6Character",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6MatrixMean",5,15⟩,⟨"SeedCore.V5.Fock.B6SphereFrame",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6MeanZero",5,16⟩,⟨"SeedCore.V5.Fock.B6MatrixMean",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6MomentumBlock",5,27⟩,⟨"SeedCore.V5.Fock.B6FockLevels",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Orbits",5,10⟩,⟨"SeedCore.V5.Fock.B6Strong",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Orthogonal",5,18⟩,⟨"SeedCore.V5.Fock.B6Zone",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Packets",5,19⟩,⟨"SeedCore.V5.Fock.B6Orthogonal",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Peak",5,18⟩,⟨"SeedCore.V5.Fock.B6Zone",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Quantization",5,25⟩,⟨"SeedCore.V5.Fock.B6Diagonal",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6SpectralTransfer",5,25⟩,⟨"SeedCore.V5.Fock.B6CompactCriterion",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6SpectralTransfer",5,25⟩,⟨"SeedCore.V5.Fock.B6Diagonal",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6SphereFrame",5,14⟩,⟨"SeedCore.V5.Fock.B6Action",5,8⟩,by decide,by decide⟩
]

def batch059 : List Edge := [
  ⟨⟨"SeedCore.V5.Fock.B6SphereFrame",5,14⟩,⟨"SeedCore.V5.Fock.B6FockModes",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6SpinWave",5,22⟩,⟨"SeedCore.V5.Fock.B6Total",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Strong",5,9⟩,⟨"SeedCore.V5.Fock.B6Action",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Strong",5,9⟩,⟨"SeedCore.V5.Fock.B6Weights",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Strong",5,9⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertBasis",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Total",5,21⟩,⟨"SeedCore.V5.Fock.B6Approximation",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Total",5,21⟩,⟨"SeedCore.V5.Fock.B6Zonal",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Weights",5,7⟩,⟨"SeedAlternatives",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Weights",5,7⟩,⟨"SeedCore.L0_SU2Characterization",0,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Weights",5,7⟩,⟨"SeedCore.V5.Hydrogen.B6CoverLie",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Weights",5,7⟩,⟨"SeedCore.V5.Hydrogen.B6SpinGroup",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Zonal",5,20⟩,⟨"SeedCore.V5.Fock.B6Packets",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Zonal",5,20⟩,⟨"SeedCore.V5.Fock.B6Peak",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Fock.B6Zone",5,17⟩,⟨"SeedCore.V5.Fock.B6MeanZero",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Approach",6,22⟩,⟨"SeedCore.V5.Green.B8CornerLimit",6,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Band",5,16⟩,⟨"SeedCore.V5.Green.B8GreenWeak",5,15⟩,by decide,by decide⟩
]

def batch060 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8Bias",5,18⟩,⟨"SeedCore.V5.Green.B8Operators",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8BinLap",5,16⟩,⟨"SeedCore.V5.Green.B8BinShift",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8BinShift",5,15⟩,⟨"SeedCore.V5.Green.B8SingleGrid",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Binning",5,13⟩,⟨"SeedCore.V5.Green.B8GreenKernel",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Binning",5,13⟩,⟨"SeedCore.V5.Green.B8PhysicalPotential",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8BoxConvergence",5,20⟩,⟨"SeedCore.V5.Green.B8FromLattice",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8BoxConvergence",5,20⟩,⟨"SeedCore.V5.Green.B8PeriodicTail",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8BoxConvergence",5,20⟩,⟨"SeedCore.V5.Green.B8PhysicalThreshold",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CellInversion",5,16⟩,⟨"SeedCore.V5.Green.B8Translations",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Centered",6,8⟩,⟨"SeedCore.V5.Green.B8Longitudinal",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Centered",6,8⟩,⟨"SeedCore.V5.Green.B8Reference",6,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Channels",6,15⟩,⟨"SeedCore.V5.Green.B8Dominated",6,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Channels",6,15⟩,⟨"SeedCore.V5.Green.B8Mult",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8ContinuousEnergy",6,18⟩,⟨"SeedCore.V5.Green.B8ExactDynamics",6,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CornerData",6,23⟩,⟨"SeedCore.V5.Green.B8CornerDynamics",6,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CornerData",6,23⟩,⟨"SeedCore.V5.Green.B8CriticalSamples",6,22⟩,by decide,by decide⟩
]

def batch061 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8CornerDynamics",6,21⟩,⟨"SeedCore.V5.Green.B8CornerWave",6,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CornerDynamics",6,21⟩,⟨"SeedCore.V5.Green.B8CriticalClock",6,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CornerEnergy",6,24⟩,⟨"SeedCore.V5.Green.B8CornerData",6,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CornerGain",6,24⟩,⟨"SeedCore.V5.Green.B8CornerDynamics",6,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CornerGain",6,24⟩,⟨"SeedCore.V5.Green.B8CornerScale",6,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CornerGrowth",6,25⟩,⟨"SeedCore.V5.Green.B8CornerEnergy",6,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CornerGrowth",6,25⟩,⟨"SeedCore.V5.Green.B8CornerGain",6,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CornerLimit",6,21⟩,⟨"SeedCore.V5.Green.B8CriticalClock",6,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CornerScale",6,23⟩,⟨"SeedCore.V5.Green.B8CriticalSamples",6,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CornerWave",6,11⟩,⟨"SeedCore.V5.Green.B8ModeBounds",6,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CourantCriterion",6,26⟩,⟨"SeedCore.V5.Green.B8CornerGrowth",6,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CourantRatio",6,23⟩,⟨"SeedCore.V5.Green.B8Approach",6,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CriticalClock",6,20⟩,⟨"SeedCore.V5.Green.B8Timed",6,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CriticalSamples",6,22⟩,⟨"SeedCore.V5.Green.B8CornerLimit",6,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8CriticalSamples",6,22⟩,⟨"SeedCore.V5.Green.B8Lacunary",6,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAffine",5,18⟩,⟨"SeedCore.V5.Green.B8DeltaTorusCells",5,17⟩,by decide,by decide⟩
]

def batch062 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaAffineDefect",5,71⟩,⟨"SeedCore.V5.Green.B8DeltaAffineStability",5,69⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAffineDefect",5,71⟩,⟨"SeedCore.V5.Green.B8DeltaTangentMean",5,70⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAffineGrid",5,19⟩,⟨"SeedCore.V5.Green.B8DeltaAffine",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAffineOscillation",5,76⟩,⟨"SeedCore.V5.Green.B8DeltaKernelOscillation",5,72⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAffineOscillation",5,76⟩,⟨"SeedCore.V5.Green.B8DeltaMomentLinfty",5,75⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAffineProfile",5,68⟩,⟨"SeedCore.V5.Green.B8DeltaAffineTile",5,67⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAffineStability",5,69⟩,⟨"SeedCore.V5.Green.B8DeltaAffineProfile",5,68⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAffineTile",5,67⟩,⟨"SeedCore.V5.Green.B8DeltaTileAverage",5,66⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAliasing",5,71⟩,⟨"SeedCore.V5.Green.B8DeltaMomentSolve",5,70⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAsymptotic",5,14⟩,⟨"SeedCore.V5.Green.B8DeltaPointwise",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAverages",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaCells",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAxisAverage",5,66⟩,⟨"SeedCore.V5.Green.B8DeltaTranslateCalculus",5,65⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAxisEnergy",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaEnergy",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAxisIdentity",5,67⟩,⟨"SeedCore.V5.Green.B8DeltaAxisAverage",5,66⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaAxisIdentity",5,67⟩,⟨"SeedCore.V5.Green.B8DeltaHessianEnergy",5,65⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaBarrier",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaBarrierAlgebra",5,1⟩,by decide,by decide⟩
]

def batch063 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaBarrier",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaStencil",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaBarrierAlgebra",5,1⟩,⟨"SeedCore.V5.Green.B8DeltaBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaBias",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaLocalError",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaBisector",5,28⟩,⟨"SeedCore.V5.Green.B8DeltaTorusCubic",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaBoxAverage",5,9⟩,⟨"SeedCore.V5.Green.B8DeltaBoxes",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaBoxAverage",5,9⟩,⟨"SeedCore.V5.Green.B8DeltaGrid",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaBoxes",5,8⟩,⟨"SeedCore.V5.Green.B8DeltaFlow",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaBoxes",5,8⟩,⟨"SeedCore.V5.Green.B8DeltaGlobal",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaBridge",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaLattice",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaBridge",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaWeak",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCells",5,2⟩,⟨"SeedCore.V5.Green.B8DeltaGrid",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCenteredCube",5,56⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedRate",5,55⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCenteredDistance",5,58⟩,⟨"SeedCore.V5.Green.B8DeltaCenteredKernel",5,57⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCenteredDistance",5,58⟩,⟨"SeedCore.V5.Green.B8DeltaCenteredTransport",5,57⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCenteredKernel",5,57⟩,⟨"SeedCore.V5.Green.B8DeltaCenteredCube",5,56⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCenteredTransport",5,57⟩,⟨"SeedCore.V5.Green.B8DeltaCenteredCube",5,56⟩,by decide,by decide⟩
]

def batch064 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaClassical",5,1⟩,⟨"SeedCore.V5.Green.B8DeltaBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaClassical",5,1⟩,⟨"SeedCore.V5.Green.B8DeltaParts",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCoarseShell",5,28⟩,⟨"SeedCore.V5.Green.B8DeltaSampleCompare",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCoarseShell",5,28⟩,⟨"SeedCore.V5.Green.B8DeltaShellScale",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCompactConvergence",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaDistribution",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCompactConvergence",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaGrid",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCompactCore",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaLocalSplit",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCompactCore",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaNewton",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCompactQuadrature",5,28⟩,⟨"SeedCore.V5.Green.B8DeltaQuadrature",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCompactQuadrature",5,28⟩,⟨"SeedCore.V5.Green.B8DeltaShellScale",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaComplex",5,13⟩,⟨"SeedCore.V5.Green.B8DeltaTestLimit",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaContinuumLimit",5,11⟩,⟨"SeedCore.V5.Green.B8DeltaOperator",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCoulomb",5,15⟩,⟨"SeedCore.V5.Green.B8DeltaAsymptotic",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaCoulomb",5,15⟩,⟨"SeedCore.V5.Green.B8DeltaEnergy",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaDecay",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaGrid",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaDecay",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaNewton",5,3⟩,by decide,by decide⟩
]

def batch065 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaDipoleCorrection",5,53⟩,⟨"SeedCore.V5.Green.B8DeltaDipoleVolume",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaDipoleVolume",5,52⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerQuartic",5,51⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaDipoleVolume",5,52⟩,⟨"SeedCore.V5.Green.B8DeltaRenormalized",5,49⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaDistribution",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaWeak",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaDistributionLimit",5,13⟩,⟨"SeedCore.V5.Green.B8DeltaCompactConvergence",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaDistributionLimit",5,13⟩,⟨"SeedCore.V5.Green.B8DeltaIntegrability",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaDistributionLimit",5,13⟩,⟨"SeedCore.V5.Green.B8DeltaTestLimit",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaEdgeTaylor",5,2⟩,⟨"SeedCore.V5.Green.B8DeltaTaylor",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectric",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaStencil",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectric",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaWeak",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricAtoms",5,59⟩,⟨"SeedCore.V5.Green.B8DeltaElectricDistribution",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricAtoms",5,59⟩,⟨"SeedCore.V5.Green.B8DeltaElectricSampleLimit",5,58⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricBand",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaEdgeTaylor",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricBand",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaElectric",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricBand",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaFreeStencil",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricBias",5,57⟩,⟨"SeedCore.V5.Green.B8DeltaElectricLimit",5,56⟩,by decide,by decide⟩
]

def batch066 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricBias",5,57⟩,⟨"SeedCore.V5.Green.B8DeltaElectricShift",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricBound",5,54⟩,⟨"SeedCore.V5.Green.B8DeltaElectricGeometry",5,53⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricCells",5,55⟩,⟨"SeedCore.V5.Green.B8DeltaElectricBound",5,54⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricCells",5,55⟩,⟨"SeedCore.V5.Green.B8DeltaElectricLp",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricDistribution",5,14⟩,⟨"SeedCore.V5.Green.B8DeltaDistributionLimit",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricDistribution",5,14⟩,⟨"SeedCore.V5.Green.B8DeltaElectricWeak",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricGeometry",5,53⟩,⟨"SeedCore.V5.Green.B8DeltaDipoleVolume",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricGeometry",5,53⟩,⟨"SeedCore.V5.Green.B8DeltaElectric",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricGeometry",5,53⟩,⟨"SeedCore.V5.Green.B8DeltaElectricImage",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricImage",5,52⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerInterior",5,48⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricImage",5,52⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerMonotone",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricImage",5,52⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerQuartic",5,51⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricInfinite",5,54⟩,⟨"SeedCore.V5.Green.B8DeltaElectricBand",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricInfinite",5,54⟩,⟨"SeedCore.V5.Green.B8DeltaElectricGeometry",5,53⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricInfinite",5,54⟩,⟨"SeedCore.V5.Green.B8DeltaElectricStep",5,51⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricLimit",5,56⟩,⟨"SeedCore.V5.Green.B8DeltaElectricBound",5,54⟩,by decide,by decide⟩
]

def batch067 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricLimit",5,56⟩,⟨"SeedCore.V5.Green.B8DeltaElectricVolume",5,55⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricLp",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaElectric",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricLp",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaLp",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricRate",5,58⟩,⟨"SeedCore.V5.Green.B8DeltaElectricStencil",5,57⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricSample",5,56⟩,⟨"SeedCore.V5.Green.B8DeltaElectricCells",5,55⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricSampleLimit",5,58⟩,⟨"SeedCore.V5.Green.B8DeltaElectricSample",5,56⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricSampleLimit",5,58⟩,⟨"SeedCore.V5.Green.B8DeltaElectricStrong",5,57⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricSampleLimit",5,58⟩,⟨"SeedCore.V5.Green.B8DeltaElectricWeak",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricShift",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaElectric",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricStencil",5,57⟩,⟨"SeedCore.V5.Green.B8DeltaEdgeTaylor",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricStencil",5,57⟩,⟨"SeedCore.V5.Green.B8DeltaElectricSample",5,56⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricStep",5,51⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerInterior",5,48⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricStep",5,51⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerMonotone",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricStrong",5,57⟩,⟨"SeedCore.V5.Green.B8DeltaElectricCells",5,55⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricStrong",5,57⟩,⟨"SeedCore.V5.Green.B8DeltaElectricLimit",5,56⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricStrong",5,57⟩,⟨"SeedCore.V5.Green.B8DeltaStrong",5,16⟩,by decide,by decide⟩
]

def batch068 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricVolume",5,55⟩,⟨"SeedCore.V5.Green.B8DeltaElectricInfinite",5,54⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaElectricWeak",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaElectric",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaEnergy",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaSymmetry",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaEnergySum",5,33⟩,⟨"SeedCore.V5.Green.B8DeltaLocalEnergy",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaErrorCoefficient",5,50⟩,⟨"SeedCore.V5.Green.B8DeltaErrorLimit",5,49⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaErrorDistinct",5,53⟩,⟨"SeedCore.V5.Green.B8DeltaPlacementIntegral",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaErrorExtrema",5,54⟩,⟨"SeedCore.V5.Green.B8DeltaErrorDistinct",5,53⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaErrorLimit",5,49⟩,⟨"SeedCore.V5.Green.B8DeltaErrorParity",5,48⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaErrorParity",5,48⟩,⟨"SeedCore.V5.Green.B8DeltaErrorScale",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaErrorScale",5,47⟩,⟨"SeedCore.V5.Green.B8DeltaInfiniteGreen",5,46⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaErrorScale",5,47⟩,⟨"SeedCore.V5.Green.B8DeltaSharpRate",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaErrorScale",5,47⟩,⟨"SeedCore.V5.Green.B8DeltaTorusExpand",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaErrorScale",5,47⟩,⟨"SeedCore.V5.Green.B8DeltaTorusScale",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaFixed",5,11⟩,⟨"SeedCore.V5.Green.B8DeltaOperator",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaFixed",5,11⟩,⟨"SeedCore.V5.Green.B8DeltaPeriod",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaFixed",5,11⟩,⟨"SeedCore.V5.Green.B8DeltaQuadrature",5,6⟩,by decide,by decide⟩
]

def batch069 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaFlow",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaLattice",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaFlux",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaSlices",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaFreeStencil",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaLocalSplit",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaFreeStencil",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaStencil",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGlobal",5,7⟩,⟨"SeedCore.V5.Green.B8DeltaFlux",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGlobalLimit",5,16⟩,⟨"SeedCore.V5.Green.B8DeltaCoulomb",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGlobalLimit",5,16⟩,⟨"SeedCore.V5.Green.B8DeltaNewtonLimit",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGlobalLimit",5,16⟩,⟨"SeedCore.V5.Green.B8DeltaRadialBound",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGradient",5,10⟩,⟨"SeedCore.V5.Green.B8DeltaInterior",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGradient",5,10⟩,⟨"SeedCore.V5.Green.B8DeltaLocal",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGradient",5,10⟩,⟨"SeedCore.V5.Green.B8DeltaTranslation",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGrid",5,1⟩,⟨"SeedCore.V5.Green.B8DeltaBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGridEnergy",5,7⟩,⟨"SeedCore.V5.Green.B8DeltaAxisEnergy",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGridEnergy",5,7⟩,⟨"SeedCore.V5.Green.B8DeltaGrid",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGridInverse",5,11⟩,⟨"SeedCore.V5.Green.B8DeltaGridEnergy",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGridInverse",5,11⟩,⟨"SeedCore.V5.Green.B8DeltaOperator",5,10⟩,by decide,by decide⟩
]

def batch070 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaGridLimit",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaBridge",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGridLimit",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaGrid",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGridPole",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaFreeStencil",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaGridPole",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaWeight",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaHessianDirection",5,68⟩,⟨"SeedCore.V5.Green.B8DeltaHessianEnergy",5,65⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaHessianDirection",5,68⟩,⟨"SeedCore.V5.Green.B8DeltaTranslateEstimate",5,67⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaHessianEnergy",5,65⟩,⟨"SeedCore.V5.Green.B8DeltaSmoothL2",5,64⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaInfiniteGreen",5,46⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerComparison",5,45⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaInfinitePositive",5,48⟩,⟨"SeedCore.V5.Green.B8DeltaInfiniteUnique",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaInfinitePositive",5,48⟩,⟨"SeedCore.V5.Green.B8DeltaInfiniteVolume",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaInfinitePositive",5,48⟩,⟨"SeedCore.V5.Green.B8DeltaNeighbor",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaInfiniteUnique",5,47⟩,⟨"SeedCore.V5.Green.B8DeltaInfiniteGreen",5,46⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaInfiniteVolume",5,47⟩,⟨"SeedCore.V5.Green.B8DeltaInfiniteGreen",5,46⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerComparison",5,45⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerMaximum",5,44⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerComparison",5,45⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerResidual",5,44⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerEven",5,50⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerLine",5,43⟩,by decide,by decide⟩
]

def batch071 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerEven",5,50⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerReflection",5,49⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerEven",5,50⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerSlope",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerGrid",5,42⟩,⟨"SeedCore.V5.Green.B8DeltaNodeCoulomb",5,41⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerHarmonic",5,50⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerReflection",5,49⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerHarmonic",5,50⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerSlope",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerInterior",5,48⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerSlope",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerLap",5,43⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerGrid",5,42⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerLine",5,43⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerGrid",5,42⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerMaximum",5,44⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerLap",5,43⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerMonotone",5,50⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerReflection",5,49⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerMonotone",5,50⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerSlope",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerQuartic",5,51⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerEven",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerQuartic",5,51⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerHarmonic",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerReflection",5,49⟩,⟨"SeedCore.V5.Green.B8DeltaInfinitePositive",5,48⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerResidual",5,44⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerLap",5,43⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerSlope",5,47⟩,⟨"SeedCore.V5.Green.B8DeltaInfiniteGreen",5,46⟩,by decide,by decide⟩
]

def batch072 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegerSlope",5,47⟩,⟨"SeedCore.V5.Green.B8DeltaLocalSlope",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaIntegrability",5,2⟩,⟨"SeedCore.V5.Green.B8DeltaMass",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaInterior",5,8⟩,⟨"SeedCore.V5.Green.B8DeltaBarrier",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaInterior",5,8⟩,⟨"SeedCore.V5.Green.B8DeltaGlobal",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaInterpolation",5,15⟩,⟨"SeedCore.V5.Green.B8DeltaAsymptotic",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaInterpolation",5,15⟩,⟨"SeedCore.V5.Green.B8DeltaRadialBound",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaJointEstimate",5,32⟩,⟨"SeedCore.V5.Green.B8DeltaVolumePair",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaKernelHolder",5,71⟩,⟨"SeedCore.V5.Green.B8DeltaResponseShift",5,70⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaKernelHolder",5,71⟩,⟨"SeedCore.V5.Green.B8DeltaSharpRate",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaKernelHolder",5,71⟩,⟨"SeedCore.V5.Green.B8DeltaShiftEnergy",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaKernelOscillation",5,72⟩,⟨"SeedCore.V5.Green.B8DeltaKernelHolder",5,71⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaKernelOscillation",5,72⟩,⟨"SeedCore.V5.Green.B8DeltaTorusThreshold",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLattice",5,3⟩,⟨"SeedCore.L5_CoulombAndGreen",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLocal",5,9⟩,⟨"SeedCore.V5.Green.B8DeltaBoxes",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLocal",5,9⟩,⟨"SeedCore.V5.Green.B8DeltaGrid",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLocalEnergy",5,32⟩,⟨"SeedCore.V5.Green.B8DeltaPointScale",5,31⟩,by decide,by decide⟩
]

def batch073 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaLocalError",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaGrid",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLocalError",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaIntegrability",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLocalError",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaWeak",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLocalForce",5,33⟩,⟨"SeedCore.V5.Green.B8DeltaLocalEnergy",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLocalOscillation",5,35⟩,⟨"SeedCore.V5.Green.B8DeltaLocalSlope",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLocalSlope",5,34⟩,⟨"SeedCore.V5.Green.B8DeltaEnergySum",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLocalSlope",5,34⟩,⟨"SeedCore.V5.Green.B8DeltaLocalForce",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLocalSplit",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaProduct",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLocalSplit",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaWeak",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLp",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaCells",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLp",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaIntegrability",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaLp",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaSquare",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMass",5,1⟩,⟨"SeedCore.V5.Green.B8DeltaBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMidpoint",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaCells",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMidpoint",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaTaylor",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaModelInterpolation",5,28⟩,⟨"SeedCore.V5.Green.B8DeltaGridPole",5,6⟩,by decide,by decide⟩
]

def batch074 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaModelInterpolation",5,28⟩,⟨"SeedCore.V5.Green.B8DeltaUnitRegular",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMomentAlias",5,73⟩,⟨"SeedCore.V5.Green.B8DeltaAliasing",5,71⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMomentAlias",5,73⟩,⟨"SeedCore.V5.Green.B8DeltaMomentOperator",5,72⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMomentFilter",5,71⟩,⟨"SeedCore.V5.Green.B8DeltaMomentSolve",5,70⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMomentFilter",5,71⟩,⟨"SeedCore.V5.Green.B8DeltaResponseShift",5,70⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMomentLinfty",5,75⟩,⟨"SeedCore.V5.Green.B8DeltaMomentUniform",5,74⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMomentMass",5,72⟩,⟨"SeedCore.V5.Green.B8DeltaMomentFilter",5,71⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMomentOperator",5,72⟩,⟨"SeedCore.V5.Green.B8DeltaAffineDefect",5,71⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMomentOperator",5,72⟩,⟨"SeedCore.V5.Green.B8DeltaMomentSolve",5,70⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMomentSharp",5,77⟩,⟨"SeedCore.V5.Green.B8DeltaAffineOscillation",5,76⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMomentSolve",5,70⟩,⟨"SeedCore.V5.Green.B8DeltaGridInverse",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMomentSolve",5,70⟩,⟨"SeedCore.V5.Green.B8DeltaTileShift",5,69⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMomentUniform",5,74⟩,⟨"SeedCore.V5.Green.B8DeltaKernelHolder",5,71⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMomentUniform",5,74⟩,⟨"SeedCore.V5.Green.B8DeltaMomentAlias",5,73⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaMomentWeight",5,73⟩,⟨"SeedCore.V5.Green.B8DeltaMomentMass",5,72⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaNeighbor",5,47⟩,⟨"SeedCore.V5.Green.B8DeltaInfiniteGreen",5,46⟩,by decide,by decide⟩
]

def batch075 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaNewton",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaWeak",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaNewtonLimit",5,13⟩,⟨"SeedCore.V5.Green.B8DeltaShift",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaNewtonLimit",5,13⟩,⟨"SeedCore.V5.Green.B8DeltaTestLimit",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaNodeCoulomb",5,41⟩,⟨"SeedCore.V5.Green.B8DeltaNodeRate",5,40⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaNodeCoulomb",5,41⟩,⟨"SeedCore.V5.Green.B8DeltaTorusExpansion",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaNodeRate",5,40⟩,⟨"SeedCore.V5.Green.B8DeltaNodeScale",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaNodeRate",5,40⟩,⟨"SeedCore.V5.Green.B8DeltaShellError",5,39⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaNodeScale",5,33⟩,⟨"SeedCore.V5.Green.B8DeltaPhysicalKernel",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaNormalizedOperator",5,63⟩,⟨"SeedCore.V5.Green.B8DeltaRawOperator",5,62⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaNormalizedOperator",5,63⟩,⟨"SeedCore.V5.Green.B8DeltaResponseMean",5,62⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaNormalizedOperator",5,63⟩,⟨"SeedCore.V5.Green.B8DeltaResponseProjection",5,62⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaOperator",5,10⟩,⟨"SeedCore.V5.Green.B8DeltaGridLimit",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaOperator",5,10⟩,⟨"SeedCore.V5.Green.B8DeltaLocal",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaOperator",5,10⟩,⟨"SeedCore.V5.Green.B8DeltaStencil",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaOscillation",5,11⟩,⟨"SeedCore.V5.Green.B8DeltaGradient",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriod",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaCells",5,2⟩,by decide,by decide⟩
]

def batch076 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriod",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaDecay",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodDual",5,60⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodL2",5,59⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodL2",5,59⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodTransport",5,58⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodL2",5,59⟩,⟨"SeedCore.V5.Green.B8DeltaTwoGridDual",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodMove",5,57⟩,⟨"SeedCore.V5.Green.B8DeltaCenteredCube",5,56⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodPartition",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaGridLimit",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodPartition",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaMidpoint",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodPartition",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaPeriod",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodResponse",5,60⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodL2",5,59⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodTransport",5,58⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodMove",5,57⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodic",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaStencil",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodic",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaSymmetry",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodicInverse",5,12⟩,⟨"SeedCore.V5.Green.B8DeltaFixed",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodicInverse",5,12⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodicMean",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodicMean",5,7⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodPartition",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodicMean",5,7⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodic",5,5⟩,by decide,by decide⟩
]

def batch077 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodicMean",5,7⟩,⟨"SeedCore.V5.Green.B8DeltaQuadrature",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodize",5,7⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodPartition",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPeriodize",5,7⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodic",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPhysicalError",5,35⟩,⟨"SeedCore.V5.Green.B8DeltaLocalSlope",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPhysicalError",5,35⟩,⟨"SeedCore.V5.Green.B8DeltaPhysicalKernel",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPhysicalKernel",5,32⟩,⟨"SeedCore.V5.Green.B8DeltaPointScale",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacedBound",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaWeight",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacedCell",5,51⟩,⟨"SeedCore.V5.Green.B8DeltaErrorCoefficient",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacedCell",5,51⟩,⟨"SeedCore.V5.Green.B8DeltaInfiniteVolume",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacedDistance",5,54⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedIntegral",5,53⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacedDistance",5,54⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedScale",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacedIntegral",5,53⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedBound",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacedIntegral",5,53⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedProfile",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacedProfile",5,52⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedCell",5,51⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacedRate",5,55⟩,⟨"SeedCore.V5.Green.B8DeltaErrorExtrema",5,54⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacedRate",5,55⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedDistance",5,54⟩,by decide,by decide⟩
]

def batch078 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacedScale",5,52⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedCell",5,51⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacement",5,51⟩,⟨"SeedCore.V5.Green.B8DeltaBisector",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacement",5,51⟩,⟨"SeedCore.V5.Green.B8DeltaErrorCoefficient",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacement",5,51⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerMonotone",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPlacementIntegral",5,52⟩,⟨"SeedCore.V5.Green.B8DeltaPlacement",5,51⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPointDefect",5,28⟩,⟨"SeedCore.V5.Green.B8DeltaGridPole",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPointDefect",5,28⟩,⟨"SeedCore.V5.Green.B8DeltaUnitRegular",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPointMean",5,30⟩,⟨"SeedCore.V5.Green.B8DeltaModelInterpolation",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPointMean",5,30⟩,⟨"SeedCore.V5.Green.B8DeltaPointRate",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPointRate",5,29⟩,⟨"SeedCore.V5.Green.B8DeltaPointDefect",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPointRate",5,29⟩,⟨"SeedCore.V5.Green.B8DeltaWeightedGreen",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPointScale",5,31⟩,⟨"SeedCore.V5.Green.B8DeltaPointMean",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPointwise",5,13⟩,⟨"SeedCore.V5.Green.B8DeltaAverages",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPointwise",5,13⟩,⟨"SeedCore.V5.Green.B8DeltaOscillation",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaPointwise",5,13⟩,⟨"SeedCore.V5.Green.B8DeltaTestLimit",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaProbeDefect",5,36⟩,⟨"SeedCore.V5.Green.B8DeltaLocalOscillation",5,35⟩,by decide,by decide⟩
]

def batch079 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaProbeLift",5,38⟩,⟨"SeedCore.V5.Green.B8DeltaProbePair",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaProbeMass",5,33⟩,⟨"SeedCore.V5.Green.B8DeltaCompactQuadrature",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaProbeMass",5,33⟩,⟨"SeedCore.V5.Green.B8DeltaLocalEnergy",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaProbePair",5,37⟩,⟨"SeedCore.V5.Green.B8DeltaProbeDefect",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaProbePair",5,37⟩,⟨"SeedCore.V5.Green.B8DeltaProbeMass",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaProduct",5,1⟩,⟨"SeedCore.V5.Green.B8DeltaBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaProduct",5,1⟩,⟨"SeedCore.V5.Green.B8DeltaParts",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaQuadrature",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaGridLimit",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaQuadrature",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaMidpoint",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaRadialBound",5,12⟩,⟨"SeedCore.V5.Green.B8DeltaBoxAverage",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaRadialBound",5,12⟩,⟨"SeedCore.V5.Green.B8DeltaOscillation",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaRate",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaWeak",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaRawOperator",5,62⟩,⟨"SeedCore.V5.Green.B8DeltaErrorExtrema",5,54⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaRawOperator",5,62⟩,⟨"SeedCore.V5.Green.B8DeltaTwoGridOperator",5,61⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaRenormalized",5,49⟩,⟨"SeedCore.V5.Green.B8DeltaInfinitePositive",5,48⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaRenormalizedLimit",5,50⟩,⟨"SeedCore.V5.Green.B8DeltaRenormalized",5,49⟩,by decide,by decide⟩
]

def batch080 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaResolution",5,21⟩,⟨"SeedCore.V5.Green.B8DeltaStrongLp",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaResolution",5,21⟩,⟨"SeedCore.V5.Green.B8DeltaTorusThreshold",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaResponseMean",5,62⟩,⟨"SeedCore.V5.Green.B8DeltaTwoGridOperator",5,61⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaResponseProjection",5,62⟩,⟨"SeedCore.V5.Green.B8DeltaTwoGridOperator",5,61⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaResponseShift",5,70⟩,⟨"SeedCore.V5.Green.B8DeltaAffineStability",5,69⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaResponseShift",5,70⟩,⟨"SeedCore.V5.Green.B8DeltaAxisIdentity",5,67⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSampleCompare",5,24⟩,⟨"SeedCore.V5.Green.B8DeltaTorusScale",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSampling",5,63⟩,⟨"SeedCore.V5.Green.B8DeltaGridPole",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSampling",5,63⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodDual",5,60⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSampling",5,63⟩,⟨"SeedCore.V5.Green.B8DeltaResponseProjection",5,62⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaScaleRecovery",5,49⟩,⟨"SeedCore.V5.Green.B8DeltaTwoGrid",5,48⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSecondOrder",5,17⟩,⟨"SeedCore.V5.Green.B8DeltaGlobalLimit",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSecondOrder",5,17⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodicInverse",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSharpLower",5,22⟩,⟨"SeedCore.V5.Green.B8DeltaResolution",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSharpRate",5,33⟩,⟨"SeedCore.V5.Green.B8DeltaSharpLower",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSharpRate",5,33⟩,⟨"SeedCore.V5.Green.B8DeltaSharpUpper",5,32⟩,by decide,by decide⟩
]

def batch081 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaSharpUpper",5,32⟩,⟨"SeedCore.V5.Green.B8DeltaPointScale",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSharpUpper",5,32⟩,⟨"SeedCore.V5.Green.B8DeltaResolution",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShellError",5,39⟩,⟨"SeedCore.V5.Green.B8DeltaPhysicalError",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShellError",5,39⟩,⟨"SeedCore.V5.Green.B8DeltaProbeLift",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShellError",5,39⟩,⟨"SeedCore.V5.Green.B8DeltaShellTranslate",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShellGap",5,29⟩,⟨"SeedCore.V5.Green.B8DeltaCoarseShell",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShellIntegral",5,25⟩,⟨"SeedCore.V5.Green.B8DeltaCompactCore",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShellIntegral",5,25⟩,⟨"SeedCore.V5.Green.B8DeltaSampleCompare",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShellProfile",5,32⟩,⟨"SeedCore.V5.Green.B8DeltaCompactQuadrature",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShellProfile",5,32⟩,⟨"SeedCore.V5.Green.B8DeltaPointScale",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShellScale",5,27⟩,⟨"SeedCore.V5.Green.B8DeltaTorusVolume",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShellTranslate",5,33⟩,⟨"SeedCore.V5.Green.B8DeltaPhysicalKernel",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShellTranslate",5,33⟩,⟨"SeedCore.V5.Green.B8DeltaShellProfile",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShellTranslate",5,33⟩,⟨"SeedCore.V5.Green.B8DeltaUniformRate",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShift",5,11⟩,⟨"SeedCore.V5.Green.B8DeltaOperator",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShift",5,11⟩,⟨"SeedCore.V5.Green.B8DeltaTranslation",5,8⟩,by decide,by decide⟩
]

def batch082 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaShiftEnergy",5,33⟩,⟨"SeedCore.V5.Green.B8DeltaModelInterpolation",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShiftEnergy",5,33⟩,⟨"SeedCore.V5.Green.B8DeltaPhysicalKernel",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaShiftEnergy",5,33⟩,⟨"SeedCore.V5.Green.B8DeltaWeight",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSlices",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaSymmetry",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSmoothL2",5,64⟩,⟨"SeedCore.V5.Green.B8DeltaResponseProjection",5,62⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSmoothL2",5,64⟩,⟨"SeedCore.V5.Green.B8DeltaTorusL2Unique",5,63⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSquare",5,2⟩,⟨"SeedCore.V5.Green.B8DeltaMass",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaStencil",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaGrid",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaStencil",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaLattice",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaStencil",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaTaylor",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaStrong",5,16⟩,⟨"SeedCore.V5.Green.B8DeltaInterpolation",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaStrongLp",5,17⟩,⟨"SeedCore.V5.Green.B8DeltaLp",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaStrongLp",5,17⟩,⟨"SeedCore.V5.Green.B8DeltaStrong",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaSymmetry",5,4⟩,⟨"SeedCore.V5.Green.B8DeltaLattice",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTangentBox",5,69⟩,⟨"SeedCore.V5.Green.B8DeltaAffineTile",5,67⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTangentBox",5,69⟩,⟨"SeedCore.V5.Green.B8DeltaHessianDirection",5,68⟩,by decide,by decide⟩
]

def batch083 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaTangentMean",5,70⟩,⟨"SeedCore.V5.Green.B8DeltaTangentBox",5,69⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTangentMean",5,70⟩,⟨"SeedCore.V5.Green.B8DeltaTileShift",5,69⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTaylor",5,1⟩,⟨"SeedCore.V5.Green.B8DeltaBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTensorTent",5,68⟩,⟨"SeedCore.V5.Green.B8DeltaAxisIdentity",5,67⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTensorTent",5,68⟩,⟨"SeedCore.V5.Green.B8DeltaTranslateEstimate",5,67⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTestLimit",5,12⟩,⟨"SeedCore.V5.Green.B8DeltaContinuumLimit",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTestLimit",5,12⟩,⟨"SeedCore.V5.Green.B8DeltaTruncation",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTileAverage",5,66⟩,⟨"SeedCore.V5.Green.B8DeltaTiles",5,65⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTileShift",5,69⟩,⟨"SeedCore.V5.Green.B8DeltaTensorTent",5,68⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTileShift",5,69⟩,⟨"SeedCore.V5.Green.B8DeltaTileAverage",5,66⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTiles",5,65⟩,⟨"SeedCore.V5.Green.B8DeltaGridEnergy",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTiles",5,65⟩,⟨"SeedCore.V5.Green.B8DeltaSmoothL2",5,64⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusAsymptotic",5,19⟩,⟨"SeedCore.V5.Green.B8DeltaTorusKernel",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusAsymptotic",5,19⟩,⟨"SeedCore.V5.Green.B8DeltaWindow",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusCells",5,17⟩,⟨"SeedCore.V5.Green.B8DeltaGlobalLimit",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusCells",5,17⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodicInverse",5,12⟩,by decide,by decide⟩
]

def batch084 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusComplex",5,21⟩,⟨"SeedCore.V5.Green.B8DeltaComplex",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusComplex",5,21⟩,⟨"SeedCore.V5.Green.B8DeltaTorusIdentity",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusCubic",5,27⟩,⟨"SeedCore.V5.Green.B8DeltaTorusVolume",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusExpand",5,22⟩,⟨"SeedCore.V5.Green.B8DeltaTorusPoisson",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusExpand",5,22⟩,⟨"SeedCore.V5.Green.B8DeltaTorusThreshold",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusExpansion",5,29⟩,⟨"SeedCore.V5.Green.B8DeltaTorusHessian",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusHessian",5,28⟩,⟨"SeedCore.V5.Green.B8DeltaTorusCubic",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusIdentity",5,20⟩,⟨"SeedCore.V5.Green.B8DeltaSecondOrder",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusIdentity",5,20⟩,⟨"SeedCore.V5.Green.B8DeltaTorusMesh",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusIdentity",5,20⟩,⟨"SeedCore.V5.Green.B8DeltaTorusStrong",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusKernel",5,18⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodize",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusKernel",5,18⟩,⟨"SeedCore.V5.Green.B8DeltaTorusCells",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusKernel",5,18⟩,⟨"SeedCore.V5.Green.B8DeltaTorusSample",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusL2",5,62⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodDual",5,60⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusL2",5,62⟩,⟨"SeedCore.V5.Green.B8DeltaTorusParts",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusL2",5,62⟩,⟨"SeedCore.V5.Green.B8DeltaTwoGridOperator",5,61⟩,by decide,by decide⟩
]

def batch085 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusL2Unique",5,63⟩,⟨"SeedCore.V5.Green.B8DeltaTorusL2",5,62⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusMesh",5,18⟩,⟨"SeedCore.V5.Green.B8DeltaTorusCells",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusMesh",5,18⟩,⟨"SeedCore.V5.Green.B8DeltaTorusSample",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusParts",5,19⟩,⟨"SeedCore.V5.Green.B8DeltaProduct",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusParts",5,19⟩,⟨"SeedCore.V5.Green.B8DeltaTorusMesh",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusPoisson",5,21⟩,⟨"SeedCore.V5.Green.B8DeltaTorusIdentity",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusRegular",5,25⟩,⟨"SeedCore.V5.Green.B8DeltaTorusRemainder",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusRemainder",5,24⟩,⟨"SeedCore.V5.Green.B8DeltaLocalSplit",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusRemainder",5,24⟩,⟨"SeedCore.V5.Green.B8DeltaTorusParts",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusRemainder",5,24⟩,⟨"SeedCore.V5.Green.B8DeltaTorusScale",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusSample",5,13⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodicInverse",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusScale",5,23⟩,⟨"SeedCore.V5.Green.B8DeltaTorusAsymptotic",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusScale",5,23⟩,⟨"SeedCore.V5.Green.B8DeltaTorusUnique",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusStrong",5,19⟩,⟨"SeedCore.V5.Green.B8DeltaLp",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusStrong",5,19⟩,⟨"SeedCore.V5.Green.B8DeltaTorusKernel",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusThreshold",5,20⟩,⟨"SeedCore.V5.Green.B8DeltaTorusAsymptotic",5,19⟩,by decide,by decide⟩
]

def batch086 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusThreshold",5,20⟩,⟨"SeedCore.V5.Green.B8DeltaTorusStrong",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusUnique",5,22⟩,⟨"SeedCore.V5.Green.B8DeltaTorusPoisson",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTorusVolume",5,26⟩,⟨"SeedCore.V5.Green.B8DeltaTorusRegular",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTranslateCalculus",5,65⟩,⟨"SeedCore.V5.Green.B8DeltaSmoothL2",5,64⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTranslateEstimate",5,67⟩,⟨"SeedCore.V5.Green.B8DeltaAxisAverage",5,66⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTranslation",5,8⟩,⟨"SeedCore.V5.Green.B8DeltaGlobal",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTranslation",5,8⟩,⟨"SeedCore.V5.Green.B8DeltaGrid",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTruncation",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaDecay",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTruncation",5,5⟩,⟨"SeedCore.V5.Green.B8DeltaProduct",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTwoCube",5,6⟩,⟨"SeedCore.V5.Green.B8DeltaEnergy",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTwoGrid",5,48⟩,⟨"SeedCore.V5.Green.B8DeltaInfiniteVolume",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTwoGridDual",5,52⟩,⟨"SeedCore.V5.Green.B8DeltaTwoGridLp",5,51⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTwoGridKernel",5,50⟩,⟨"SeedCore.V5.Green.B8DeltaAffineGrid",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTwoGridKernel",5,50⟩,⟨"SeedCore.V5.Green.B8DeltaScaleRecovery",5,49⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTwoGridLp",5,51⟩,⟨"SeedCore.V5.Green.B8DeltaTorusThreshold",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaTwoGridLp",5,51⟩,⟨"SeedCore.V5.Green.B8DeltaTwoGridKernel",5,50⟩,by decide,by decide⟩
]

def batch087 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8DeltaTwoGridOperator",5,61⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodResponse",5,60⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaUniformRate",5,30⟩,⟨"SeedCore.V5.Green.B8DeltaShellGap",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaUniformRate",5,30⟩,⟨"SeedCore.V5.Green.B8DeltaShellIntegral",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaUnitRegular",5,27⟩,⟨"SeedCore.V5.Green.B8DeltaFreeStencil",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaUnitRegular",5,27⟩,⟨"SeedCore.V5.Green.B8DeltaTorusVolume",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaVolumePair",5,31⟩,⟨"SeedCore.V5.Green.B8DeltaTorusExpand",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaVolumePair",5,31⟩,⟨"SeedCore.V5.Green.B8DeltaTorusExpansion",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaVolumePair",5,31⟩,⟨"SeedCore.V5.Green.B8DeltaUniformRate",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaWeak",5,2⟩,⟨"SeedCore.V5.Green.B8DeltaClassical",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaWeak",5,2⟩,⟨"SeedCore.V5.Green.B8DeltaMass",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaWeight",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaCells",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaWeight",5,3⟩,⟨"SeedCore.V5.Green.B8DeltaMass",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaWeightedGreen",5,28⟩,⟨"SeedCore.V5.Green.B8DeltaUnitRegular",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaWeightedGreen",5,28⟩,⟨"SeedCore.V5.Green.B8DeltaWeight",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8DeltaWindow",5,15⟩,⟨"SeedCore.V5.Green.B8DeltaAsymptotic",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Dominated",6,14⟩,⟨"SeedCore.V5.Green.B8Projected",6,13⟩,by decide,by decide⟩
]

def batch088 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8ExactDynamics",6,17⟩,⟨"SeedCore.V5.Green.B8StrongFields",6,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8ExactPotential",6,11⟩,⟨"SeedCore.V5.Green.B8FrequencyCost",6,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8ExactPotential",6,11⟩,⟨"SeedCore.V5.Green.B8ModeBounds",6,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8ExactPotential",6,11⟩,⟨"SeedCore.V5.Green.B8Trapezoid",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8FieldEnergy",6,7⟩,⟨"SeedCore.V5.Green.B8Transport",6,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8FixedPeriod",5,21⟩,⟨"SeedCore.V5.Green.B8BoxConvergence",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8FixedStep",5,20⟩,⟨"SeedCore.V5.Green.B8FromLattice",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8FourierRead",6,14⟩,⟨"SeedCore.V5.Green.B8Projected",6,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8FrequencyCost",6,8⟩,⟨"SeedCore.V5.Green.B8Sampling",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8FromLattice",5,19⟩,⟨"SeedCore.V5.Green.B8CellInversion",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8FromLattice",5,19⟩,⟨"SeedCore.V5.Green.B8SourcePairing",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8FromLattice",5,19⟩,⟨"SeedCore.V5.Green.B8StencilWeak",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenAlias",5,17⟩,⟨"SeedCore.V5.Green.B8GreenSeries",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenContinuum",5,12⟩,⟨"SeedCore.V5.Green.B8GreenL2",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenContinuum",5,12⟩,⟨"SeedCore.V5.Green.B8GreenUnique",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenCutoff",5,12⟩,⟨"SeedCore.V5.Green.B8GreenL2",5,11⟩,by decide,by decide⟩
]

def batch089 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8GreenCutoff",5,12⟩,⟨"SeedCore.V5.Green.B8GreenTail",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenDensity",5,13⟩,⟨"SeedCore.V5.Green.B8GreenCutoff",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenDispersion",5,9⟩,⟨"SeedCore.V5.Green.B8GreenEstimates",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenDispersion",5,9⟩,⟨"SeedCore.V5.Green.B8GreenKernel",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenFourier",5,7⟩,⟨"SeedCore.L5_CoulombAndGreen",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenFourier",5,7⟩,⟨"SeedCore.L5_TransverseMaxwellAndOpticsImpact",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenKernel",5,8⟩,⟨"SeedCore.V5.Green.B8GreenFourier",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenKernel",5,8⟩,⟨"SeedCore.V5.Green.B8GreenTorus",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenL2",5,11⟩,⟨"SeedCore.V5.Green.B8GreenRates",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenMean",5,8⟩,⟨"SeedCore.V5.Green.B8GreenTorus",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenPeriodic",5,14⟩,⟨"SeedCore.V5.Green.B8GreenDensity",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenRates",5,10⟩,⟨"SeedCore.V5.Green.B8GreenDispersion",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenRates",5,10⟩,⟨"SeedCore.V5.Green.B8GreenMean",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenSeries",5,16⟩,⟨"SeedCore.V5.Green.B8GreenWeak",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenSharp",5,13⟩,⟨"SeedCore.V5.Green.B8GreenContinuum",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenTail",5,11⟩,⟨"SeedCore.V5.Green.B8GreenRates",5,10⟩,by decide,by decide⟩
]

def batch090 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8GreenTorus",5,7⟩,⟨"SeedCore.L5_TransverseMaxwellAndOpticsImpact",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenTorusPDE",5,14⟩,⟨"SeedCore.V5.Green.B8GreenDensity",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenTorusPDE",5,14⟩,⟨"SeedCore.V5.Green.B8GreenUnique",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenUnique",5,9⟩,⟨"SeedCore.V5.Green.B8GreenMean",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenWeak",5,15⟩,⟨"SeedCore.V5.Green.B8GreenPeriodic",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenWeak",5,15⟩,⟨"SeedCore.V5.Green.B8GreenSharp",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GreenWeak",5,15⟩,⟨"SeedCore.V5.Green.B8GreenTorusPDE",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8GridTrace",5,18⟩,⟨"SeedCore.V5.Green.B8Operators",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8InterpolationCost",6,17⟩,⟨"SeedCore.V5.Green.B8StrongFields",6,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8InversionCriterion",5,22⟩,⟨"SeedCore.V5.Green.B8FixedPeriod",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8InversionCriterion",5,22⟩,⟨"SeedCore.V5.Green.B8FixedStep",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Lacunary",6,17⟩,⟨"SeedCore.V5.Green.B8StrongFields",6,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Longitudinal",6,7⟩,⟨"SeedCore.V5.Green.B8Transport",6,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8ModeBounds",6,10⟩,⟨"SeedCore.V5.Green.B8Potential",6,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8ModeBounds",6,10⟩,⟨"SeedCore.V5.Green.B8SpinEnergy",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8ModeOrder",6,11⟩,⟨"SeedCore.V5.Green.B8ModeBounds",6,10⟩,by decide,by decide⟩
]

def batch091 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8ModeOrder",6,11⟩,⟨"SeedCore.V5.Green.B8SamplingCost",6,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8ModeOrder",6,11⟩,⟨"SeedCore.V5.Green.B8StepError",6,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Mult",5,16⟩,⟨"SeedCore.V5.Green.B8GreenWeak",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Operators",5,17⟩,⟨"SeedCore.V5.Green.B8Band",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Operators",5,17⟩,⟨"SeedCore.V5.Green.B8GreenSeries",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Operators",5,17⟩,⟨"SeedCore.V5.Green.B8Mult",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8OriginCell",5,15⟩,⟨"SeedCore.V5.Green.B8SingleGrid",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Oscillator",6,7⟩,⟨"SeedCore.V5.Green.B8Transport",6,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8PeriodDistance",5,15⟩,⟨"SeedCore.V5.Green.B8SingleGrid",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8PeriodicTail",5,16⟩,⟨"SeedCore.V5.Green.B8PeriodDistance",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8PeriodicTail",5,16⟩,⟨"SeedCore.V5.Green.B8PotentialTail",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Periods",6,7⟩,⟨"SeedCore.V5.Green.B8Reference",6,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Periods",6,7⟩,⟨"SeedCore.V5.Green.B8Transport",6,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Physical",6,5⟩,⟨"SeedCore.L5_SharpCFLAndFermatRay",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Physical",6,5⟩,⟨"SeedCore.L6_LinearContinuum",6,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Physical",6,5⟩,⟨"SeedCore.L6_LinearGauss",6,4⟩,by decide,by decide⟩
]

def batch092 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8PhysicalBound",5,9⟩,⟨"SeedCore.V5.Green.B8PhysicalGreen",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8PhysicalGreen",5,8⟩,⟨"SeedCore.V5.Green.B8RiemannContinuum",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8PhysicalLimit",5,10⟩,⟨"SeedCore.V5.Green.B8PhysicalBound",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8PhysicalLimit",5,10⟩,⟨"SeedCore.V5.Green.B8PhysicalPower",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8PhysicalPotential",5,12⟩,⟨"SeedCore.V5.Green.B8PhysicalTestFunctions",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8PhysicalPower",5,9⟩,⟨"SeedCore.V5.Green.B8PhysicalGreen",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8PhysicalTestFunctions",5,11⟩,⟨"SeedCore.V5.Green.B8PhysicalLimit",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8PhysicalThreshold",5,11⟩,⟨"SeedCore.V5.Green.B8PhysicalLimit",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Potential",6,9⟩,⟨"SeedCore.V5.Green.B8UniformEnergy",6,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8PotentialOrder",6,12⟩,⟨"SeedCore.V5.Green.B8ExactPotential",6,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8PotentialOrder",6,12⟩,⟨"SeedCore.V5.Green.B8ModeOrder",6,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8PotentialTail",5,15⟩,⟨"SeedCore.V5.Green.B8SingleGrid",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Projected",6,13⟩,⟨"SeedCore.V5.Green.B8GreenCutoff",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Projected",6,13⟩,⟨"SeedCore.V5.Green.B8PotentialOrder",6,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RealData",6,14⟩,⟨"SeedCore.V5.Green.B8Projected",6,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Recovery",6,15⟩,⟨"SeedCore.V5.Green.B8FourierRead",6,14⟩,by decide,by decide⟩
]

def batch093 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8Recovery",6,15⟩,⟨"SeedCore.V5.Green.B8RealData",6,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Reference",6,6⟩,⟨"SeedCore.L6_LocalConsistency",6,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Reference",6,6⟩,⟨"SeedCore.L6_VariantB",6,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannAsymptotic",5,4⟩,⟨"SeedCore.V5.Green.B8RiemannHeat",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannContinuum",5,7⟩,⟨"SeedCore.V5.Green.B8RiemannAsymptotic",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannContinuum",5,7⟩,⟨"SeedCore.V5.Green.B8RiemannMaximum",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannContinuum",5,7⟩,⟨"SeedCore.V5.Green.B8RiemannPower",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannContinuum",5,7⟩,⟨"SeedCore.V5.Green.B8RiemannSeed",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannFourier",5,3⟩,⟨"SeedCore.V5.Green.B8RiemannLimit",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannFourier",5,3⟩,⟨"SeedCore.V5.Green.B8RiemannModes",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannHeat",5,3⟩,⟨"SeedCore.V5.Green.B8RiemannLimit",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannLimit",5,2⟩,⟨"SeedCore.V5.Green.B8RiemannSymbol",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannMaximum",5,6⟩,⟨"SeedCore.V5.Green.B8RiemannAsymptotic",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannMaximum",5,6⟩,⟨"SeedCore.V5.Green.B8RiemannShell",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannModes",5,2⟩,⟨"SeedCore.V5.Green.B8RiemannSymbol",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannPower",5,3⟩,⟨"SeedCore.V5.Green.B8RiemannLimit",5,2⟩,by decide,by decide⟩
]

def batch094 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8RiemannSeed",5,5⟩,⟨"SeedCore.L5_CoulombAndGreen",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannSeed",5,5⟩,⟨"SeedCore.V5.Green.B8RiemannTorus",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannShell",5,5⟩,⟨"SeedCore.V5.Green.B8RiemannTorus",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannSymbol",5,1⟩,⟨"SeedCore.V5.Green.B8RiemannCells",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8RiemannTorus",5,4⟩,⟨"SeedCore.V5.Green.B8RiemannFourier",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Sampling",6,7⟩,⟨"SeedCore.V5.Green.B8Transport",6,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8SamplingCost",6,9⟩,⟨"SeedCore.V5.Green.B8FrequencyCost",6,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Sharp",6,9⟩,⟨"SeedCore.V5.Green.B8Centered",6,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Sharp",6,9⟩,⟨"SeedCore.V5.Green.B8Periods",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Sharp",6,9⟩,⟨"SeedCore.V5.Green.B8Transverse",6,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8SingleGrid",5,14⟩,⟨"SeedCore.V5.Green.B8Binning",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Slow",6,18⟩,⟨"SeedCore.V5.Green.B8Lacunary",6,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8SourcePairing",5,17⟩,⟨"SeedCore.V5.Green.B8BinLap",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8SourcePairing",5,17⟩,⟨"SeedCore.V5.Green.B8TileLimit",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8SpinEnergy",6,7⟩,⟨"SeedCore.V5.Green.B8Transport",6,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8StencilPoint",5,16⟩,⟨"SeedCore.V5.Green.B8BinShift",5,15⟩,by decide,by decide⟩
]

def batch095 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8StencilPoint",5,16⟩,⟨"SeedCore.V5.Green.B8Translations",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8StencilUniform",5,17⟩,⟨"SeedCore.V5.Green.B8StencilPoint",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8StencilWeak",5,18⟩,⟨"SeedCore.V5.Green.B8StencilUniform",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8StepError",6,8⟩,⟨"SeedCore.V5.Green.B8FieldEnergy",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8StepError",6,8⟩,⟨"SeedCore.V5.Green.B8SpinEnergy",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8StepError",6,8⟩,⟨"SeedCore.V5.Green.B8UniformRate",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8StrongFields",6,16⟩,⟨"SeedCore.V5.Green.B8Channels",6,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8StrongFields",6,16⟩,⟨"SeedCore.V5.Green.B8Recovery",6,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8TemporalOrder",6,18⟩,⟨"SeedCore.V5.Green.B8InterpolationCost",6,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8TileLimit",5,16⟩,⟨"SeedCore.V5.Green.B8OriginCell",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Timed",6,19⟩,⟨"SeedCore.V5.Green.B8ContinuousEnergy",6,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Timed",6,19⟩,⟨"SeedCore.V5.Green.B8TemporalOrder",6,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Translations",5,15⟩,⟨"SeedCore.V5.Green.B8SingleGrid",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Transport",6,6⟩,⟨"SeedCore.L6_VariantB",6,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Transport",6,6⟩,⟨"SeedCore.V5.Green.B8Physical",6,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Transverse",6,8⟩,⟨"SeedCore.V5.Green.B8Longitudinal",6,7⟩,by decide,by decide⟩
]

def batch096 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.B8Transverse",6,8⟩,⟨"SeedCore.V5.Green.B8Oscillator",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Transverse",6,8⟩,⟨"SeedCore.V5.Green.B8Phase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8Trapezoid",6,7⟩,⟨"SeedCore.V5.Green.B8Transport",6,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8UniformEnergy",6,8⟩,⟨"SeedCore.V5.Green.B8FieldEnergy",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8UniformEnergy",6,8⟩,⟨"SeedCore.V5.Green.B8Sampling",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.B8UniformRate",6,7⟩,⟨"SeedCore.V5.Green.B8Transport",6,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8Bias",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8CourantCriterion",6,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8CourantRatio",6,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaBias",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaCenteredDistance",5,58⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaDipoleCorrection",5,53⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaElectricAtoms",5,59⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaElectricBias",5,57⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaElectricRate",5,58⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaJointEstimate",5,32⟩,by decide,by decide⟩
]

def batch097 : List Edge := [
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaMomentSharp",5,77⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaMomentWeight",5,73⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaNormalizedOperator",5,63⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaRate",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaRenormalizedLimit",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaSampling",5,63⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaTorusComplex",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8DeltaTwoCube",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8GreenAlias",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8GridTrace",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8InversionCriterion",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8Sharp",6,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,⟨"SeedCore.V5.Green.B8Slow",6,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6Cover",5,4⟩,⟨"SeedCore.V5.Hydrogen.B6CoverKernel",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6Cover",5,4⟩,⟨"SeedCore.V5.Hydrogen.B6CoverSurjective",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6CoverAction",5,2⟩,⟨"SeedCore.V5.Hydrogen.B6CoverCoordinates",5,1⟩,by decide,by decide⟩
]

def batch098 : List Edge := [
  ⟨⟨"SeedCore.V5.Hydrogen.B6CoverAction",5,2⟩,⟨"SeedCore.V5.Hydrogen.B6CoverQuaternion",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6CoverCoordinates",5,1⟩,⟨"SeedCore.V5.Hydrogen.B6CoverTypes",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6CoverExp",5,5⟩,⟨"SeedCore.L5_SO4Lie",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6CoverExp",5,5⟩,⟨"SeedCore.V5.Hydrogen.B6CoverQuaternion",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6CoverKernel",5,3⟩,⟨"SeedCore.V5.Hydrogen.B6CoverAction",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6CoverLie",5,6⟩,⟨"SeedCore.V5.Hydrogen.B6Cover",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6CoverLie",5,6⟩,⟨"SeedCore.V5.Hydrogen.B6CoverExp",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6CoverQuaternion",5,1⟩,⟨"SeedCore.V5.Hydrogen.B6CoverTypes",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6CoverSurjective",5,3⟩,⟨"SeedCore.V5.Hydrogen.B6CoverAction",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6HilbertBasis",5,5⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertCompact",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6HilbertBridge",5,7⟩,⟨"SeedCore.L5_HydrogenOperator",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6HilbertBridge",5,7⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertContinuous",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6HilbertCompact",5,4⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertOperator",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6HilbertContinuous",5,6⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertSpectrum",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6HilbertEigen",5,4⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertOperator",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6HilbertMatrix",5,6⟩,⟨"SeedCore.L5_CoulombCasimir",5,5⟩,by decide,by decide⟩
]

def batch099 : List Edge := [
  ⟨⟨"SeedCore.V5.Hydrogen.B6HilbertMatrix",5,6⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertUnitary",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6HilbertOperator",5,3⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertSpace",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6HilbertSpace",5,2⟩,⟨"SeedCore.L5_HydrogenLevels",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6HilbertSpectrum",5,5⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertCompact",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6HilbertSpectrum",5,5⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertEigen",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6HilbertUnitary",5,4⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertOperator",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinAngle",5,4⟩,⟨"SeedCore.V5.Hydrogen.B6SpinSUExp",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinCenter",5,5⟩,⟨"SeedCore.V5.Hydrogen.B6SpinKernel",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinCoherent",5,1⟩,⟨"SeedCore.L5_SO4Spin",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinExp",5,5⟩,⟨"SeedCore.L5_SO4Shell",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinExp",5,5⟩,⟨"SeedCore.V5.Hydrogen.B6SpinGroup",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinExp",5,5⟩,⟨"SeedCore.V5.Hydrogen.B6SpinIntegral",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinGroup",5,3⟩,⟨"SeedCore.L5_HydrogenLevels",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinGroup",5,3⟩,⟨"SeedCore.V5.Hydrogen.B6SpinPower",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinIntegral",5,4⟩,⟨"SeedCore.V5.Hydrogen.B6SpinFlow",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinIntegral",5,4⟩,⟨"SeedCore.V5.Hydrogen.B6SpinLadders",5,2⟩,by decide,by decide⟩
]

def batch100 : List Edge := [
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinIntegral",5,4⟩,⟨"SeedCore.V5.Hydrogen.B6SpinSUExp",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinKernel",5,4⟩,⟨"SeedCore.V5.Hydrogen.B6SpinGroup",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinLadders",5,2⟩,⟨"SeedCore.V5.Hydrogen.B6SpinCoherent",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinLieBridge",5,6⟩,⟨"SeedCore.L5_SO4Lie",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinLieBridge",5,6⟩,⟨"SeedCore.V5.Hydrogen.B6SpinExp",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinLog",5,6⟩,⟨"SeedCore.V5.Hydrogen.B6SpinAngle",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinLog",5,6⟩,⟨"SeedCore.V5.Hydrogen.B6SpinExp",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinPower",5,2⟩,⟨"SeedCore.V5.Hydrogen.B6SpinCoherent",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinSUExp",5,3⟩,⟨"SeedCore.V5.Hydrogen.B6SpinPower",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.B6SpinStructure",5,7⟩,⟨"SeedCore.V5.Hydrogen.B6SpinLog",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.HydrogenHilbertFock_probe",5,29⟩,⟨"SeedCore.V5.Fock.B6AlmostEverywhere",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.HydrogenHilbertFock_probe",5,29⟩,⟨"SeedCore.V5.Fock.B6IntegralSpectrum",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.HydrogenHilbertFock_probe",5,29⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertBridge",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Hydrogen.HydrogenHilbertFock_probe",5,29⟩,⟨"SeedCore.V5.Hydrogen.B6SpinCenter",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAAbstract",5,29⟩,⟨"SeedCore.V5.LiePotential.BchAClassification",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAAbstract",5,29⟩,⟨"SeedCore.V5.LiePotential.BchATransport",5,28⟩,by decide,by decide⟩
]

def batch101 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.BchAAction",5,23⟩,⟨"SeedCore.V5.LiePotential.BchAAngles",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAAction",5,23⟩,⟨"SeedCore.V5.LiePotential.BchAForm",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAAffine",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAReflection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAAffine",5,20⟩,⟨"SeedCore.V5.YangMills.B1RestrictVelocity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAAlternating",5,20⟩,⟨"SeedCore.V5.LiePotential.BchADiagonal",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAAngles",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAAxial",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAAngles",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictVelocity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAApprox",5,22⟩,⟨"SeedCore.V5.LiePotential.BchALimits",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAAxes",5,13⟩,⟨"SeedCore.V5.LiePotential.BchAExp",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAAxes",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictRigidity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAAxial",5,17⟩,⟨"SeedCore.V5.LiePotential.BchAAxes",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAAxial",5,17⟩,⟨"SeedCore.V5.LiePotential.BchAField",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAAxial",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictNoGo",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchABijection",5,22⟩,⟨"SeedCore.V5.LiePotential.BchACentral",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchABijection",5,22⟩,⟨"SeedCore.V5.LiePotential.BchARadial",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchABound",5,14⟩,⟨"SeedCore.V5.LiePotential.BchARigidity",5,13⟩,by decide,by decide⟩
]

def batch102 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.BchACanonical",5,27⟩,⟨"SeedCore.V5.LiePotential.BchAMoment",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchACentral",5,21⟩,⟨"SeedCore.V5.LiePotential.BchAConnectivity",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchACentral",5,21⟩,⟨"SeedCore.V5.LiePotential.BchADiscrete",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchACentral",5,21⟩,⟨"SeedCore.V5.LiePotential.BchAFlip",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchACharge",5,21⟩,⟨"SeedCore.V5.LiePotential.BchAGauss",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchACharge",5,21⟩,⟨"SeedCore.V5.LiePotential.BchAHamiltonian",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchACharge",5,21⟩,⟨"SeedCore.V5.LiePotential.BchAWard",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAChoice",5,19⟩,⟨"SeedCore.V5.LiePotential.BchAAngles",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAChoice",5,19⟩,⟨"SeedCore.V5.LiePotential.BchACompactAxis",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchACircle",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAAxes",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchACircle",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAPolar",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAClassification",5,23⟩,⟨"SeedCore.V5.LiePotential.BchABijection",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAClassification",5,23⟩,⟨"SeedCore.V5.LiePotential.BchAOffAxis",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAClosed",5,17⟩,⟨"SeedCore.V5.LiePotential.BchACut",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAClosed",5,17⟩,⟨"SeedCore.V5.LiePotential.BchAResonance",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchACompactAxis",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAAxial",5,17⟩,by decide,by decide⟩
]

def batch103 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.BchAConnectivity",5,17⟩,⟨"SeedCore.V5.LiePotential.BchACut",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAConnectivity",5,17⟩,⟨"SeedCore.V5.LiePotential.BchAField",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAContinuity",5,25⟩,⟨"SeedCore.V5.LiePotential.BchARecords",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAContinuity",5,25⟩,⟨"SeedCore.V5.YangMills.B1RestrictCompact",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchACut",5,16⟩,⟨"SeedCore.V5.LiePotential.BchAAxes",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchACut",5,16⟩,⟨"SeedCore.V5.LiePotential.BchAPrincipal",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchACut",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictCompact",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchACut",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMGauge",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchADiagonal",5,19⟩,⟨"SeedCore.V5.LiePotential.BchAClosed",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchADiagonal",5,19⟩,⟨"SeedCore.V5.LiePotential.BchALocal",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchADiagonal",5,19⟩,⟨"SeedCore.V5.LiePotential.BchAOffAxis",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchADiscrete",5,20⟩,⟨"SeedCore.V5.LiePotential.BchACircle",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchADiscrete",5,20⟩,⟨"SeedCore.V5.LiePotential.BchANoAction",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchADisplacement",5,19⟩,⟨"SeedCore.V5.LiePotential.BchACut",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchADisplacement",5,19⟩,⟨"SeedCore.V5.LiePotential.BchALower",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchADisplacement",5,19⟩,⟨"SeedCore.V5.LiePotential.BchAPauli",5,18⟩,by decide,by decide⟩
]

def batch104 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.BchAEdges",5,19⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAEdges",5,19⟩,⟨"SeedCore.V5.LiePotential.BchALower",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAExp",5,12⟩,⟨"SeedCore.V5.Hydrogen.B6CoverExp",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAExp",5,12⟩,⟨"SeedCore.V5.YangMills.B1YMColor",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAFibres",5,17⟩,⟨"SeedCore.L5_BargmannPhaseAndBlochFiber",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAFibres",5,17⟩,⟨"SeedCore.V5.LiePotential.BchAAxes",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAFibres",5,17⟩,⟨"SeedCore.V5.LiePotential.BchAField",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAField",5,16⟩,⟨"SeedCore.V5.LiePotential.BchAExp",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAField",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlux",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAField",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMGauge",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAFirstClass",5,27⟩,⟨"SeedCore.V5.LiePotential.BchAMoment",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAFlat",5,25⟩,⟨"SeedCore.V5.LiePotential.BchACompactAxis",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAFlat",5,25⟩,⟨"SeedCore.V5.LiePotential.BchASignedFlat",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAFlat",5,25⟩,⟨"SeedCore.V5.LiePotential.BchAStrict",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAFlip",5,18⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAFlip",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAPolar",5,17⟩,by decide,by decide⟩
]

def batch105 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.BchAFlip",5,18⟩,⟨"SeedCore.V5.LiePotential.BchASigns",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAForm",5,22⟩,⟨"SeedCore.V5.LiePotential.BchACharge",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAForm",5,22⟩,⟨"SeedCore.V5.YangMills.B1RestrictConservation",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAForm",5,22⟩,⟨"SeedCore.V5.YangMills.B1YMMomentumMap",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAGauss",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAAxial",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAGauss",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauge",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAGradient",5,21⟩,⟨"SeedCore.V5.LiePotential.BchAAlternating",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAGradient",5,21⟩,⟨"SeedCore.V5.LiePotential.BchAFlip",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAGradient",5,21⟩,⟨"SeedCore.V5.LiePotential.BchANoAction",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAGroup",5,25⟩,⟨"SeedCore.V5.LiePotential.BchAProbeSharp",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAGroup",5,25⟩,⟨"SeedCore.V5.LiePotential.BchAUnique",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAHamiltonian",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAAxial",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAHamiltonian",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAPlate",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAInfimum",5,26⟩,⟨"SeedCore.V5.LiePotential.BchAApprox",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAInfimum",5,26⟩,⟨"SeedCore.V5.LiePotential.BchAFlat",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAInfinitesimal",5,24⟩,⟨"SeedCore.V5.LiePotential.BchAAction",5,23⟩,by decide,by decide⟩
]

def batch106 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.BchAInfinitesimal",5,24⟩,⟨"SeedCore.V5.YangMills.B1YMProbes",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchALimits",5,21⟩,⟨"SeedCore.V5.LiePotential.BchAAlternating",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchALimits",5,21⟩,⟨"SeedCore.V5.LiePotential.BchASeparation",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchALocal",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAPlate",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchALocal",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAPrincipal",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchALower",5,18⟩,⟨"SeedCore.V5.LiePotential.BchABound",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchALower",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAPlate",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAMaximal",5,26⟩,⟨"SeedCore.V5.LiePotential.BchAGroup",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAMirror",5,19⟩,⟨"SeedCore.V5.LiePotential.BchAPauli",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAMirror",5,19⟩,⟨"SeedCore.V5.LiePotential.BchASigns",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAMoment",5,26⟩,⟨"SeedCore.V5.LiePotential.BchAProjection",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchANeutral",5,19⟩,⟨"SeedCore.V5.LiePotential.BchAHamiltonian",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchANeutral",5,19⟩,⟨"SeedCore.V5.YangMills.B1YMGauss",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchANeutral",5,19⟩,⟨"SeedCore.V5.YangMills.B1YMSpinData",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchANoAction",5,19⟩,⟨"SeedCore.V5.LiePotential.BchAFibres",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchANoAction",5,19⟩,⟨"SeedCore.V5.LiePotential.BchAScope",5,18⟩,by decide,by decide⟩
]

def batch107 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.BchANoAction",5,19⟩,⟨"SeedCore.V5.LiePotential.BchASpectral",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchANoAction",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictGaugeVelocity",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchANormalizer",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAAxial",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchANormalizer",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAConnectivity",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOffAxis",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAAxial",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOffAxis",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAPlate",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrbit",5,27⟩,⟨"SeedCore.V5.LiePotential.BchACompactAxis",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrbit",5,27⟩,⟨"SeedCore.V5.LiePotential.BchAMaximal",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrientation",5,19⟩,⟨"SeedCore.V5.LiePotential.BchANormalizer",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrientation",5,19⟩,⟨"SeedCore.V5.LiePotential.BchARigidity",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonal",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAEdges",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonal",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAPauli",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonalEdges",5,21⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonal",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonalGrid",5,23⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalSteps",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonalMatter",5,31⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalRange",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonalMatter",5,31⟩,⟨"SeedCore.V5.LiePotential.BchAWitness",5,28⟩,by decide,by decide⟩
]

def batch108 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonalPath",5,29⟩,⟨"SeedCore.V5.LiePotential.BchACircle",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonalPath",5,29⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalSharp",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonalRange",5,30⟩,⟨"SeedCore.V5.LiePotential.BchAFibres",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonalRange",5,30⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalPath",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonalSharp",5,28⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalTotal",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonalSharp",5,28⟩,⟨"SeedCore.V5.LiePotential.BchAUniform",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonalSteps",5,22⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalEdges",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonalTotal",5,24⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalGrid",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAOrthogonalTotal",5,24⟩,⟨"SeedCore.V5.LiePotential.BchAWalls",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAPauli",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAAxial",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAPauli",5,18⟩,⟨"SeedCore.V5.LiePotential.BchARadial",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAPlate",5,17⟩,⟨"SeedCore.V5.LiePotential.BchAAxes",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAPlate",5,17⟩,⟨"SeedCore.V5.LiePotential.BchAField",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAPlate",5,17⟩,⟨"SeedCore.V5.LiePotential.BchARigidity",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAPlate",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictCompact",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAPolar",5,17⟩,⟨"SeedCore.V5.LiePotential.BchAField",5,16⟩,by decide,by decide⟩
]

def batch109 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.BchAPolar",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictNoGo",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAPrincipal",5,13⟩,⟨"SeedCore.V5.LiePotential.BchAExp",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAProbeBounds",5,22⟩,⟨"SeedCore.V5.LiePotential.BchACentral",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAProbeBounds",5,22⟩,⟨"SeedCore.V5.LiePotential.BchAProbes",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAProbeLocal",5,23⟩,⟨"SeedCore.V5.LiePotential.BchALocal",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAProbeLocal",5,23⟩,⟨"SeedCore.V5.LiePotential.BchAProbeBounds",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAProbePath",5,25⟩,⟨"SeedCore.V5.LiePotential.BchAClosed",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAProbePath",5,25⟩,⟨"SeedCore.V5.LiePotential.BchAInfinitesimal",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAProbePath",5,25⟩,⟨"SeedCore.V5.LiePotential.BchAProbeLocal",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAProbeSharp",5,23⟩,⟨"SeedCore.V5.LiePotential.BchALocal",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAProbeSharp",5,23⟩,⟨"SeedCore.V5.LiePotential.BchAProbeBounds",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAProbeTangent",5,26⟩,⟨"SeedCore.V5.LiePotential.BchAProbePath",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAProbes",5,20⟩,⟨"SeedCore.V5.LiePotential.BchADisplacement",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAProbes",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAFlip",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAProbes",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAResonance",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAProbes",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAScope",5,18⟩,by decide,by decide⟩
]

def batch110 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.BchAProjection",5,25⟩,⟨"SeedCore.V5.LiePotential.BchAInfinitesimal",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchARadial",5,14⟩,⟨"SeedCore.V5.LiePotential.BchAAxes",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchARadial",5,14⟩,⟨"SeedCore.V5.LiePotential.BchASpectral",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchARebranch",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAClosed",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchARebranch",5,20⟩,⟨"SeedCore.V5.LiePotential.BchADisplacement",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchARecords",5,24⟩,⟨"SeedCore.V5.LiePotential.BchAAction",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchARecords",5,24⟩,⟨"SeedCore.V5.LiePotential.BchAChoice",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAReflection",5,19⟩,⟨"SeedCore.V5.LiePotential.BchANormalizer",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAReflection",5,19⟩,⟨"SeedCore.V5.LiePotential.BchAOffAxis",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAReflection",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictCut",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAResonance",5,14⟩,⟨"SeedCore.V5.LiePotential.BchAAxes",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAResonance",5,14⟩,⟨"SeedCore.V5.LiePotential.BchARigidity",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAResonance",5,14⟩,⟨"SeedCore.V5.LiePotential.BchASpectral",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAResults",5,32⟩,⟨"SeedCore.V5.LiePotential.BchAAbstract",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAResults",5,32⟩,⟨"SeedCore.V5.LiePotential.BchAAffine",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAResults",5,32⟩,⟨"SeedCore.V5.LiePotential.BchACanonical",5,27⟩,by decide,by decide⟩
]

def batch111 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.BchAResults",5,32⟩,⟨"SeedCore.V5.LiePotential.BchAContinuity",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAResults",5,32⟩,⟨"SeedCore.V5.LiePotential.BchAFirstClass",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAResults",5,32⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalMatter",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAResults",5,32⟩,⟨"SeedCore.V5.LiePotential.BchAProbeTangent",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAResults",5,32⟩,⟨"SeedCore.V5.LiePotential.BchASignedState",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAResults",5,32⟩,⟨"SeedCore.V5.LiePotential.BchASlope",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAResults",5,32⟩,⟨"SeedCore.V5.LiePotential.BchATorsion",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAResults",5,32⟩,⟨"SeedCore.V5.LiePotential.BchAWeyl",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchARigidity",5,13⟩,⟨"SeedCore.V5.LiePotential.BchAExp",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAScope",5,18⟩,⟨"SeedCore.V5.LiePotential.BchAPlate",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAScope",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictNoGo",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchASeparation",5,19⟩,⟨"SeedCore.V5.LiePotential.BchAClosed",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchASeparation",5,19⟩,⟨"SeedCore.V5.LiePotential.BchALower",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchASignBound",5,20⟩,⟨"SeedCore.V5.LiePotential.BchALower",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchASignBound",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAMirror",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchASignedFlat",5,23⟩,⟨"SeedCore.V5.LiePotential.BchACentral",5,21⟩,by decide,by decide⟩
]

def batch112 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.BchASignedFlat",5,23⟩,⟨"SeedCore.V5.LiePotential.BchAMirror",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchASignedFlat",5,23⟩,⟨"SeedCore.V5.LiePotential.BchASignBound",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchASignedFlat",5,23⟩,⟨"SeedCore.V5.LiePotential.BchATiles",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchASignedState",5,24⟩,⟨"SeedCore.V5.LiePotential.BchAAction",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchASignedState",5,24⟩,⟨"SeedCore.V5.LiePotential.BchAReflection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchASigns",5,17⟩,⟨"SeedCore.V5.LiePotential.BchACut",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchASlope",5,22⟩,⟨"SeedCore.V5.LiePotential.BchACharge",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchASlope",5,22⟩,⟨"SeedCore.V5.YangMills.B1RestrictWilson",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchASpectral",5,13⟩,⟨"SeedCore.V5.LiePotential.BchAExp",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAStrict",5,24⟩,⟨"SeedCore.V5.LiePotential.BchAClassification",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAStrict",5,24⟩,⟨"SeedCore.V5.LiePotential.BchAGradient",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAStrict",5,24⟩,⟨"SeedCore.V5.LiePotential.BchAHamiltonian",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchATiles",5,22⟩,⟨"SeedCore.V5.LiePotential.BchAGradient",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchATorsion",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAChoice",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchATorsion",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAConnectivity",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchATorsion",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAPlate",5,17⟩,by decide,by decide⟩
]

def batch113 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.BchATransport",5,28⟩,⟨"SeedCore.V5.LiePotential.BchAOrbit",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAUniform",5,27⟩,⟨"SeedCore.V5.LiePotential.BchAInfimum",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAUnique",5,24⟩,⟨"SeedCore.V5.LiePotential.BchABijection",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAUnique",5,24⟩,⟨"SeedCore.V5.LiePotential.BchAProbeLocal",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAUnique",5,24⟩,⟨"SeedCore.V5.LiePotential.BchARebranch",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAWalls",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAEdges",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAWard",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAAxial",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAWard",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMElectricForce",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAWard",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMHomogeneous",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAWard",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMProjection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAWeyl",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAOrientation",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAWeyl",5,20⟩,⟨"SeedCore.V5.LiePotential.BchAReflection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAWitness",5,28⟩,⟨"SeedCore.V5.LiePotential.BchANeutral",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAWitness",5,28⟩,⟨"SeedCore.V5.LiePotential.BchAUniform",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.BchAWitness",5,28⟩,⟨"SeedCore.V5.LiePotential.BchAWalls",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAAcceleration",5,28⟩,⟨"SeedCore.V5.LiePotential.LieAWitness",5,27⟩,by decide,by decide⟩
]

def batch114 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.LieAAxis",5,20⟩,⟨"SeedCore.V5.LiePotential.LieAEnergy",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAAxis",5,20⟩,⟨"SeedCore.V5.YangMills.B1RestrictHamilton",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAAxis",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMProjection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAAxisForces",5,21⟩,⟨"SeedCore.V5.LiePotential.LieAAxis",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAAxisForces",5,21⟩,⟨"SeedCore.V5.LiePotential.LieAForces",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAAxisForces",5,21⟩,⟨"SeedCore.V5.LiePotential.LieAProjection",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAAxisForces",5,21⟩,⟨"SeedCore.V5.YangMills.B1RestrictForces",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAAxisForces",5,21⟩,⟨"SeedCore.V5.YangMills.B1RestrictHiggs",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAAxisHamilton",5,25⟩,⟨"SeedCore.V5.LiePotential.LieAMoment",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieACurl",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlux",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieACurl",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMSpatial",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieADegenerate",5,28⟩,⟨"SeedCore.V5.LiePotential.LieAExtension",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieADegenerate",5,28⟩,⟨"SeedCore.V5.YangMills.B1RestrictDelay",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieADifferential",5,16⟩,⟨"SeedCore.V5.LiePotential.LieALinks",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAEdges",5,26⟩,⟨"SeedCore.V5.LiePotential.LieAGaugeLift",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAEdges",5,26⟩,⟨"SeedCore.V5.YangMills.B1RestrictMixed",5,16⟩,by decide,by decide⟩
]

def batch115 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.LieAEnergy",5,18⟩,⟨"SeedCore.V5.LiePotential.LieACurl",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAEnergy",5,18⟩,⟨"SeedCore.V5.LiePotential.LieALinks",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAEnergy",5,18⟩,⟨"SeedCore.V5.YangMills.B1YMHamiltonian",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAEnergy",5,18⟩,⟨"SeedCore.V5.YangMills.B1YMRegularity",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAExtension",5,27⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAExtension",5,27⟩,⟨"SeedCore.V5.LiePotential.LieAEdges",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAExtension",5,27⟩,⟨"SeedCore.V5.LiePotential.LieASymmetry",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAFixed",5,23⟩,⟨"SeedCore.V5.LiePotential.LieAAxis",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAFixed",5,23⟩,⟨"SeedCore.V5.LiePotential.LieASymmetry",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAFixed",5,23⟩,⟨"SeedCore.V5.YangMills.B1RestrictMixed",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAFlow",5,21⟩,⟨"SeedCore.V5.LiePotential.LieAGlobal",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAForceRank",5,23⟩,⟨"SeedCore.V5.LiePotential.LieARank",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAForceRank",5,23⟩,⟨"SeedCore.V5.LiePotential.LieAReduction",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAForces",5,19⟩,⟨"SeedCore.V5.LiePotential.LieADifferential",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAForces",5,19⟩,⟨"SeedCore.V5.LiePotential.LieAEnergy",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAForces",5,19⟩,⟨"SeedCore.V5.YangMills.B1YMComponents",5,18⟩,by decide,by decide⟩
]

def batch116 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.LieAFrame",5,19⟩,⟨"SeedCore.V5.LiePotential.LieARank",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAFrame",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictComponents",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAGaugeLift",5,25⟩,⟨"SeedCore.V5.LiePotential.LieAInvariant",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAGauss",5,23⟩,⟨"SeedCore.V5.LiePotential.LieAReduction",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAGauss",5,23⟩,⟨"SeedCore.V5.YangMills.B1RestrictWard",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAGaussLoss",5,29⟩,⟨"SeedCore.V5.LiePotential.LieADegenerate",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAGaussLoss",5,29⟩,⟨"SeedCore.V5.LiePotential.LieALayer",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAGaussLoss",5,29⟩,⟨"SeedCore.V5.LiePotential.LieASpinModes",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAGaussLoss",5,29⟩,⟨"SeedCore.V5.LiePotential.LieATwo",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAGlobal",5,20⟩,⟨"SeedCore.V5.LiePotential.LieAHamilton",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAGlobal",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMBounds",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAGrading",5,19⟩,⟨"SeedCore.V5.LiePotential.LieAEnergy",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAHamilton",5,19⟩,⟨"SeedCore.V5.LiePotential.LieAEnergy",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAInitial",5,25⟩,⟨"SeedCore.V5.LiePotential.LieAFixed",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAInitial",5,25⟩,⟨"SeedCore.V5.LiePotential.LieAInvariant",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAInvariant",5,24⟩,⟨"SeedCore.V5.LiePotential.LieAFlow",5,21⟩,by decide,by decide⟩
]

def batch117 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.LieAInvariant",5,24⟩,⟨"SeedCore.V5.LiePotential.LieAForceRank",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAInvariant",5,24⟩,⟨"SeedCore.V5.LiePotential.LieAGauss",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAInvariant",5,24⟩,⟨"SeedCore.V5.YangMills.B1RestrictOneFlow",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieALayer",5,24⟩,⟨"SeedCore.V5.LiePotential.LieAFixed",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieALayer",5,24⟩,⟨"SeedCore.V5.LiePotential.LieAParity",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieALayer",5,24⟩,⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieALinks",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictVelocity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieALinks",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMPicard",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieALinks",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMVariation",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAMoment",5,24⟩,⟨"SeedCore.V5.LiePotential.LieAGauss",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAMoment",5,24⟩,⟨"SeedCore.V5.LiePotential.LieAHamilton",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAMoment",5,24⟩,⟨"SeedCore.V5.YangMills.B1YMMomentumMap",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieANoether",5,22⟩,⟨"SeedCore.V5.LiePotential.LieAGlobal",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieANoether",5,22⟩,⟨"SeedCore.V5.LiePotential.LieAUniform",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieANoether",5,22⟩,⟨"SeedCore.V5.YangMills.B1YMMomentumMap",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAParity",5,20⟩,⟨"SeedCore.V5.LiePotential.LieAGrading",5,19⟩,by decide,by decide⟩
]

def batch118 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.LieAParity",5,20⟩,⟨"SeedCore.V5.YangMills.B1RestrictAxial",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAProjection",5,17⟩,⟨"SeedCore.V5.LiePotential.LieADifferential",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAProjection",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictRigidity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAPulse",5,29⟩,⟨"SeedCore.V5.LiePotential.LieAAcceleration",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieARadial",5,23⟩,⟨"SeedCore.V5.LiePotential.LieAReduction",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieARadialCriterion",5,26⟩,⟨"SeedCore.V5.LiePotential.LieAForceRank",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieARadialCriterion",5,26⟩,⟨"SeedCore.V5.LiePotential.LieARadialHamilton",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieARadialFlow",5,24⟩,⟨"SeedCore.V5.LiePotential.LieAFixed",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieARadialFlow",5,24⟩,⟨"SeedCore.V5.LiePotential.LieARadial",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieARadialGauge",5,27⟩,⟨"SeedCore.V5.LiePotential.LieAMoment",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieARadialGauge",5,27⟩,⟨"SeedCore.V5.LiePotential.LieARadialGlobal",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieARadialGauss",5,25⟩,⟨"SeedCore.V5.LiePotential.LieARadialFlow",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieARadialGauss",5,25⟩,⟨"SeedCore.V5.YangMills.B1RestrictWard",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieARadialGlobal",5,26⟩,⟨"SeedCore.V5.LiePotential.LieARadialGauss",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieARadialGlobal",5,26⟩,⟨"SeedCore.V5.LiePotential.LieARadialHamilton",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieARadialHamilton",5,25⟩,⟨"SeedCore.V5.LiePotential.LieARadialFlow",5,24⟩,by decide,by decide⟩
]

def batch119 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.LieARank",5,18⟩,⟨"SeedCore.V5.LiePotential.LieAProjection",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAReduction",5,22⟩,⟨"SeedCore.V5.LiePotential.LieAAxisForces",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieASeparation",5,25⟩,⟨"SeedCore.V5.LiePotential.LieAInvariant",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieASeparation",5,25⟩,⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieASeparation",5,25⟩,⟨"SeedCore.V5.YangMills.B1RestrictNoGo",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieASeparation",5,25⟩,⟨"SeedCore.V5.YangMills.B1RestrictWitness",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieASpinModes",5,21⟩,⟨"SeedCore.V5.LiePotential.LieAFrame",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieASpinModes",5,21⟩,⟨"SeedCore.V5.LiePotential.LieAParity",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAStagger",5,26⟩,⟨"SeedCore.V5.LiePotential.LieAInitial",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAStagger",5,26⟩,⟨"SeedCore.V5.LiePotential.LieAParity",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAStagger",5,26⟩,⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieASymmetry",5,22⟩,⟨"SeedCore.V5.LiePotential.LieAFlow",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieASymmetry",5,22⟩,⟨"SeedCore.V5.LiePotential.LieAGrading",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieASymmetry",5,22⟩,⟨"SeedCore.V5.LiePotential.LieAProjection",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieASymmetry",5,22⟩,⟨"SeedCore.V5.LiePotential.LieAUniform",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieATwo",5,26⟩,⟨"SeedCore.V5.LiePotential.LieAInitial",5,25⟩,by decide,by decide⟩
]

def batch120 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.LieAUniform",5,20⟩,⟨"SeedCore.V5.LiePotential.LieADifferential",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAUniform",5,20⟩,⟨"SeedCore.V5.LiePotential.LieAHamilton",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAUniform",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMGauge",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAWitness",5,27⟩,⟨"SeedCore.V5.LiePotential.LieALayer",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAWitness",5,27⟩,⟨"SeedCore.V5.LiePotential.LieATwo",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAWitness",5,27⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapEnergy",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAYukawa",5,27⟩,⟨"SeedCore.V5.LiePotential.LieALayer",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAYukawa",5,27⟩,⟨"SeedCore.V5.LiePotential.LieARadialGauss",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAYukawa",5,27⟩,⟨"SeedCore.V5.LiePotential.LieAStagger",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAYukawa",5,27⟩,⟨"SeedCore.V5.LiePotential.LieATwo",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.LieAYukawa",5,27⟩,⟨"SeedCore.V5.YangMills.B1RestrictBalanced",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.UniCoverBarrier",5,23⟩,⟨"SeedCore.V5.LiePotential.BchAPlate",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.UniCoverBarrier",5,23⟩,⟨"SeedCore.V5.LiePotential.UniCoverIdentity",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.UniCoverIdentity",5,22⟩,⟨"SeedCore.V5.LiePotential.BchACentral",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.UniCoverIdentity",5,22⟩,⟨"SeedCore.V5.LiePotential.BchANoAction",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.UniCoverIdentity",5,22⟩,⟨"SeedCore.V5.LiePotential.LieAFlow",5,21⟩,by decide,by decide⟩
]

def batch121 : List Edge := [
  ⟨⟨"SeedCore.V5.LiePotential.UniCoverSigned",5,31⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalRange",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.LiePotential.UniCoverSigned",5,31⟩,⟨"SeedCore.V5.LiePotential.UniCoverBarrier",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3Boundary",5,33⟩,⟨"SeedCore.V5.Monopole.B3C1",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3C1",5,32⟩,⟨"SeedCore.V5.Monopole.B3Quantized",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3C1",5,32⟩,⟨"SeedCore.V5.Monopole.B3Stability",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3Continuity",5,7⟩,⟨"SeedCore.V5.Monopole.B3IntManifold",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3Continuity",5,7⟩,⟨"SeedCore.V5.Monopole.B3IntRadius",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3Flux",5,30⟩,⟨"SeedCore.V5.Monopole.B3FluxKronecker",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3Flux",5,30⟩,⟨"SeedCore.V5.Monopole.B3FluxRateFamily",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3Flux",5,30⟩,⟨"SeedCore.V5.Monopole.B3FluxTail",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3Flux",5,30⟩,⟨"SeedCore.V5.Monopole.B3FluxTrace",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxAlgebra",5,22⟩,⟨"SeedCore.V5.Monopole.B3FluxBase",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxApprox",5,22⟩,⟨"SeedCore.V5.Monopole.B3FluxBase",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxBase",5,21⟩,⟨"SeedCore.L5_BPSMinimum3D",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxCOne",5,27⟩,⟨"SeedCore.V5.Monopole.B3FluxApprox",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxCOne",5,27⟩,⟨"SeedCore.V5.Monopole.B3FluxVolume",5,26⟩,by decide,by decide⟩
]

def batch122 : List Edge := [
  ⟨⟨"SeedCore.V5.Monopole.B3FluxCurl",5,23⟩,⟨"SeedCore.V5.Monopole.B3FluxCurrent",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxCurrent",5,22⟩,⟨"SeedCore.V5.Monopole.B3FluxBase",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxEnergy",5,25⟩,⟨"SeedCore.V5.Monopole.B3FluxCurrent",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxEnergy",5,25⟩,⟨"SeedCore.V5.Monopole.B3FluxFamily",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxExact",5,27⟩,⟨"SeedCore.V5.Monopole.B3FluxGeneral",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxExterior",5,28⟩,⟨"SeedCore.V5.Monopole.B3FluxCOne",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxExterior",5,28⟩,⟨"SeedCore.V5.Monopole.B3FluxExact",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxFamily",5,24⟩,⟨"SeedCore.V5.Monopole.B3FluxHedgehog",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxFinite",5,22⟩,⟨"SeedCore.V5.Monopole.B3FluxBase",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxGeneral",5,26⟩,⟨"SeedCore.V5.Monopole.B3FluxIdentity",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxGeneral",5,26⟩,⟨"SeedCore.V5.Monopole.B3FluxNormalize",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxHedgehog",5,23⟩,⟨"SeedCore.V5.Monopole.B3FluxAlgebra",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxHedgehog",5,23⟩,⟨"SeedCore.V5.Monopole.B3FluxFinite",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxHedgehog",5,23⟩,⟨"SeedCore.V5.Monopole.B3FluxSphere",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxIdentity",5,25⟩,⟨"SeedCore.V5.Monopole.B3FluxCurl",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxIdentity",5,25⟩,⟨"SeedCore.V5.Monopole.B3FluxMeasure",5,24⟩,by decide,by decide⟩
]

def batch123 : List Edge := [
  ⟨⟨"SeedCore.V5.Monopole.B3FluxIdentity",5,25⟩,⟨"SeedCore.V5.Monopole.B3FluxWeights",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxJacobian",5,23⟩,⟨"SeedCore.V5.Monopole.B3FluxSphere",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxKronecker",5,26⟩,⟨"SeedCore.V5.Monopole.B3FluxHedgehog",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxKronecker",5,26⟩,⟨"SeedCore.V5.Monopole.B3FluxIdentity",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxMeasure",5,24⟩,⟨"SeedCore.V5.Monopole.B3FluxJacobian",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxMonopole",5,27⟩,⟨"SeedCore.V5.Monopole.B3FluxEnergy",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxMonopole",5,27⟩,⟨"SeedCore.V5.Monopole.B3FluxGeneral",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxNormalize",5,24⟩,⟨"SeedCore.V5.Monopole.B3FluxCurrent",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxNormalize",5,24⟩,⟨"SeedCore.V5.Monopole.B3FluxSmooth",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxNormalize",5,24⟩,⟨"SeedCore.V5.Monopole.B3FluxWeights",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxRateFamily",5,28⟩,⟨"SeedCore.V5.Monopole.B3FluxMonopole",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxRateFamily",5,28⟩,⟨"SeedCore.V5.Monopole.B3FluxRates",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxRates",5,27⟩,⟨"SeedCore.V5.Monopole.B3FluxGeneral",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxSmooth",5,22⟩,⟨"SeedCore.V5.Monopole.B3FluxBase",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxSphere",5,22⟩,⟨"SeedCore.V5.Monopole.B3FluxBase",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxTail",5,27⟩,⟨"SeedCore.V5.Monopole.B3FluxGeneral",5,26⟩,by decide,by decide⟩
]

def batch124 : List Edge := [
  ⟨⟨"SeedCore.V5.Monopole.B3FluxTrace",5,29⟩,⟨"SeedCore.V5.Monopole.B3FluxExterior",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxVolume",5,26⟩,⟨"SeedCore.V5.Monopole.B3FluxIdentity",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3FluxWeights",5,23⟩,⟨"SeedCore.V5.Monopole.B3FluxAlgebra",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3HomBase",5,19⟩,⟨"SeedCore.L5_BPSHedgehog",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3HomCartesian",5,21⟩,⟨"SeedCore.L5_BPSConnection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3HomCartesian",5,21⟩,⟨"SeedCore.V5.Monopole.B3HomDeterminant",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3HomCartesian",5,21⟩,⟨"SeedCore.V5.Monopole.B3HomHedgehog",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3HomClosure",5,21⟩,⟨"SeedCore.V5.Monopole.B3HomDeterminant",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3HomCylinder",5,22⟩,⟨"SeedCore.V5.Monopole.B3HomClosure",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3HomCylinder",5,22⟩,⟨"SeedCore.V5.Monopole.B3HomIntegrals",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3HomDeterminant",5,20⟩,⟨"SeedCore.V5.Monopole.B3HomBase",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3HomHedgehog",5,20⟩,⟨"SeedCore.V5.Monopole.B3HomBase",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3HomHomotopy",5,23⟩,⟨"SeedCore.V5.Monopole.B3HomCylinder",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3HomHomotopy",5,23⟩,⟨"SeedCore.V5.Monopole.B3HomReparam",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3HomIntegrals",5,20⟩,⟨"SeedCore.V5.Monopole.B3HomBase",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3HomReparam",5,21⟩,⟨"SeedCore.V5.Monopole.B3HomHedgehog",5,20⟩,by decide,by decide⟩
]

def batch125 : List Edge := [
  ⟨⟨"SeedCore.V5.Monopole.B3IntAlgebra",5,1⟩,⟨"SeedCore.V5.Monopole.B3IntBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntDegree",5,5⟩,⟨"SeedCore.V5.Monopole.B3IntEdge",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntDegree",5,5⟩,⟨"SeedCore.V5.Monopole.B3IntGrid",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntDifferential",5,2⟩,⟨"SeedCore.V5.Monopole.B3IntAlgebra",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntEdge",5,4⟩,⟨"SeedCore.V5.Monopole.B3IntGreen",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntEdge",5,4⟩,⟨"SeedCore.V5.Monopole.B3IntPhase",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntGreen",5,3⟩,⟨"SeedCore.V5.Monopole.B3IntDifferential",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntGrid",5,1⟩,⟨"SeedCore.V5.Monopole.B3IntBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntManifold",5,6⟩,⟨"SeedCore.V5.Monopole.B3IntDegree",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntManifold",5,6⟩,⟨"SeedCore.V5.Monopole.B3IntSphere",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntNormalize",5,3⟩,⟨"SeedCore.V5.Monopole.B3IntDifferential",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntPhase",5,2⟩,⟨"SeedCore.V5.Monopole.B3IntAlgebra",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntRadius",5,6⟩,⟨"SeedCore.V5.Monopole.B3IntDegree",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntRadius",5,6⟩,⟨"SeedCore.V5.Monopole.B3IntNormalize",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntSphere",5,1⟩,⟨"SeedCore.V5.Monopole.B3IntBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3IntWinding",5,3⟩,⟨"SeedCore.V5.Monopole.B3IntDifferential",5,2⟩,by decide,by decide⟩
]

def batch126 : List Edge := [
  ⟨⟨"SeedCore.V5.Monopole.B3Quantized",5,31⟩,⟨"SeedCore.V5.Monopole.B3Flux",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3Quantized",5,31⟩,⟨"SeedCore.V5.Monopole.B3HomCartesian",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3Quantized",5,31⟩,⟨"SeedCore.V5.Monopole.B3IntManifold",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3Quantized",5,31⟩,⟨"SeedCore.V5.Monopole.B3IntRadius",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3Stability",5,22⟩,⟨"SeedCore.V5.Monopole.B3Continuity",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.B3Stability",5,22⟩,⟨"SeedCore.V5.Monopole.B3HomCartesian",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.BPSTopologicalDegree_probe",5,34⟩,⟨"SeedCore.V5.Monopole.B3Boundary",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.BPSTopologicalDegree_probe",5,34⟩,⟨"SeedCore.V5.Monopole.B3HomHomotopy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Monopole.BPSTopologicalDegree_probe",5,34⟩,⟨"SeedCore.V5.Monopole.B3IntWinding",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5Asymptote",5,21⟩,⟨"SeedCore.V5.Optics.B5Crossing",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5AxialBand",5,21⟩,⟨"SeedCore.V5.Optics.B5CFLBoundary",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5AxialBand",5,21⟩,⟨"SeedCore.V5.Optics.B5ShapiroBridge",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5Barrier",5,22⟩,⟨"SeedCore.V5.Optics.B5Asymptote",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5Barrier",5,22⟩,⟨"SeedCore.V5.Optics.B5RayBouguer",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendBranch",5,13⟩,⟨"SeedCore.L5_SharpCFLAndFermatRay",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendCriterion",5,19⟩,⟨"SeedCore.V5.Optics.B5BendSimpleOrbit",5,18⟩,by decide,by decide⟩
]

def batch127 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.B5BendCritical",5,19⟩,⟨"SeedCore.L5_BargmannCounterexampleAndOpticsLink",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendCritical",5,19⟩,⟨"SeedCore.V5.Optics.B5BendPPN",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendCritical",5,19⟩,⟨"SeedCore.V5.Optics.B5BendSchwarzschild",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendCritical",5,19⟩,⟨"SeedCore.V5.Optics.B5BendSimpleOrbit",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendEscape",5,16⟩,⟨"SeedCore.V5.Optics.B5BendExistence",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendEscape",5,16⟩,⟨"SeedCore.V5.Optics.B5BendTrap",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendExistence",5,15⟩,⟨"SeedCore.V5.Optics.B5BendRay",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendExterior",5,21⟩,⟨"SeedCore.V5.Optics.B5BendIncident",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendExterior",5,21⟩,⟨"SeedCore.V5.Optics.B5BendOrientation",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendGeometry",5,16⟩,⟨"SeedCore.V5.Optics.B5BendExistence",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendHierarchy",5,19⟩,⟨"SeedCore.V5.Optics.B5BendPPN",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendHierarchy",5,19⟩,⟨"SeedCore.V5.Optics.B5BendResults",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendHierarchy",5,19⟩,⟨"SeedCore.V5.Optics.B5BendSchwarzschild",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendHierarchy",5,19⟩,⟨"SeedCore.V5.Optics.B5BendWeak",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendIncident",5,17⟩,⟨"SeedCore.V5.Optics.B5BendGeometry",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendIncident",5,17⟩,⟨"SeedCore.V5.Optics.B5BendResults",5,16⟩,by decide,by decide⟩
]

def batch128 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.B5BendIncoming",5,18⟩,⟨"SeedCore.V5.Optics.B5BendIncident",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendJet",5,14⟩,⟨"SeedCore.V5.Optics.B5BendBranch",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendModels",5,15⟩,⟨"SeedCore.L5_UnifiedEYMHPlebanski",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendModels",5,15⟩,⟨"SeedCore.V5.Optics.B5BendJet",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendOrientation",5,20⟩,⟨"SeedCore.V5.Optics.B5BendCriterion",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendPPN",5,17⟩,⟨"SeedCore.V5.Optics.B5BendEscape",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendRay",5,14⟩,⟨"SeedCore.V5.Optics.B5BendBranch",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendResults",5,16⟩,⟨"SeedCore.V5.Optics.B5BendModels",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendResults",5,16⟩,⟨"SeedCore.V5.Optics.B5BendRay",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendSchwarzschild",5,17⟩,⟨"SeedCore.V5.Optics.B5BendEscape",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendSimple",5,16⟩,⟨"SeedCore.V5.Optics.B5BendExistence",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendSimpleOrbit",5,18⟩,⟨"SeedCore.V5.Optics.B5BendSimpleRay",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendSimpleRay",5,17⟩,⟨"SeedCore.V5.Optics.B5BendEscape",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendSimpleRay",5,17⟩,⟨"SeedCore.V5.Optics.B5BendSimple",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendStraight",5,20⟩,⟨"SeedCore.V5.Optics.B5BendHierarchy",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendStraight",5,20⟩,⟨"SeedCore.V5.Optics.B5BendSimpleOrbit",5,18⟩,by decide,by decide⟩
]

def batch129 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.B5BendTrap",5,15⟩,⟨"SeedCore.L5_UnifiedEYMHPlebanski",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendTrap",5,15⟩,⟨"SeedCore.V5.Optics.B5BendBranch",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendWeak",5,18⟩,⟨"SeedCore.V5.Optics.B5BendEscape",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5BendWeak",5,18⟩,⟨"SeedCore.V5.Optics.B5BendIncident",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLBoundary",5,20⟩,⟨"SeedCore.V5.Optics.B5CFLGrid",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLBoundary",5,20⟩,⟨"SeedCore.V5.Optics.B5CFLSharp",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLExact",5,22⟩,⟨"SeedCore.V5.Optics.B5CFLPower",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLExact",5,22⟩,⟨"SeedCore.V5.Optics.B5CFLScalar",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLFixed",5,21⟩,⟨"SeedCore.V5.Optics.B5CFLPhysical",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLGrid",5,16⟩,⟨"SeedCore.V5.Optics.B5CFLModes",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLGrid",5,16⟩,⟨"SeedCore.V5.Optics.B5CFLNorm",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLGrowth",5,18⟩,⟨"SeedCore.V5.Optics.B5CFLJordan",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLGrowth",5,18⟩,⟨"SeedCore.V5.Optics.B5CFLSpectrum",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLJordan",5,17⟩,⟨"SeedCore.V5.Optics.B5CFLNorm",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLJordan",5,17⟩,⟨"SeedCore.V5.Optics.B5CFLYee",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLModes",5,15⟩,⟨"SeedCore.V5.Optics.B5CFLWeights",5,14⟩,by decide,by decide⟩
]

def batch130 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.B5CFLMultiplicity",5,18⟩,⟨"SeedCore.V5.Optics.B5CFLJordan",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLNorm",5,15⟩,⟨"SeedCore.V5.Optics.B5CFLWeights",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLPhysical",5,20⟩,⟨"SeedCore.V5.Optics.B5CFLSharp",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLPhysical",5,20⟩,⟨"SeedCore.V5.Optics.B5CFLZero",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLPolarization",5,21⟩,⟨"SeedCore.V5.Optics.B5CFLBoundary",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLPolarization",5,21⟩,⟨"SeedCore.V5.Optics.B5CFLMultiplicity",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLPower",5,21⟩,⟨"SeedCore.V5.Optics.B5CFLPhysical",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLScalar",5,16⟩,⟨"SeedCore.V5.Optics.B5CFLMatrix",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLScalar",5,16⟩,⟨"SeedCore.V5.Optics.B5CFLNorm",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLSharp",5,19⟩,⟨"SeedCore.V5.Optics.B5CFLGrowth",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLSpectrum",5,17⟩,⟨"SeedCore.V5.Optics.B5CFLYee",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLTransfer",5,21⟩,⟨"SeedCore.V5.Optics.B5CFLBoundary",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLTransfer",5,21⟩,⟨"SeedCore.V5.Optics.B5CFLPhysical",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLWeights",5,14⟩,⟨"SeedCore.L5_CFLInstabilityAndNonlinearFermat",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLYee",5,16⟩,⟨"SeedCore.V5.Optics.B5CFLMatrix",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLYee",5,16⟩,⟨"SeedCore.V5.Optics.B5CFLModes",5,15⟩,by decide,by decide⟩
]

def batch131 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.B5CFLZero",5,17⟩,⟨"SeedCore.V5.Optics.B5CFLNorm",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5CFLZero",5,17⟩,⟨"SeedCore.V5.Optics.B5CFLYee",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5Crossing",5,20⟩,⟨"SeedCore.V5.Optics.B5Stationary",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5LinearNoise",5,21⟩,⟨"SeedCore.V5.Optics.B5CFLBoundary",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5LinearNoise",5,21⟩,⟨"SeedCore.V5.Optics.B5ShapiroBridge",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5Observed",5,23⟩,⟨"SeedCore.V5.Optics.B5Barrier",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5Outgoing",5,24⟩,⟨"SeedCore.V5.Optics.B5BendHierarchy",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5Outgoing",5,24⟩,⟨"SeedCore.V5.Optics.B5Observed",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayBarrier",5,2⟩,⟨"SeedCore.V5.Optics.B5RayGlobalODE",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayBouguer",5,5⟩,⟨"SeedCore.V5.Optics.B5RayInvariants",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayCenter",5,2⟩,⟨"SeedCore.V5.Optics.B5RayRadial",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayCentral",5,6⟩,⟨"SeedCore.V5.Optics.B5RayBouguer",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayContinuation",5,16⟩,⟨"SeedCore.V5.Optics.B5RayOnInterval",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayContinuation",5,16⟩,⟨"SeedCore.V5.Optics.B5RayOptical",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayDynamics",5,3⟩,⟨"SeedCore.V5.Optics.B5RayEuler",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayDynamics",5,3⟩,⟨"SeedCore.V5.Optics.B5RayLocalODE",5,0⟩,by decide,by decide⟩
]

def batch132 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.B5RayEuler",5,2⟩,⟨"SeedCore.V5.Optics.B5RayVariation",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayExterior",5,7⟩,⟨"SeedCore.V5.Optics.B5RayBarrier",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayExterior",5,7⟩,⟨"SeedCore.V5.Optics.B5RayBouguer",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayExterior",5,7⟩,⟨"SeedCore.V5.Optics.B5RayFermat",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayExterior",5,7⟩,⟨"SeedCore.V5.Optics.B5RaySingular",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayFermat",5,6⟩,⟨"SeedCore.V5.Optics.B5RayIVP",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayGlobalODE",5,1⟩,⟨"SeedCore.V5.Optics.B5RayLocalODE",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayHessian",5,2⟩,⟨"SeedCore.V5.Optics.B5RayRadial",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayIVP",5,5⟩,⟨"SeedCore.V5.Optics.B5RayGlobalODE",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayIVP",5,5⟩,⟨"SeedCore.V5.Optics.B5RayInvariants",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayInvariants",5,4⟩,⟨"SeedCore.V5.Optics.B5RayDynamics",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayInvariants",5,4⟩,⟨"SeedCore.V5.Optics.B5RayRadial",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayInverse",5,5⟩,⟨"SeedCore.V5.Optics.B5RayInvariants",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayMinimum",5,3⟩,⟨"SeedCore.V5.Optics.B5RayEuler",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayOnInterval",5,7⟩,⟨"SeedCore.V5.Optics.B5RayFermat",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayOnInterval",5,7⟩,⟨"SeedCore.V5.Optics.B5RaySingular",5,4⟩,by decide,by decide⟩
]

def batch133 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.B5RayOptical",5,15⟩,⟨"SeedCore.V5.Optics.B5RayExterior",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayOptical",5,15⟩,⟨"SeedCore.V5.Optics.B5RayOpticalProfile",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayOptical",5,15⟩,⟨"SeedCore.V5.Optics.B5RaySeed",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayOpticalProfile",5,14⟩,⟨"SeedCore.L5_CFLInstabilityAndNonlinearFermat",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayPlanarity",5,5⟩,⟨"SeedCore.V5.Optics.B5RaySingular",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayPunctured",5,14⟩,⟨"SeedCore.V5.Optics.B5RayCentral",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayPunctured",5,14⟩,⟨"SeedCore.V5.Optics.B5RayExterior",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayPunctured",5,14⟩,⟨"SeedCore.V5.Optics.B5RaySeed",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayRadial",5,1⟩,⟨"SeedCore.V5.Optics.B5RayCalculus",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayRegular",5,7⟩,⟨"SeedCore.V5.Optics.B5RayCenter",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayRegular",5,7⟩,⟨"SeedCore.V5.Optics.B5RayFermat",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayRegular",5,7⟩,⟨"SeedCore.V5.Optics.B5RayHessian",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayReparam",5,3⟩,⟨"SeedCore.V5.Optics.B5RayArcLength",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayReparam",5,3⟩,⟨"SeedCore.V5.Optics.B5RayEuler",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RaySeed",5,13⟩,⟨"SeedCore.L5_SharpCFLAndFermatRay",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RaySeed",5,13⟩,⟨"SeedCore.V5.Optics.B5RayIVP",5,5⟩,by decide,by decide⟩
]

def batch134 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.B5RaySeed",5,13⟩,⟨"SeedCore.V5.Optics.B5RayPlane",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RaySingular",5,4⟩,⟨"SeedCore.V5.Optics.B5RayDynamics",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RaySingular",5,4⟩,⟨"SeedCore.V5.Optics.B5RayRadial",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayVariation",5,1⟩,⟨"SeedCore.V5.Optics.B5RayCalculus",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5RayVariation",5,1⟩,⟨"SeedCore.V5.Optics.B5RayDuBois",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroAxis",5,6⟩,⟨"SeedCore.L5_OpticalMaxwellLattice",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroBridge",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroDelay",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroBridge",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroWave",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroCell",5,16⟩,⟨"SeedCore.V5.Optics.B5ShapiroCompact",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroCell",5,16⟩,⟨"SeedCore.V5.Optics.B5ShapiroJet",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroCell",5,16⟩,⟨"SeedCore.V5.Optics.B5ShapiroLowPhase",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroCentered",5,18⟩,⟨"SeedCore.V5.Optics.B5ShapiroJet",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroCentered",5,18⟩,⟨"SeedCore.V5.Optics.B5ShapiroObserved",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroClock",5,13⟩,⟨"SeedCore.V5.Optics.B5ShapiroDelay",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroCompact",5,13⟩,⟨"SeedCore.V5.Optics.B5ShapiroSmooth",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroComparison",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroClock",5,13⟩,by decide,by decide⟩
]

def batch135 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroComparison",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroFrequency",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroConsistency",5,21⟩,⟨"SeedCore.V5.Optics.B5ShapiroFixed",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroContinuum",5,13⟩,⟨"SeedCore.L5_OpticalStabilityAndRemainder",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroContinuum",5,13⟩,⟨"SeedCore.V5.Optics.B5ShapiroSmooth",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroCut",5,19⟩,⟨"SeedCore.V5.Optics.B5ShapiroCentered",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroCut",5,19⟩,⟨"SeedCore.V5.Optics.B5ShapiroResonance",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroDelay",5,12⟩,⟨"SeedCore.V5.Optics.B5ShapiroSymbol",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroDiagonal",5,17⟩,⟨"SeedCore.V5.Optics.B5ShapiroCell",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroEstimate",5,19⟩,⟨"SeedCore.V5.Optics.B5ShapiroCentered",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroEstimate",5,19⟩,⟨"SeedCore.V5.Optics.B5ShapiroMesh",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroEstimate",5,19⟩,⟨"SeedCore.V5.Optics.B5ShapiroProduct",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroFixed",5,20⟩,⟨"SeedCore.V5.Optics.B5ShapiroEstimate",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroFixed",5,20⟩,⟨"SeedCore.V5.Optics.B5ShapiroFull",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroFrequency",5,12⟩,⟨"SeedCore.V5.Optics.B5ShapiroSymbol",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroFull",5,19⟩,⟨"SeedCore.V5.Optics.B5ShapiroFullIntegral",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroFull",5,19⟩,⟨"SeedCore.V5.Optics.B5ShapiroLowObserved",5,18⟩,by decide,by decide⟩
]

def batch136 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroFullIntegral",5,12⟩,⟨"SeedCore.L5_OpticalStabilityAndRemainder",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroFullIntegral",5,12⟩,⟨"SeedCore.V5.Optics.B5ShapiroIntegral",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroGrowth",5,16⟩,⟨"SeedCore.V5.Optics.B5ShapiroJet",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroIntegral",5,6⟩,⟨"SeedCore.L5_WeakFieldOpticsIntegrals",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroInterface",5,12⟩,⟨"SeedCore.V5.Optics.B5ShapiroAxis",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroInterface",5,12⟩,⟨"SeedCore.V5.Optics.B5ShapiroSymbol",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroInterior",5,12⟩,⟨"SeedCore.V5.Optics.B5ShapiroSymbol",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroInterior",5,12⟩,⟨"SeedCore.V5.Optics.B5ShapiroTransfer",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroJet",5,15⟩,⟨"SeedCore.V5.Optics.B5ShapiroPower",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroJet",5,15⟩,⟨"SeedCore.V5.Optics.B5ShapiroResponse",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroLimit",5,16⟩,⟨"SeedCore.V5.Optics.B5ShapiroIntegral",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroLimit",5,16⟩,⟨"SeedCore.V5.Optics.B5ShapiroStack",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroLowObserved",5,18⟩,⟨"SeedCore.V5.Optics.B5ShapiroLowPhase",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroLowObserved",5,18⟩,⟨"SeedCore.V5.Optics.B5ShapiroObserved",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroLowPhase",5,15⟩,⟨"SeedCore.V5.Optics.B5ShapiroLowPorts",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroLowPhase",5,15⟩,⟨"SeedCore.V5.Optics.B5ShapiroResponse",5,14⟩,by decide,by decide⟩
]

def batch137 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroLowPorts",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroScatter",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroLowPorts",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroSmooth",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroMesh",5,13⟩,⟨"SeedCore.V5.Optics.B5ShapiroFrequency",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroMetric",5,21⟩,⟨"SeedCore.V5.Optics.B5ShapiroFixed",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroMetric",5,21⟩,⟨"SeedCore.V5.Optics.B5ShapiroPhysical",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroModes",5,12⟩,⟨"SeedCore.V5.Optics.B5ShapiroAxis",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroModes",5,12⟩,⟨"SeedCore.V5.Optics.B5ShapiroSymbol",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroObserved",5,17⟩,⟨"SeedCore.V5.Optics.B5ShapiroLimit",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroObserved",5,17⟩,⟨"SeedCore.V5.Optics.B5ShapiroSensor",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroPackets",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroWave",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroPhysical",5,18⟩,⟨"SeedCore.V5.Optics.B5ShapiroContinuum",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroPhysical",5,18⟩,⟨"SeedCore.V5.Optics.B5ShapiroFrequency",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroPhysical",5,18⟩,⟨"SeedCore.V5.Optics.B5ShapiroObserved",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroPolynomial",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroInterior",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroPolynomial",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroWave",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroPorts",5,12⟩,⟨"SeedCore.V5.Optics.B5ShapiroSymbol",5,11⟩,by decide,by decide⟩
]

def batch138 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroPorts",5,12⟩,⟨"SeedCore.V5.Optics.B5ShapiroTransfer",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroPower",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroScatter",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroProbe",5,15⟩,⟨"SeedCore.V5.Optics.B5ShapiroBridge",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroProbe",5,15⟩,⟨"SeedCore.V5.Optics.B5ShapiroPackets",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroProduct",5,18⟩,⟨"SeedCore.V5.Optics.B5ShapiroDiagonal",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroProduct",5,18⟩,⟨"SeedCore.V5.Optics.B5ShapiroGrowth",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroReadout",5,17⟩,⟨"SeedCore.V5.Optics.B5ShapiroProbe",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroReadout",5,17⟩,⟨"SeedCore.V5.Optics.B5ShapiroThreeClock",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroRecognition",5,15⟩,⟨"SeedCore.V5.Optics.B5ShapiroInterior",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroRecognition",5,15⟩,⟨"SeedCore.V5.Optics.B5ShapiroRigidity",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroResonance",5,17⟩,⟨"SeedCore.V5.Optics.B5ShapiroCell",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroResponse",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroScatter",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroResponse",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroSmooth",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroRigidity",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroWave",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroRing",5,13⟩,⟨"SeedCore.V5.Optics.B5ShapiroModes",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroRing",5,13⟩,⟨"SeedCore.V5.Optics.B5ShapiroTransfer",5,7⟩,by decide,by decide⟩
]

def batch139 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroScatter",5,13⟩,⟨"SeedCore.V5.Optics.B5ShapiroPorts",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroSensor",5,15⟩,⟨"SeedCore.V5.Optics.B5ShapiroThrough",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroSensor",5,15⟩,⟨"SeedCore.V5.Optics.B5ShapiroWindow",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroSmooth",5,12⟩,⟨"SeedCore.V5.Optics.B5ShapiroSymbol",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroStack",5,15⟩,⟨"SeedCore.V5.Optics.B5ShapiroDelay",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroStack",5,15⟩,⟨"SeedCore.V5.Optics.B5ShapiroResponse",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroSymbol",5,11⟩,⟨"SeedCore.L5_DiscreteOpticalInvariants",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroThree",5,15⟩,⟨"SeedCore.V5.Optics.B5ShapiroPackets",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroThreeClock",5,16⟩,⟨"SeedCore.V5.Optics.B5ShapiroThree",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroThrough",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroInterior",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroThrough",5,14⟩,⟨"SeedCore.V5.Optics.B5ShapiroScatter",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroTransfer",5,7⟩,⟨"SeedCore.V5.Optics.B5ShapiroAxis",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroWave",5,13⟩,⟨"SeedCore.V5.Optics.B5ShapiroModes",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5ShapiroWindow",5,13⟩,⟨"SeedCore.V5.Optics.B5ShapiroInterior",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5Stationary",5,19⟩,⟨"SeedCore.V5.Optics.B5BendIncoming",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.B5Stationary",5,19⟩,⟨"SeedCore.V5.Optics.B5RayFermat",5,6⟩,by decide,by decide⟩
]

def batch140 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.B5Stationary",5,19⟩,⟨"SeedCore.V5.Optics.B5RaySeed",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5AxialBand",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5BendCritical",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5BendExterior",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5BendStraight",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5CFLExact",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5CFLFixed",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5CFLPolarization",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5CFLTransfer",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5LinearNoise",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5Outgoing",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5RayContinuation",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5RayInverse",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5RayMinimum",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5RayPlanarity",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5RayPunctured",5,14⟩,by decide,by decide⟩
]

def batch141 : List Edge := [
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5RayRegular",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5RayReparam",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5ShapiroComparison",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5ShapiroConsistency",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5ShapiroCut",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5ShapiroInterface",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5ShapiroMetric",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5ShapiroPolynomial",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5ShapiroReadout",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5ShapiroRecognition",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,⟨"SeedCore.V5.Optics.B5ShapiroRing",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelAction",5,4⟩,⟨"SeedCore.V5.Rellich.B7RelCurve",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelAction",5,4⟩,⟨"SeedCore.V5.Rellich.B7RelHF",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelAlong",5,3⟩,⟨"SeedCore.V5.Rellich.B7RelHF",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelAlong",5,3⟩,⟨"SeedCore.V5.Rellich.B7RelMatrixBase",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelBranch",5,1⟩,⟨"SeedCore.V5.Rellich.B7RelSpectral",5,0⟩,by decide,by decide⟩
]

def batch142 : List Edge := [
  ⟨⟨"SeedCore.V5.Rellich.B7RelCounter",5,1⟩,⟨"SeedCore.V5.Rellich.B7RelSpectral",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelCurve",5,3⟩,⟨"SeedCore.V5.Rellich.B7RelBranch",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelCurve",5,3⟩,⟨"SeedCore.V5.Rellich.B7RelImplicit",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelEntries",5,5⟩,⟨"SeedCore.V5.Rellich.B7RelMatrix",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelHF",5,2⟩,⟨"SeedCore.V5.Rellich.B7RelBranch",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelImplicit",5,2⟩,⟨"SeedCore.V5.Rellich.B7RelJacobian",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelJacobian",5,1⟩,⟨"SeedCore.V5.Rellich.B7RelEquation",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelJacobian",5,1⟩,⟨"SeedCore.V5.Rellich.B7RelSpectral",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelMatrix",5,4⟩,⟨"SeedCore.V5.Rellich.B7RelCurve",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelMatrix",5,4⟩,⟨"SeedCore.V5.Rellich.B7RelHF",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelMatrix",5,4⟩,⟨"SeedCore.V5.Rellich.B7RelMatrixBase",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelMatrix",5,4⟩,⟨"SeedCore.V5.Rellich.B7RelNeighborhood",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelMatrixBase",5,1⟩,⟨"SeedCore.V5.Rellich.B7RelSpectral",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelNeighborhood",5,2⟩,⟨"SeedCore.V5.Rellich.B7RelBranch",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Rellich.B7RelNormalization",5,5⟩,⟨"SeedCore.V5.Rellich.B7RelMatrix",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFCanonical",5,18⟩,⟨"SeedCore.V5.Sector.AxisFChirality",5,11⟩,by decide,by decide⟩
]

def batch143 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.AxisFCanonical",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictGaugeMotion",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFChirality",5,11⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFConstraint",5,32⟩,⟨"SeedCore.V5.Sector.AxisFSharp",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFFlux",5,34⟩,⟨"SeedCore.V5.Sector.AxisFLift",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFFlux",5,34⟩,⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFFrames",5,32⟩,⟨"SeedCore.V5.Sector.AxisFVacuum",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFGeometry",5,30⟩,⟨"SeedCore.V5.Sector.AxisFProjection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFGeometry",5,30⟩,⟨"SeedCore.V5.Sector.AxisFSpin",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFGeometry",5,30⟩,⟨"SeedCore.V5.Sector.AxisFSymmetry",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFGlobal",5,32⟩,⟨"SeedCore.V5.Sector.AxisFVacuum",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFInstant",5,32⟩,⟨"SeedCore.V5.Sector.AxisFVacuum",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFLayer",5,35⟩,⟨"SeedCore.V5.Sector.AxisFFlux",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFLayer",5,35⟩,⟨"SeedCore.V5.Sector.AxisFNeutral",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFLayer",5,35⟩,⟨"SeedCore.V5.YangMills.B1RestrictLayer",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFLift",5,33⟩,⟨"SeedCore.V5.Sector.AxisFGlobal",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFLift",5,33⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapFlow",5,17⟩,by decide,by decide⟩
]

def batch144 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.AxisFNeutral",5,34⟩,⟨"SeedCore.V5.Sector.AxisFLift",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFParallel",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictCanonical",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFParity",5,29⟩,⟨"SeedCore.V5.YangMills.B1GeneralFlow",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFProbe",5,30⟩,⟨"SeedCore.V5.Sector.AxisFSpin",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFProbe",5,30⟩,⟨"SeedCore.V5.Sector.AxisFSymmetry",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFProjection",5,19⟩,⟨"SeedCore.V5.Sector.AxisFCanonical",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFProjection",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictRigidity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFScale",5,35⟩,⟨"SeedCore.V5.Sector.AxisFFlux",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFScale",5,35⟩,⟨"SeedCore.V5.Sector.AxisFNeutral",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFScale",5,35⟩,⟨"SeedCore.V5.YangMills.B1Units",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFSharp",5,31⟩,⟨"SeedCore.V5.Sector.AxisFGeometry",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFSharp",5,31⟩,⟨"SeedCore.V5.Sector.AxisFProbe",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFSmall",5,36⟩,⟨"SeedCore.V5.Sector.AxisFLayer",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFSmall",5,36⟩,⟨"SeedCore.V5.Sector.AxisFScale",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFSpin",5,19⟩,⟨"SeedCore.V5.Sector.AxisFCanonical",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFSpin",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictMixed",5,16⟩,by decide,by decide⟩
]

def batch145 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.AxisFStatic",5,33⟩,⟨"SeedCore.V5.Sector.AxisFGlobal",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFStatic",5,33⟩,⟨"SeedCore.V5.YangMills.B1YMConservation",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFStatic",5,33⟩,⟨"SeedCore.V5.YangMills.B1YMPicard",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFSymmetry",5,29⟩,⟨"SeedCore.V5.Sector.AxisFCanonical",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFSymmetry",5,29⟩,⟨"SeedCore.V5.YangMills.B1GeneralFlow",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFSymplectic",5,30⟩,⟨"SeedCore.V5.Sector.AxisFSymmetry",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFSymplectic",5,30⟩,⟨"SeedCore.V5.YangMills.B1YMCovariance",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFSymplectic",5,30⟩,⟨"SeedCore.V5.YangMills.B1YMMoment",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFTransverse",5,33⟩,⟨"SeedCore.V5.Sector.AxisFInstant",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFTransverse",5,33⟩,⟨"SeedCore.V5.YangMills.B1RestrictCoordinates",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFTransverse",5,33⟩,⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFVacuum",5,31⟩,⟨"SeedCore.V5.Sector.AxisFGeometry",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFVacuum",5,31⟩,⟨"SeedCore.V5.Sector.AxisFParallel",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFVacuum",5,31⟩,⟨"SeedCore.V5.Sector.AxisFParity",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFWide",5,35⟩,⟨"SeedCore.V5.Sector.AxisFNeutral",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFWide",5,35⟩,⟨"SeedCore.V5.YangMills.B1RestrictNoGo",5,11⟩,by decide,by decide⟩
]

def batch146 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.AxisFZero",5,34⟩,⟨"SeedCore.V5.Sector.AxisFStatic",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFZero",5,34⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapRegular",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.AxisFZero",5,34⟩,⟨"SeedCore.V5.YangMills.B1RestrictUnique",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestActive",5,34⟩,⟨"SeedCore.V5.Sector.CPTestAlternating",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestActive",5,34⟩,⟨"SeedCore.V5.Sector.CPTestGradeAxis",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestAlignment",5,17⟩,⟨"SeedCore.V5.Sector.CPTestCharge",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestAlignment",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictMixed",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestAlternating",5,21⟩,⟨"SeedCore.V5.Sector.CPTestBands",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestAlternating",5,21⟩,⟨"SeedCore.V5.Sector.CPTestWeyl",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestAngle",5,19⟩,⟨"SeedCore.V5.Sector.CPTestCounter",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestAngle",5,19⟩,⟨"SeedCore.V5.Sector.CPTestQuarter",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestBands",5,19⟩,⟨"SeedCore.V5.Sector.CPTestCounter",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestCanonical",5,27⟩,⟨"SeedCore.V5.YangMills.B1ModifiedFlow",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestCharge",5,10⟩,⟨"SeedCore.L5_JRCurrent",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestCombined",5,33⟩,⟨"SeedCore.V5.Sector.CPTestEmbed",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestCombined",5,33⟩,⟨"SeedCore.V5.Sector.CPTestEscape",5,19⟩,by decide,by decide⟩
]

def batch147 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.CPTestCounter",5,18⟩,⟨"SeedCore.V5.Sector.CPTestAlignment",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestCounter",5,18⟩,⟨"SeedCore.V5.Sector.CPTestFlow",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestCounter",5,18⟩,⟨"SeedCore.V5.Sector.CPTestSpatial",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestDensity",5,19⟩,⟨"SeedCore.V5.Sector.CPTestCounter",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestDeparture",5,19⟩,⟨"SeedCore.V5.Sector.CPTestFlow",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestDeparture",5,19⟩,⟨"SeedCore.V5.Sector.CPTestHelicity",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestDeparture",5,19⟩,⟨"SeedCore.V5.Sector.CPTestSpatial",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestDeparture",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapFlow",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestDeparture",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestEmbed",5,32⟩,⟨"SeedCore.V5.Sector.CPTestQuarter",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestEmbed",5,32⟩,⟨"SeedCore.V5.Sector.CPTestSymmetries",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestEscape",5,19⟩,⟨"SeedCore.V5.Sector.CPTestCounter",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestEscape",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapEnergy",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestEscape",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictEscape",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestExcitation",5,18⟩,⟨"SeedCore.V5.Sector.CPTestSheets",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestExcitation",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,by decide,by decide⟩
]

def batch148 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.CPTestFlow",5,11⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestFlow",5,11⟩,⟨"SeedCore.V5.Sector.CPTestCharge",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestFrozen",5,34⟩,⟨"SeedCore.V5.Sector.CPTestGradeAxis",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestFrozen",5,34⟩,⟨"SeedCore.V5.Sector.CPTestRadial",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestFrozen",5,34⟩,⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestFull",5,29⟩,⟨"SeedCore.V5.Sector.CPTestCanonical",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestFull",5,29⟩,⟨"SeedCore.V5.YangMills.B1GeneralFlow",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestGrade",5,30⟩,⟨"SeedCore.V5.Sector.CPTestFull",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestGradeAxis",5,33⟩,⟨"SeedCore.V5.Sector.CPTestEmbed",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestGradeAxis",5,33⟩,⟨"SeedCore.V5.Sector.CPTestGrade",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestGradeAxis",5,33⟩,⟨"SeedCore.V5.Sector.CPTestWeyl",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestGradeAxis",5,33⟩,⟨"SeedCore.V5.YangMills.B1RestrictRigidity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestHelicity",5,18⟩,⟨"SeedCore.V5.Sector.CPTestAlignment",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestIntersect",5,20⟩,⟨"SeedCore.V5.Sector.CPTestBands",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestJoint",5,34⟩,⟨"SeedCore.V5.Sector.CPTestCombined",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestJoint",5,34⟩,⟨"SeedCore.V5.Sector.CPTestIntersect",5,20⟩,by decide,by decide⟩
]

def batch149 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.CPTestLattice",5,1⟩,⟨"SeedCore.L5_DiracMaxwellPhysics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestNoExtension",5,33⟩,⟨"SeedCore.V5.Sector.CPTestEmbed",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestNoExtension",5,33⟩,⟨"SeedCore.V5.Sector.CPTestSwap",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestParitySign",5,32⟩,⟨"SeedCore.V5.Sector.CPTestSymmetries",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestParitySign",5,32⟩,⟨"SeedCore.V5.YangMills.B1RestrictSources",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestQuarter",5,12⟩,⟨"SeedCore.V5.Sector.CPTestSpatial",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestQuarter",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictColour",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestRadial",5,30⟩,⟨"SeedCore.V5.Sector.CPTestFull",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestRadial",5,30⟩,⟨"SeedCore.V5.YangMills.B1YMComponents",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestReverse",5,28⟩,⟨"SeedCore.V5.Sector.CPTestCanonical",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestScalar",5,18⟩,⟨"SeedCore.V5.Sector.CPTestAlignment",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestScalar",5,18⟩,⟨"SeedCore.V5.Sector.CPTestFlow",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestSharp",5,35⟩,⟨"SeedCore.V5.Sector.CPTestAlternating",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestSharp",5,35⟩,⟨"SeedCore.V5.Sector.CPTestCombined",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestSharp",5,35⟩,⟨"SeedCore.V5.Sector.CPTestTangent",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestSheets",5,17⟩,⟨"SeedCore.V5.Sector.CPTestSpatial",5,11⟩,by decide,by decide⟩
]

def batch150 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.CPTestSheets",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictMixed",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestSigns",5,20⟩,⟨"SeedCore.V5.Sector.CPTestAngle",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestSigns",5,20⟩,⟨"SeedCore.V5.Sector.CPTestDensity",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestSpatial",5,11⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestSpatial",5,11⟩,⟨"SeedCore.V5.Sector.CPTestLattice",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestSwap",5,19⟩,⟨"SeedCore.V5.Sector.CPTestCounter",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestSymmetries",5,31⟩,⟨"SeedCore.V5.Sector.CPTestFull",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestSymmetries",5,31⟩,⟨"SeedCore.V5.Sector.CPTestYMParityCost",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestSymmetries",5,31⟩,⟨"SeedCore.V5.Sector.CPTestYMShift",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestSymmetries",5,31⟩,⟨"SeedCore.V5.Sector.CPTestYMTurn",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestSymmetries",5,31⟩,⟨"SeedCore.V5.YangMills.B1RestrictColour",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestTangent",5,34⟩,⟨"SeedCore.V5.Sector.CPTestDeparture",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestTangent",5,34⟩,⟨"SeedCore.V5.Sector.CPTestGradeAxis",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestTangent",5,34⟩,⟨"SeedCore.V5.Sector.CPTestParitySign",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestTilt",5,33⟩,⟨"SeedCore.V5.Sector.CPTestCounter",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestTilt",5,33⟩,⟨"SeedCore.V5.Sector.CPTestEmbed",5,32⟩,by decide,by decide⟩
]

def batch151 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.CPTestTilt",5,33⟩,⟨"SeedCore.V5.YangMills.B1RestrictSources",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestVariation",5,20⟩,⟨"SeedCore.V5.Sector.CPTestSwap",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestWeyl",5,20⟩,⟨"SeedCore.V5.Sector.CPTestCounter",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestWeyl",5,20⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapGlobal",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestYMParity",5,29⟩,⟨"SeedCore.V5.Sector.CPTestLattice",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestYMParity",5,29⟩,⟨"SeedCore.V5.Sector.CPTestReverse",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestYMParityCost",5,30⟩,⟨"SeedCore.V5.Sector.CPTestYMParity",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestYMShift",5,28⟩,⟨"SeedCore.V5.Sector.CPTestCanonical",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestYMShift",5,28⟩,⟨"SeedCore.V5.Sector.CPTestLattice",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestYMTurn",5,28⟩,⟨"SeedCore.V5.Sector.CPTestCanonical",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestYukawa",5,20⟩,⟨"SeedCore.V5.Sector.CPTestAlignment",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestYukawa",5,20⟩,⟨"SeedCore.V5.Sector.CPTestDensity",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestYukawa",5,20⟩,⟨"SeedCore.V5.Sector.CPTestFlow",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestYukawa",5,20⟩,⟨"SeedCore.V5.YangMills.B1RestrictNoGo",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.CPTestYukawa",5,20⟩,⟨"SeedCore.V5.YangMills.B1RestrictSources",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetAlternatives",5,33⟩,⟨"SeedCore.V5.Sector.JetBound",5,32⟩,by decide,by decide⟩
]

def batch152 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.JetAlternatives",5,33⟩,⟨"SeedCore.V5.Sector.JetFiniteBound",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetAlternatives",5,33⟩,⟨"SeedCore.V5.Sector.JetFiniteZeros",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetBonds",5,33⟩,⟨"SeedCore.V5.Sector.JetBound",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetBonds",5,33⟩,⟨"SeedCore.V5.YangMills.B1RestrictMixed",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetBound",5,32⟩,⟨"SeedCore.V5.Sector.JetCriterion",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetBound",5,32⟩,⟨"SeedCore.V5.Sector.JetFinite",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetCoincide",7,8⟩,⟨"SeedCore.V5.Sector.JetReadout",7,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetCoordinates",5,27⟩,⟨"SeedCore.V5.Sector.JetDirac",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetCriterion",5,31⟩,⟨"SeedCore.V5.Sector.JetFiniteAdjoin",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetCriterion",5,31⟩,⟨"SeedCore.V5.Sector.JetRates",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetDirac",5,26⟩,⟨"SeedCore.V5.Sector.JetRing",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetExact",5,35⟩,⟨"SeedCore.V5.Sector.JetBound",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetExact",5,35⟩,⟨"SeedCore.V5.Sector.OnsetComplete",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetExact",5,35⟩,⟨"SeedCore.V5.Sector.OnsetOrders",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetFinite",5,3⟩,⟨"SeedCore.V5.Sector.JetFiniteODE",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetFinite",5,3⟩,⟨"SeedCore.V5.Sector.JetFiniteSpan",5,2⟩,by decide,by decide⟩
]

def batch153 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.JetFiniteAdjoin",5,1⟩,⟨"SeedCore.V5.Sector.JetFiniteData",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetFiniteBound",5,4⟩,⟨"SeedCore.V5.Sector.JetFinite",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetFiniteSpan",5,2⟩,⟨"SeedCore.V5.Sector.JetFiniteAdjoin",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetFiniteSpan",5,2⟩,⟨"SeedCore.V5.Sector.JetFiniteIdeal",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetFiniteZeros",5,4⟩,⟨"SeedCore.V5.Sector.JetFinite",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetMeasured",5,34⟩,⟨"SeedCore.V5.Sector.JetBonds",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetMeasured",5,34⟩,⟨"SeedCore.V5.Sector.JetObserver",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetMeasuredFinite",5,35⟩,⟨"SeedCore.V5.Sector.JetAlternatives",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetMeasuredFinite",5,35⟩,⟨"SeedCore.V5.Sector.JetMeasured",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetObserver",5,33⟩,⟨"SeedCore.V5.Sector.JetBound",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetObserver",5,33⟩,⟨"SeedCore.V5.YangMills.B1RestrictMixed",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetOrigin",7,9⟩,⟨"SeedCore.V5.Sector.JetCoincide",7,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetOrigin",7,9⟩,⟨"SeedCore.V5.Sector.JetMeasuredFinite",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetOriginTransfer",7,10⟩,⟨"SeedCore.V5.Sector.JetOrigin",7,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetRates",5,30⟩,⟨"SeedCore.V5.Sector.JetFiniteData",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetRates",5,30⟩,⟨"SeedCore.V5.Sector.JetSystem",5,28⟩,by decide,by decide⟩
]

def batch154 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.JetRates",5,30⟩,⟨"SeedCore.V5.Sector.UniLocked",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetReadout",7,7⟩,⟨"SeedCore.V5.Sector.JetMeasured",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetReadout",7,7⟩,⟨"SeedCore.V5.Witness.UniPairSupport",7,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetReadout",7,7⟩,⟨"SeedCore.V5.YangMills.B1Cap",7,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetReadout",7,7⟩,⟨"SeedCore.V5.YangMills.B1ChargedAxis",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetRing",5,25⟩,⟨"SeedCore.V5.Sector.OnsetSystem",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.JetSystem",5,28⟩,⟨"SeedCore.V5.Sector.JetCoordinates",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockU",5,28⟩,⟨"SeedCore.V5.Sector.LockUGauss",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockU",5,28⟩,⟨"SeedCore.V5.Sector.LockUPropagation",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUAction",5,23⟩,⟨"SeedCore.V5.Sector.LockUAlgebra",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUAlgebra",5,22⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUAlgebra",5,22⟩,⟨"SeedCore.V5.Unification.UniFlavour",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUAlgebra",5,22⟩,⟨"SeedCore.V5.YangMills.B1YMTilt",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUAlignment",5,26⟩,⟨"SeedCore.V5.Sector.LockUMatter",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUAlignment",5,26⟩,⟨"SeedCore.V5.Sector.LockUShape",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUAlignment",5,26⟩,⟨"SeedCore.V5.YangMills.B1RestrictForces",5,13⟩,by decide,by decide⟩
]

def batch155 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.LockUAlignment",5,26⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauss",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUDynamics",5,26⟩,⟨"SeedCore.V5.Sector.LockUEnergy",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUDynamics",5,26⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUEnergy",5,25⟩,⟨"SeedCore.V5.Sector.LockUMatter",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUGauss",5,27⟩,⟨"SeedCore.V5.Sector.LockUAlignment",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUMatter",5,24⟩,⟨"SeedCore.V5.Sector.LockUAction",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUProjection",5,24⟩,⟨"SeedCore.V5.Sector.LockUAction",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUProjection",5,24⟩,⟨"SeedCore.V5.YangMills.B1RestrictColour",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUPropagation",5,27⟩,⟨"SeedCore.V5.Sector.LockUDynamics",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUPropagation",5,27⟩,⟨"SeedCore.V5.Sector.LockUShape",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.LockUShape",5,25⟩,⟨"SeedCore.V5.Sector.LockUProjection",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetComplete",5,34⟩,⟨"SeedCore.V5.Sector.OnsetDelay",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetComplete",5,34⟩,⟨"SeedCore.V5.Sector.UniLocked",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetComplete",5,34⟩,⟨"SeedCore.V5.Unification.UniFrozen",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetDelay",5,33⟩,⟨"SeedCore.V5.Sector.OnsetScalar",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetDelay",5,33⟩,⟨"SeedCore.V5.Sector.OnsetSource",5,32⟩,by decide,by decide⟩
]

def batch156 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.OnsetJet",5,22⟩,⟨"SeedCore.V5.Witness.UniPulse",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetMotion",5,31⟩,⟨"SeedCore.V5.Sector.OnsetJet",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetMotion",5,31⟩,⟨"SeedCore.V5.Sector.OnsetSheet",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetMotion",5,31⟩,⟨"SeedCore.V5.Witness.SlabSignal",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetOrders",5,23⟩,⟨"SeedCore.V5.Sector.OnsetJet",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetScalar",5,23⟩,⟨"SeedCore.V5.Sector.OnsetJet",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetScalar",5,23⟩,⟨"SeedCore.V5.Sector.RadialUData",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetScalar",5,23⟩,⟨"SeedCore.V5.Witness.LightUGrid",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetSheet",5,26⟩,⟨"SeedCore.V5.Sector.OnsetSpin",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetSheet",5,26⟩,⟨"SeedCore.V5.Sector.OnsetSystem",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetSource",5,32⟩,⟨"SeedCore.V5.Sector.OnsetMotion",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetSpin",5,25⟩,⟨"SeedCore.V5.Sector.RadialUData",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetSpin",5,25⟩,⟨"SeedCore.V5.Witness.SlabDirac",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetSystem",5,24⟩,⟨"SeedCore.V5.Sector.RadialUData",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetSystem",5,24⟩,⟨"SeedCore.V5.Unification.UniProjection",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.OnsetSystem",5,24⟩,⟨"SeedCore.V5.Unification.UniPullback",5,23⟩,by decide,by decide⟩
]

def batch157 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.RadialU",5,26⟩,⟨"SeedCore.V5.Sector.RadialUBoson",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialU",5,26⟩,⟨"SeedCore.V5.Sector.RadialUSpin",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUAmplitude",5,28⟩,⟨"SeedCore.V5.Sector.RadialUWave",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUBoson",5,25⟩,⟨"SeedCore.V5.Sector.RadialUSources",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUClock",5,28⟩,⟨"SeedCore.V5.Sector.RadialUWave",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUClock",5,28⟩,⟨"SeedCore.V5.YangMills.B1YMPicard",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUCopy",5,23⟩,⟨"SeedCore.V5.Sector.RadialUData",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUCriterion",5,28⟩,⟨"SeedCore.V5.Sector.RadialUFrozen",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUCriterion",5,28⟩,⟨"SeedCore.V5.YangMills.B1YMPicard",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUData",5,22⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUData",5,22⟩,⟨"SeedCore.V5.Unification.UniFlavour",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUData",5,22⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUDelay",5,30⟩,⟨"SeedCore.V5.Sector.RadialUModes",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUDelay",5,30⟩,⟨"SeedCore.V5.Sector.RadialURate",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUFrozen",5,27⟩,⟨"SeedCore.V5.Sector.RadialU",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUModes",5,26⟩,⟨"SeedCore.V5.Sector.RadialUBoson",5,25⟩,by decide,by decide⟩
]

def batch158 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.RadialUPeriod",5,29⟩,⟨"SeedCore.V5.Sector.RadialUClock",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUPeriodic",5,32⟩,⟨"SeedCore.V5.Sector.RadialUQuartic",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUPolar",5,28⟩,⟨"SeedCore.V5.Sector.RadialUWave",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUPolarSolution",5,29⟩,⟨"SeedCore.V5.Sector.RadialUFrozen",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUPolarSolution",5,29⟩,⟨"SeedCore.V5.Sector.RadialUPolar",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUQuartic",5,31⟩,⟨"SeedCore.V5.Sector.RadialUAmplitude",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUQuartic",5,31⟩,⟨"SeedCore.V5.Sector.RadialUQuarticEq",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUQuarticEq",5,30⟩,⟨"SeedCore.V5.Sector.RadialUPeriod",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialURate",5,29⟩,⟨"SeedCore.V5.Sector.RadialUCriterion",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUSites",5,28⟩,⟨"SeedCore.V5.Sector.RadialUWave",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUSources",5,24⟩,⟨"SeedCore.V5.Sector.RadialUCopy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUSpin",5,24⟩,⟨"SeedCore.V5.Sector.RadialUCopy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUStanding",5,29⟩,⟨"SeedCore.V5.Sector.RadialUSites",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUUniform",5,28⟩,⟨"SeedCore.V5.Sector.RadialUFrozen",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUUniform",5,28⟩,⟨"SeedCore.V5.Sector.RadialUWave",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.RadialUWave",5,27⟩,⟨"SeedCore.V5.Sector.RadialU",5,26⟩,by decide,by decide⟩
]

def batch159 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.RadialUWave",5,27⟩,⟨"SeedCore.V5.Sector.RadialUModes",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUAction",5,22⟩,⟨"SeedCore.V5.Sector.SpinUAlgebra",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUAlgebra",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUAlgebra",5,21⟩,⟨"SeedCore.V5.YangMills.B1RestrictColour",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUAligned",5,25⟩,⟨"SeedCore.V5.Sector.SpinUFixed",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUAligned",5,25⟩,⟨"SeedCore.V5.Sector.SpinUMotion",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUAligned",5,25⟩,⟨"SeedCore.V5.YangMills.B1RestrictForces",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUAligned",5,25⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauss",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUAligned",5,25⟩,⟨"SeedCore.V5.YangMills.B1RestrictHiggs",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUCurl",5,27⟩,⟨"SeedCore.V5.Sector.SpinUWitness",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUCurl",5,27⟩,⟨"SeedCore.V5.Witness.UniPulse",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUCurl",5,27⟩,⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUDefect",5,27⟩,⟨"SeedCore.V5.Sector.SpinUObstruction",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUDefect",5,27⟩,⟨"SeedCore.V5.Sector.SpinUScalar",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUDefect",5,27⟩,⟨"SeedCore.V5.Sector.SpinUWitness",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUEnergy",5,23⟩,⟨"SeedCore.V5.Sector.SpinUAction",5,22⟩,by decide,by decide⟩
]

def batch160 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.SpinUFeedback",5,28⟩,⟨"SeedCore.V5.Sector.SpinUCurl",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUFixed",5,23⟩,⟨"SeedCore.V5.Sector.SpinUAction",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUFixed",5,23⟩,⟨"SeedCore.V5.Unification.UniFlavour",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUInitial",5,26⟩,⟨"SeedCore.V5.Sector.SpinUAligned",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUInitial",5,26⟩,⟨"SeedCore.V5.Sector.SpinURadial",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUInterference",5,26⟩,⟨"SeedCore.V5.Sector.SpinUAligned",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUInterference",5,26⟩,⟨"SeedCore.V5.Sector.SpinUScalar",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUInterference",5,26⟩,⟨"SeedCore.V5.Sector.SpinUWave",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUMotion",5,24⟩,⟨"SeedCore.V5.Sector.SpinUEnergy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUMotion",5,24⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUMotion",5,24⟩,⟨"SeedCore.V5.Unification.UniVelocity",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUMotion",5,24⟩,⟨"SeedCore.V5.YangMills.B1YMPicard",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUNeutral",5,29⟩,⟨"SeedCore.V5.Sector.SpinUCurl",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUNeutral",5,29⟩,⟨"SeedCore.V5.Sector.SpinUPopulation",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUNeutral",5,29⟩,⟨"SeedCore.V5.Sector.SpinUYukawa",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUObstruction",5,25⟩,⟨"SeedCore.V5.Sector.SpinUFixed",5,23⟩,by decide,by decide⟩
]

def batch161 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.SpinUObstruction",5,25⟩,⟨"SeedCore.V5.Sector.SpinUMotion",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUPopulation",5,27⟩,⟨"SeedCore.V5.Sector.SpinUInitial",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinURadial",5,24⟩,⟨"SeedCore.V5.Sector.SpinUFixed",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinURadial",5,24⟩,⟨"SeedCore.V5.Sector.SpinUScalar",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinURadial",5,24⟩,⟨"SeedCore.V5.Sector.SpinUWave",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUScalar",5,22⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUScalar",5,22⟩,⟨"SeedCore.V5.Unification.UniSmooth",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUSharp",5,28⟩,⟨"SeedCore.V5.Sector.SpinUDefect",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUSupport",5,26⟩,⟨"SeedCore.V5.Sector.SpinUObstruction",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUSupport",5,26⟩,⟨"SeedCore.V5.Unification.UniSpinVariation",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUSymplectic",5,25⟩,⟨"SeedCore.V5.Sector.SpinUMotion",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUSymplectic",5,25⟩,⟨"SeedCore.V5.Unification.UniHamilton",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUWave",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUWave",5,21⟩,⟨"SeedCore.V5.YangMills.B1YMPicard",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUWitness",5,26⟩,⟨"SeedCore.V5.Sector.SpinUAligned",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUWitness",5,26⟩,⟨"SeedCore.V5.YangMills.B1RestrictSources",5,12⟩,by decide,by decide⟩
]

def batch162 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.SpinUYukawa",5,28⟩,⟨"SeedCore.V5.Sector.SpinUDefect",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.SpinUYukawa",5,28⟩,⟨"SeedCore.V5.Witness.UniPulse",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsBands",5,42⟩,⟨"SeedCore.V5.Sector.UniHiggsContrast",5,41⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsBandsData",5,43⟩,⟨"SeedCore.V5.Sector.UniHiggsBands",5,42⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsBandsJet",5,45⟩,⟨"SeedCore.V5.Sector.UniHiggsBandsRate",5,44⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsBandsLimits",5,46⟩,⟨"SeedCore.V5.Sector.UniHiggsBandsJet",5,45⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsBandsRate",5,44⟩,⟨"SeedCore.V5.Sector.UniHiggsBandsData",5,43⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsBandsResult",5,47⟩,⟨"SeedCore.V5.Sector.UniHiggsBandsLimits",5,46⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsBlocks",5,38⟩,⟨"SeedCore.V5.Sector.UniHiggsData",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsBlocks",5,38⟩,⟨"SeedCore.V5.Sector.UniHiggsRate",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsContrast",5,41⟩,⟨"SeedCore.V5.Sector.UniHiggsDelay",5,40⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsContrast",5,41⟩,⟨"SeedCore.V5.Sector.UniHiggsSolutions",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsData",5,37⟩,⟨"SeedCore.V5.Sector.UniHiggsFlat",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsDelay",5,40⟩,⟨"SeedCore.V5.Sector.UniHiggsTangent",5,39⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsFlat",5,36⟩,⟨"SeedCore.V5.Sector.JetMeasuredFinite",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsFlat",5,36⟩,⟨"SeedCore.V5.Sector.OnsetComplete",5,34⟩,by decide,by decide⟩
]

def batch163 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.UniHiggsFlat",5,36⟩,⟨"SeedCore.V5.Sector.RadialUDelay",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsFlat",5,36⟩,⟨"SeedCore.V5.Sector.RadialUPeriodic",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsFlat",5,36⟩,⟨"SeedCore.V5.Sector.RadialUPolarSolution",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsLeading",5,35⟩,⟨"SeedCore.V5.Sector.OnsetComplete",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsRate",5,35⟩,⟨"SeedCore.V5.Sector.JetMeasured",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsRate",5,35⟩,⟨"SeedCore.V5.Sector.RadialURate",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsSolutions",5,37⟩,⟨"SeedCore.V5.Sector.RadialUUniform",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsSolutions",5,37⟩,⟨"SeedCore.V5.Sector.UniHiggsFlat",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsTangent",5,39⟩,⟨"SeedCore.V5.Sector.UniHiggsBlocks",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniHiggsTangent",5,39⟩,⟨"SeedCore.V5.Sector.UniHiggsLeading",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniLocked",5,29⟩,⟨"SeedCore.V5.Sector.LockU",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniLocked",5,29⟩,⟨"SeedCore.V5.Sector.OnsetSystem",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniLocked",5,29⟩,⟨"SeedCore.V5.Sector.RadialU",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniLocked",5,29⟩,⟨"SeedCore.V5.Unification.UniExistence",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniLockedCritical",5,31⟩,⟨"SeedCore.V5.Sector.UniLockedFix",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniLockedCritical",5,31⟩,⟨"SeedCore.V5.Unification.UniTrajectories",5,26⟩,by decide,by decide⟩
]

def batch164 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.UniLockedFix",5,30⟩,⟨"SeedCore.V5.Sector.UniLockedForm",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniLockedForm",5,29⟩,⟨"SeedCore.V5.Sector.LockU",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniLockedForm",5,29⟩,⟨"SeedCore.V5.Unification.UniHamilton",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPairBalance",5,32⟩,⟨"SeedCore.V5.Sector.OnsetMotion",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPairBalance",5,32⟩,⟨"SeedCore.V5.Sector.RadialUCriterion",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPairBalance",5,32⟩,⟨"SeedCore.V5.Sector.UniLocked",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPairBalance",5,32⟩,⟨"SeedCore.V5.Sector.UniPairIntensity",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPairBalance",5,32⟩,⟨"SeedCore.V5.Sector.UniPairProjection",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPairExchange",5,33⟩,⟨"SeedCore.V5.Sector.UniPairBalance",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPairIntensity",5,28⟩,⟨"SeedCore.V5.Sector.UniPairMirror",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPairMirror",5,27⟩,⟨"SeedCore.V5.Sector.OnsetSheet",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPairProjection",5,28⟩,⟨"SeedCore.V5.Sector.UniPairMirror",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPairPulse",5,34⟩,⟨"SeedCore.V5.Sector.UniPairExchange",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPairPulse",5,34⟩,⟨"SeedCore.V5.Sector.UniPairRadiation",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPairPulse",5,34⟩,⟨"SeedCore.V5.Witness.PullGridRadial",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPairPulse",5,34⟩,⟨"SeedCore.V5.Witness.UniOutside",5,21⟩,by decide,by decide⟩
]

def batch165 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.UniPairRadiation",5,29⟩,⟨"SeedCore.V5.Sector.UniPairProjection",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPairWaves",5,35⟩,⟨"SeedCore.V5.Sector.UniPairPulse",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPhase",5,29⟩,⟨"SeedCore.V5.Sector.UniPhaseAction",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniPhaseAction",5,28⟩,⟨"SeedCore.V5.Unification.UniExistence",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniRadialEnergy",5,25⟩,⟨"SeedCore.V5.Charge.UniRankSharp",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniRadialEnergy",5,25⟩,⟨"SeedCore.V5.Unification.UniFrozen",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniRadialEnergy",5,25⟩,⟨"SeedCore.V5.Unification.UniOperator",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniRadialEnergy",5,25⟩,⟨"SeedCore.V5.Unification.UniPullback",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniRadialFlow",5,30⟩,⟨"SeedCore.V5.Sector.UniLocked",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniRadialFlow",5,30⟩,⟨"SeedCore.V5.Sector.UniRadialTotal",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniRadialTotal",5,26⟩,⟨"SeedCore.V5.Sector.UniRadialEnergy",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniRadialTotal",5,26⟩,⟨"SeedCore.V5.Unification.UniReduce",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniResponses",5,38⟩,⟨"SeedCore.V5.Sector.OnsetComplete",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniResponses",5,38⟩,⟨"SeedCore.V5.Sector.UniHiggsSolutions",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniRotAlign",5,32⟩,⟨"SeedCore.V5.Sector.UniRotation",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniRotMaxwell",5,33⟩,⟨"SeedCore.V5.Sector.UniRotAlign",5,32⟩,by decide,by decide⟩
]

def batch166 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.UniRotMaxwell",5,33⟩,⟨"SeedCore.V5.Sector.UniRotSymmetry",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniRotSymmetry",5,32⟩,⟨"SeedCore.V5.Sector.UniRotation",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniRotation",5,31⟩,⟨"SeedCore.V5.Unification.UniGauge",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniRotation",5,31⟩,⟨"SeedCore.V5.Unification.UniMaxwell",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniSigns",5,38⟩,⟨"SeedCore.V5.Sector.SpinUInitial",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniSigns",5,38⟩,⟨"SeedCore.V5.Sector.SpinUSymplectic",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniSigns",5,38⟩,⟨"SeedCore.V5.Sector.UniPhase",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniSigns",5,38⟩,⟨"SeedCore.V5.Witness.PullGridJoint",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniSignsAlign",5,41⟩,⟨"SeedCore.V5.Sector.UniSignsCurrent",5,40⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniSignsAlign",5,41⟩,⟨"SeedCore.V5.Witness.PairNAlignment",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniSignsCurrent",5,40⟩,⟨"SeedCore.V5.Sector.UniSignsFixed",5,39⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniSignsFixed",5,39⟩,⟨"SeedCore.V5.Sector.UniSigns",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniSignsFrame",5,43⟩,⟨"SeedCore.V5.Sector.UniRotMaxwell",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniSignsFrame",5,43⟩,⟨"SeedCore.V5.Sector.UniSignsFull",5,42⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniSignsFull",5,42⟩,⟨"SeedCore.V5.Sector.UniSignsAlign",5,41⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniSignsPhysical",5,44⟩,⟨"SeedCore.V5.Sector.UniSignsFrame",5,43⟩,by decide,by decide⟩
]

def batch167 : List Edge := [
  ⟨⟨"SeedCore.V5.Sector.UniSignsReadout",5,45⟩,⟨"SeedCore.V5.Sector.UniSignsPhysical",5,44⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Sector.UniSignsReadout",5,45⟩,⟨"SeedCore.V5.Witness.UniSignsGrid",5,43⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.AxisFConstraint",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.AxisFFrames",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.AxisFSmall",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.AxisFSymplectic",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.AxisFTransverse",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.AxisFWide",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.AxisFZero",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.CPTestActive",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.CPTestExcitation",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.CPTestFrozen",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.CPTestJoint",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.CPTestNoExtension",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.CPTestScalar",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.CPTestSharp",5,35⟩,by decide,by decide⟩
]

def batch168 : List Edge := [
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.CPTestSigns",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.CPTestTilt",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.CPTestVariation",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.CPTestYukawa",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.JetExact",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.JetOriginTransfer",7,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.RadialUStanding",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.SpinUFeedback",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.SpinUInterference",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.SpinUNeutral",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.SpinUSharp",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.SpinUSupport",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.UniHiggsBandsResult",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.UniLockedCritical",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.UniPairWaves",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.UniRadialFlow",5,30⟩,by decide,by decide⟩
]

def batch169 : List Edge := [
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.UniResponses",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,⟨"SeedCore.V5.Sector.UniSignsPhysical",5,44⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1NeutralWitness_probe",7,18⟩,⟨"SeedCore.V5.Witness.PairNConjugation",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1NeutralWitness_probe",7,18⟩,⟨"SeedCore.V5.Witness.PairNEdge",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1NeutralWitness_probe",7,18⟩,⟨"SeedCore.V5.Witness.PairNInformation",7,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1NeutralWitness_probe",7,18⟩,⟨"SeedCore.V5.Witness.PairNInitial",7,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1NeutralWitness_probe",7,18⟩,⟨"SeedCore.V5.Witness.PairNSharp",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1NeutralWitness_probe",7,18⟩,⟨"SeedCore.V5.Witness.TwistExamples",7,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1NeutralWitness_probe",7,18⟩,⟨"SeedCore.V5.Witness.UniDuoSignal",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1NeutralWitness_probe",7,18⟩,⟨"SeedCore.V5.Witness.UniPairMatched",7,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1NeutralWitness_probe",7,18⟩,⟨"SeedCore.V5.Witness.UniWitnessCommon",7,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1Unification_probe",7,19⟩,⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1Unification_probe",7,19⟩,⟨"SeedCore.V5.Unification.B1NeutralWitness_probe",7,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1Unification_probe",7,19⟩,⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.Architecture.UniArchitecture",5,39⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.Charge.ChargeCActive",5,26⟩,by decide,by decide⟩
]

def batch170 : List Edge := [
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.Charge.ChargeCSignTwist",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.Charge.UniRepresentation",5,53⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.LiePotential.BchAResults",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.LiePotential.LieAGaussLoss",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.LiePotential.LieANoether",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.LiePotential.LieAPulse",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.LiePotential.LieARadialCriterion",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.LiePotential.LieARadialGauge",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.LiePotential.LieASeparation",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.LiePotential.LieAYukawa",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.LiePotential.UniCoverSigned",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.Sector.UniRotMaxwell",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.Unification.GrowthUContinuation",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.Unification.GrowthUFlat",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.Unification.GrowthURates",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.Unification.GrowthUSaturation",5,25⟩,by decide,by decide⟩
]

def batch171 : List Edge := [
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.Unification.GrowthUSharp",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.Unification.UniOneFlow",7,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.Unification.UniSystem",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,⟨"SeedCore.V5.Witness.UniOutside",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GaugeUAction",5,22⟩,⟨"SeedCore.V5.Unification.GaugeUFrame",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GaugeUForce",5,24⟩,⟨"SeedCore.V5.Unification.GaugeUMatter",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GaugeUFrame",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GaugeUGauss",5,23⟩,⟨"SeedCore.V5.Unification.GaugeUAction",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GaugeUMatter",5,23⟩,⟨"SeedCore.V5.Unification.GaugeUAction",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GaugeUMotion",5,25⟩,⟨"SeedCore.V5.Unification.GaugeUForce",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GaugeUMotion",5,25⟩,⟨"SeedCore.V5.Unification.GaugeUGauss",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUAcceleration",5,24⟩,⟨"SeedCore.V5.Unification.GrowthUAccelerationForce",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUAccelerationForce",5,23⟩,⟨"SeedCore.V5.Unification.GrowthUCharged",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUAccelerationForce",5,23⟩,⟨"SeedCore.V5.Unification.GrowthUVacuum",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUAmbient",5,23⟩,⟨"SeedCore.V5.Unification.GrowthUEnergy",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUAmbient",5,23⟩,⟨"SeedCore.V5.Unification.GrowthUValidity",5,21⟩,by decide,by decide⟩
]

def batch172 : List Edge := [
  ⟨⟨"SeedCore.V5.Unification.GrowthUCauchy",5,23⟩,⟨"SeedCore.V5.Unification.GrowthUEnergy",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUCauchy",5,23⟩,⟨"SeedCore.V5.Unification.GrowthUValidity",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUCharged",5,22⟩,⟨"SeedCore.V5.Unification.GrowthUMatter",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUCharged",5,22⟩,⟨"SeedCore.V5.YangMills.B1RestrictAxial",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUCoercive",5,23⟩,⟨"SeedCore.V5.Unification.GrowthUEnergy",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUCoercive",5,23⟩,⟨"SeedCore.V5.Unification.GrowthUValidity",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUCoercive",5,23⟩,⟨"SeedCore.V5.YangMills.B1YMCoercive",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUContinuation",5,25⟩,⟨"SeedCore.V5.Unification.GrowthUAmbient",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUContinuation",5,25⟩,⟨"SeedCore.V5.Unification.GrowthUFlow",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUDrift",5,23⟩,⟨"SeedCore.V5.Unification.GrowthUVacuum",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUEnergy",5,22⟩,⟨"SeedCore.V5.Unification.GrowthUMatter",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUEnergy",5,22⟩,⟨"SeedCore.V5.Unification.GrowthUMaxwell",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUFlat",5,24⟩,⟨"SeedCore.V5.Unification.GrowthUCoercive",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUFlat",5,24⟩,⟨"SeedCore.V5.Unification.GrowthUVacuum",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUFlow",5,24⟩,⟨"SeedCore.V5.Unification.GrowthUCauchy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUFlow",5,24⟩,⟨"SeedCore.V5.YangMills.B1YMHomeomorph",5,21⟩,by decide,by decide⟩
]

def batch173 : List Edge := [
  ⟨⟨"SeedCore.V5.Unification.GrowthUMatter",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUMatter",5,21⟩,⟨"SeedCore.V5.YangMills.B1YMBounds",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUMaxwell",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUMaxwell",5,21⟩,⟨"SeedCore.V5.YangMills.B1RestrictBound",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthURates",5,24⟩,⟨"SeedCore.V5.Unification.GrowthUCauchy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthURates",5,24⟩,⟨"SeedCore.V5.Unification.GrowthUCoercive",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUSaturation",5,25⟩,⟨"SeedCore.V5.Unification.GrowthUAcceleration",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUSharp",5,24⟩,⟨"SeedCore.V5.Unification.GrowthUCoercive",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUSharp",5,24⟩,⟨"SeedCore.V5.Unification.GrowthUDrift",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUVacuum",5,22⟩,⟨"SeedCore.V5.Unification.GrowthUMatter",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUVacuum",5,22⟩,⟨"SeedCore.V5.YangMills.B1YMHomogeneous",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUValidity",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.GrowthUValidity",5,21⟩,⟨"SeedCore.V5.YangMills.B1YMConservation",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.LocalF",5,22⟩,⟨"SeedCore.V5.Unification.LocalFMatter",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.LocalF",5,22⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.LocalFMatter",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩
]

def batch174 : List Edge := [
  ⟨⟨"SeedCore.V5.Unification.UniCanonicalAction",5,26⟩,⟨"SeedCore.V5.Unification.GaugeUMotion",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniCanonicalAction",5,26⟩,⟨"SeedCore.V5.Unification.UniForm",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniCanonicalAction",5,26⟩,⟨"SeedCore.V5.YangMills.B1YMMoment",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniChanging",5,30⟩,⟨"SeedCore.V5.Unification.UniGauge",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniChanging",5,30⟩,⟨"SeedCore.V5.Unification.UniNoether",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniData",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMComponents",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniData",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMCovariance",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniData",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMHamiltonian",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniData",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMNoether",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniExistence",5,27⟩,⟨"SeedCore.V5.Unification.GrowthUCauchy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniExistence",5,27⟩,⟨"SeedCore.V5.Unification.UniTrajectories",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniFlavour",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniForm",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniForm",5,21⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlux",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniFormsClosed",5,22⟩,⟨"SeedCore.V5.Unification.UniForm",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniFormsClosed",5,22⟩,⟨"SeedCore.V5.YangMills.B1YMFrame",5,16⟩,by decide,by decide⟩
]

def batch175 : List Edge := [
  ⟨⟨"SeedCore.V5.Unification.UniFrameOrigin",5,30⟩,⟨"SeedCore.V5.Unification.UniGauge",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniFrameOrigin",5,30⟩,⟨"SeedCore.V5.Unification.UniNoether",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniFramePath",5,32⟩,⟨"SeedCore.V5.Unification.UniFrameRate",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniFrameRate",5,31⟩,⟨"SeedCore.V5.Unification.UniChanging",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniFrameRate",5,31⟩,⟨"SeedCore.V5.Unification.UniFrameOrigin",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniFrameRate",5,31⟩,⟨"SeedCore.V5.Unification.UniFrames",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniFrames",5,30⟩,⟨"SeedCore.V5.Unification.UniGauge",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniFrames",5,30⟩,⟨"SeedCore.V5.Unification.UniNoether",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniFrozen",5,24⟩,⟨"SeedCore.V5.Unification.UniFlavour",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniFrozen",5,24⟩,⟨"SeedCore.V5.Unification.UniPointwise",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniFrozen",5,24⟩,⟨"SeedCore.V5.YangMills.B1YMProjection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniGauge",5,29⟩,⟨"SeedCore.V5.Unification.GaugeUMotion",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniGauge",5,29⟩,⟨"SeedCore.V5.Unification.UniGroup",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniGaugeGen",5,26⟩,⟨"SeedCore.V5.Unification.GaugeUMotion",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniGaugeGen",5,26⟩,⟨"SeedCore.V5.Unification.UniMomentR",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniGaugeGen",5,26⟩,⟨"SeedCore.V5.Unification.UniMomentSU",5,24⟩,by decide,by decide⟩
]

def batch176 : List Edge := [
  ⟨⟨"SeedCore.V5.Unification.UniGroup",5,28⟩,⟨"SeedCore.V5.Unification.UniExistence",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniGroup",5,28⟩,⟨"SeedCore.V5.YangMills.B1YMHomeomorph",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniHamilton",5,23⟩,⟨"SeedCore.V5.Unification.UniFormsClosed",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniHamilton",5,23⟩,⟨"SeedCore.V5.Unification.UniSmooth",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniHamilton",5,23⟩,⟨"SeedCore.V5.Unification.UniSpinVariation",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniHamilton",5,23⟩,⟨"SeedCore.V5.Unification.UniWork",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniInitial",5,24⟩,⟨"SeedCore.V5.Unification.UniHamilton",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniInitial",5,24⟩,⟨"SeedCore.V5.Unification.UniPointwise",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniInitial",5,24⟩,⟨"SeedCore.V5.Unification.UniVelocity",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniInitial",5,24⟩,⟨"SeedCore.V5.YangMills.B1YMHomeomorph",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniMaxwell",5,30⟩,⟨"SeedCore.V5.Sector.RadialUFrozen",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniMaxwell",5,30⟩,⟨"SeedCore.V5.Sector.UniLocked",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniMaxwell",5,30⟩,⟨"SeedCore.V5.Unification.UniFrozen",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniMomentR",5,24⟩,⟨"SeedCore.V5.Unification.UniHamilton",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniMomentR",5,24⟩,⟨"SeedCore.V5.YangMills.B1YMMomentumMap",5,21⟩,by decide,by decide⟩
]

def batch177 : List Edge := [
  ⟨⟨"SeedCore.V5.Unification.UniMomentSU",5,24⟩,⟨"SeedCore.V5.Unification.UniHamilton",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniMomentSU",5,24⟩,⟨"SeedCore.V5.YangMills.B1YMMomentumMap",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniMoving",5,33⟩,⟨"SeedCore.V5.Unification.UniFramePath",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniMoving",5,33⟩,⟨"SeedCore.V5.Unification.UniParallel",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniNoether",5,27⟩,⟨"SeedCore.V5.Unification.UniCanonicalAction",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniNoether",5,27⟩,⟨"SeedCore.V5.Unification.UniGaugeGen",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniOne",5,31⟩,⟨"SeedCore.L5_DiracMaxwellPhysics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniOne",5,31⟩,⟨"SeedCore.V5.Unification.UniMaxwell",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniOneFlow",7,1⟩,⟨"SeedCore.L7_OneFlowTrajectory",7,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniOneFlow",7,1⟩,⟨"SeedCore.V5.Unification.UniOne",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniOperator",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniParallel",5,31⟩,⟨"SeedCore.V5.Unification.UniFrames",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniParallel",5,31⟩,⟨"SeedCore.V5.Unification.UniTransport",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniPointwise",5,23⟩,⟨"SeedCore.V5.Unification.LocalF",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniPointwise",5,23⟩,⟨"SeedCore.V5.Unification.UniSmooth",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniProjection",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩
]

def batch178 : List Edge := [
  ⟨⟨"SeedCore.V5.Unification.UniPullback",5,23⟩,⟨"SeedCore.V5.Unification.UniFlavour",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniPullback",5,23⟩,⟨"SeedCore.V5.Unification.UniFormsClosed",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniPullback",5,23⟩,⟨"SeedCore.V5.YangMills.B1YMProjection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniReduce",5,24⟩,⟨"SeedCore.V5.Unification.UniHamilton",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniReduce",5,24⟩,⟨"SeedCore.V5.Unification.UniPullback",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniSmooth",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniSmooth",5,21⟩,⟨"SeedCore.V5.YangMills.B1YMRegularity",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniSpinVariation",5,22⟩,⟨"SeedCore.V5.Unification.UniOperator",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniSystem",5,34⟩,⟨"SeedCore.V5.Unification.UniFormsClosed",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniSystem",5,34⟩,⟨"SeedCore.V5.Unification.UniMoving",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniTrajectories",5,26⟩,⟨"SeedCore.V5.Unification.UniInitial",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniTrajectories",5,26⟩,⟨"SeedCore.V5.Unification.WardUGauss",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniTransport",5,1⟩,⟨"SeedCore.V5.Unification.UniDyson",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniVelocity",5,22⟩,⟨"SeedCore.V5.Unification.UniSmooth",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.UniWork",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.WardUBoson",5,24⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩
]

def batch179 : List Edge := [
  ⟨⟨"SeedCore.V5.Unification.WardUBoson",5,24⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.WardUBoson",5,24⟩,⟨"SeedCore.V5.Unification.WardUContinuity",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.WardUBoson",5,24⟩,⟨"SeedCore.V5.Unification.WardUSpin",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.WardUBoson",5,24⟩,⟨"SeedCore.V5.YangMills.B1YMHomogeneous",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.WardUContinuity",5,23⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.WardUContinuity",5,23⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.WardUContinuity",5,23⟩,⟨"SeedCore.V5.Unification.WardUSpin",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.WardUGauss",5,25⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.WardUGauss",5,25⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.WardUGauss",5,25⟩,⟨"SeedCore.V5.Unification.WardUBoson",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.WardUGauss",5,25⟩,⟨"SeedCore.V5.Unification.WardUContinuity",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.WardUGauss",5,25⟩,⟨"SeedCore.V5.Unification.WardUSpin",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.WardUSpin",5,22⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Unification.WardUSpin",5,22⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.UnifiedArchitectureV5",7,20⟩,⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.UnifiedArchitectureV5",7,20⟩,⟨"SeedCore.V5.EYMH.EYMHBirkhoff_probe",5,24⟩,by decide,by decide⟩
]

def batch180 : List Edge := [
  ⟨⟨"SeedCore.V5.UnifiedArchitectureV5",7,20⟩,⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.UnifiedArchitectureV5",7,20⟩,⟨"SeedCore.V5.Hydrogen.HydrogenHilbertFock_probe",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.UnifiedArchitectureV5",7,20⟩,⟨"SeedCore.V5.Monopole.BPSTopologicalDegree_probe",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.UnifiedArchitectureV5",7,20⟩,⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.UnifiedArchitectureV5",7,20⟩,⟨"SeedCore.V5.Unification.B1Unification_probe",7,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.UnifiedArchitectureV5",7,20⟩,⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.UnifiedArchitectureV5",7,20⟩,⟨"SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightUCurrent",5,24⟩,⟨"SeedCore.V5.Witness.LightUMatter",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightUEnergy",5,27⟩,⟨"SeedCore.V5.Witness.LightUSolution",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightUFlux",5,27⟩,⟨"SeedCore.V5.Witness.LightUSolution",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightUGrid",5,22⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightUGrid",5,22⟩,⟨"SeedCore.V5.Unification.UniFlavour",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightUGrid",5,22⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightUGrid",5,22⟩,⟨"SeedCore.V5.Witness.PairNData",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightULocal",5,25⟩,⟨"SeedCore.V5.Witness.LightUCurrent",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightULocal",5,25⟩,⟨"SeedCore.V5.Witness.LightUSpin",5,24⟩,by decide,by decide⟩
]

def batch181 : List Edge := [
  ⟨⟨"SeedCore.V5.Witness.LightUMatter",5,23⟩,⟨"SeedCore.V5.Witness.LightUGrid",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightUODE",5,23⟩,⟨"SeedCore.V5.Witness.LightUGrid",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightUSolution",5,26⟩,⟨"SeedCore.V5.Witness.LightULocal",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightUSpin",5,24⟩,⟨"SeedCore.V5.Witness.LightUMatter",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightUSpin",5,24⟩,⟨"SeedCore.V5.Witness.LightUODE",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightUWitness",5,28⟩,⟨"SeedCore.V5.Witness.LightUEnergy",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.LightUWitness",5,28⟩,⟨"SeedCore.V5.Witness.LightUFlux",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNAlignment",5,17⟩,⟨"SeedCore.V5.Witness.PairNChirality",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNAlignment",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictMixed",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNBridge",7,3⟩,⟨"SeedCore.V5.Witness.PairNAlignment",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNBridge",7,3⟩,⟨"SeedCore.V5.YangMills.B1Cap",7,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNCap",7,4⟩,⟨"SeedCore.V5.Witness.PairNBridge",7,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNCap",7,4⟩,⟨"SeedCore.V5.Witness.PairNExcitation",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNCap",7,4⟩,⟨"SeedCore.V5.Witness.PairNThreshold",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNChirality",5,12⟩,⟨"SeedCore.V5.Witness.PairNData",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNConjugation",5,14⟩,⟨"SeedCore.L5_DiscreteIntegrator",5,2⟩,by decide,by decide⟩
]

def batch182 : List Edge := [
  ⟨⟨"SeedCore.V5.Witness.PairNConjugation",5,14⟩,⟨"SeedCore.V5.Witness.PairNData",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNConjugation",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlat",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNData",5,11⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNEdge",5,17⟩,⟨"SeedCore.V5.Witness.PairNExcitation",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNEdge",5,17⟩,⟨"SeedCore.V5.Witness.PairNPlanar",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNEdge",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlat",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNExcitation",5,16⟩,⟨"SeedCore.V5.Witness.PairNSolution",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNExcitation",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNFailure",7,4⟩,⟨"SeedCore.V5.Witness.PairNBridge",7,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNFailure",7,4⟩,⟨"SeedCore.V5.Witness.PairNHuge",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNHuge",5,15⟩,⟨"SeedCore.V5.Witness.PairNSolution",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNHuge",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapEnergy",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNInformation",7,6⟩,⟨"SeedCore.V5.Witness.PairNOrbit",7,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNInformation",7,6⟩,⟨"SeedCore.V5.Witness.PairNWitness",7,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNInitial",7,4⟩,⟨"SeedCore.V5.Witness.PairNBridge",7,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNLayer",5,12⟩,⟨"SeedCore.V5.Witness.PairNData",5,11⟩,by decide,by decide⟩
]

def batch183 : List Edge := [
  ⟨⟨"SeedCore.V5.Witness.PairNLocal",5,18⟩,⟨"SeedCore.V5.Witness.PairNAlignment",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNLocal",5,18⟩,⟨"SeedCore.V5.Witness.PairNHuge",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNLocal",5,18⟩,⟨"SeedCore.V5.Witness.PairNReflectFlow",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNMirror",5,15⟩,⟨"SeedCore.V5.Witness.PairNTranslation",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNOrbit",7,5⟩,⟨"SeedCore.V5.Witness.PairNFailure",7,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNOrbit",7,5⟩,⟨"SeedCore.V5.Witness.PairNWound",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNPlanar",5,15⟩,⟨"SeedCore.V5.Witness.PairNTranslation",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNQuadratic",5,17⟩,⟨"SeedCore.V5.Witness.PairNExcitation",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNQuadratic",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapLip",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNReflectFlow",5,16⟩,⟨"SeedCore.V5.Witness.PairNMirror",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNSharp",5,18⟩,⟨"SeedCore.V5.Witness.PairNAlignment",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNSharp",5,18⟩,⟨"SeedCore.V5.Witness.PairNLayer",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNSolution",5,13⟩,⟨"SeedCore.V5.Witness.PairNChirality",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNSolution",5,13⟩,⟨"SeedCore.V5.Witness.PairNLayer",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNThreshold",5,18⟩,⟨"SeedCore.V5.Witness.PairNLayer",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNThreshold",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapFlow",5,17⟩,by decide,by decide⟩
]

def batch184 : List Edge := [
  ⟨⟨"SeedCore.V5.Witness.PairNTranslation",5,14⟩,⟨"SeedCore.V5.Witness.PairNSolution",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNUniform",7,5⟩,⟨"SeedCore.V5.Witness.PairNCap",7,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNUniform",7,5⟩,⟨"SeedCore.V5.Witness.PairNPlanar",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNWitness",7,5⟩,⟨"SeedCore.V5.Witness.PairNCap",7,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNWitness",7,5⟩,⟨"SeedCore.V5.Witness.PairNFailure",7,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNWitness",7,5⟩,⟨"SeedCore.V5.Witness.PairNLocal",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNWitness",7,5⟩,⟨"SeedCore.V5.Witness.PairNWound",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNWound",5,18⟩,⟨"SeedCore.V5.Witness.PairNHuge",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PairNWound",5,18⟩,⟨"SeedCore.V5.Witness.PairNQuadratic",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridBounds",5,36⟩,⟨"SeedCore.V5.Witness.PullGridWitness",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridCompanion",5,36⟩,⟨"SeedCore.V5.Sector.RadialUFrozen",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridCompanion",5,36⟩,⟨"SeedCore.V5.Unification.UniFrozen",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridCompanion",5,36⟩,⟨"SeedCore.V5.Witness.PullGridProbe",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridCompanion",5,36⟩,⟨"SeedCore.V5.Witness.PullGridRadial",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridDescent",5,28⟩,⟨"SeedCore.V5.Witness.PullGridMotion",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridDescent",5,28⟩,⟨"SeedCore.V5.Witness.PullGridPeriod",5,23⟩,by decide,by decide⟩
]

def batch185 : List Edge := [
  ⟨⟨"SeedCore.V5.Witness.PullGridEnergy",5,24⟩,⟨"SeedCore.V5.Unification.UniForm",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridEnergy",5,24⟩,⟨"SeedCore.V5.Witness.PullGridV4",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridFields",5,22⟩,⟨"SeedCore.V5.Witness.PullGridSites",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridJoint",5,37⟩,⟨"SeedCore.V5.Witness.PullGridBounds",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridJoint",5,37⟩,⟨"SeedCore.V5.Witness.PullGridCompanion",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridJoint",5,37⟩,⟨"SeedCore.V5.Witness.PullGridDescent",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridJoint",5,37⟩,⟨"SeedCore.V5.Witness.PullGridRates",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridLaunch",5,34⟩,⟨"SeedCore.V5.Witness.PullGridPeriod",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridLaunch",5,34⟩,⟨"SeedCore.V5.Witness.PullGridSlab",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridMotion",5,27⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridMotion",5,27⟩,⟨"SeedCore.V5.Unification.UniTrajectories",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridMotion",5,27⟩,⟨"SeedCore.V5.Witness.PullGridFields",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridPeriod",5,23⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridPeriod",5,23⟩,⟨"SeedCore.V5.Witness.PullGridFields",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridProbe",5,35⟩,⟨"SeedCore.V5.Witness.PullGridLaunch",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridProbe",5,35⟩,⟨"SeedCore.V5.YangMills.B1RestrictForces",5,13⟩,by decide,by decide⟩
]

def batch186 : List Edge := [
  ⟨⟨"SeedCore.V5.Witness.PullGridProbe",5,35⟩,⟨"SeedCore.V5.YangMills.B1RestrictHiggs",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridProbe",5,35⟩,⟨"SeedCore.V5.YangMills.B1RestrictSources",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridRadial",5,28⟩,⟨"SeedCore.V5.Sector.OnsetSystem",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridRadial",5,28⟩,⟨"SeedCore.V5.Sector.RadialU",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridRadial",5,28⟩,⟨"SeedCore.V5.Witness.PullGridMotion",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridRadial",5,28⟩,⟨"SeedCore.V5.Witness.PullGridV4",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridRates",5,36⟩,⟨"SeedCore.V5.Witness.PullGridProbe",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridSites",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridSlab",5,33⟩,⟨"SeedCore.V5.Witness.PullGridEnergy",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridSlab",5,33⟩,⟨"SeedCore.V5.Witness.PullGridMotion",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridSlab",5,33⟩,⟨"SeedCore.V5.Witness.SlabShooting",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridSlab",5,33⟩,⟨"SeedCore.V5.Witness.SlabSignal",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridSlab",5,33⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauss",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridV4",5,23⟩,⟨"SeedCore.L5_DiracMaxwellTwoSpecies",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridV4",5,23⟩,⟨"SeedCore.V5.Witness.PullGridFields",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.PullGridWitness",5,35⟩,⟨"SeedCore.V5.Witness.PullGridLaunch",5,34⟩,by decide,by decide⟩
]

def batch187 : List Edge := [
  ⟨⟨"SeedCore.V5.Witness.PullGridWitness",5,35⟩,⟨"SeedCore.V5.Witness.UniOutside",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabBound",5,31⟩,⟨"SeedCore.V5.Witness.SlabOscillator",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabBound",5,31⟩,⟨"SeedCore.V5.Witness.SlabSignal",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabBoundFaces",5,40⟩,⟨"SeedCore.V5.Witness.SlabBoundReplicas",5,39⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabBoundKinetic",5,38⟩,⟨"SeedCore.V5.Witness.PullGridJoint",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabBoundKinetic",5,38⟩,⟨"SeedCore.V5.Witness.SlabTargets",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabBoundReplicas",5,39⟩,⟨"SeedCore.V5.Witness.SlabBoundKinetic",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabCertificate",5,33⟩,⟨"SeedCore.V5.Unification.UniTrajectories",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabCertificate",5,33⟩,⟨"SeedCore.V5.Witness.SlabShooting",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabCertificate",5,33⟩,⟨"SeedCore.V5.Witness.UniOutside",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabContinuity",5,27⟩,⟨"SeedCore.V5.Witness.SlabOrbit",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabContinuity",5,27⟩,⟨"SeedCore.V5.YangMills.B1YMHomeomorph",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabCurrent",5,25⟩,⟨"SeedCore.V5.Witness.SlabDirac",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabDirac",5,24⟩,⟨"SeedCore.V5.Witness.SlabSpin",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabDouble",5,34⟩,⟨"SeedCore.V5.Unification.UniMaxwell",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabDouble",5,34⟩,⟨"SeedCore.V5.Witness.SlabCertificate",5,33⟩,by decide,by decide⟩
]

def batch188 : List Edge := [
  ⟨⟨"SeedCore.V5.Witness.SlabEnergy",5,29⟩,⟨"SeedCore.V5.Unification.UniFrozen",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabEnergy",5,29⟩,⟨"SeedCore.V5.Witness.SlabLift",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabLift",5,28⟩,⟨"SeedCore.V5.Witness.SlabWorld",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabOrbit",5,26⟩,⟨"SeedCore.V5.Unification.UniProjection",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabOrbit",5,26⟩,⟨"SeedCore.V5.Witness.SlabCurrent",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabOscillator",5,27⟩,⟨"SeedCore.V5.Witness.SlabOrbit",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabShooting",5,32⟩,⟨"SeedCore.V5.Witness.SlabBound",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabShooting",5,32⟩,⟨"SeedCore.V5.Witness.SlabContinuity",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabSignal",5,30⟩,⟨"SeedCore.V5.Witness.SlabEnergy",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabSignal",5,30⟩,⟨"SeedCore.V5.Witness.UniPulse",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabSpin",5,23⟩,⟨"SeedCore.V5.Unification.UniFlavour",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabSpin",5,23⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabSpin",5,23⟩,⟨"SeedCore.V5.Witness.LightUGrid",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabTargets",5,35⟩,⟨"SeedCore.V5.Witness.LightUWitness",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabTargets",5,35⟩,⟨"SeedCore.V5.Witness.SlabDouble",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabWorld",5,27⟩,⟨"SeedCore.V5.Unification.UniPointwise",5,23⟩,by decide,by decide⟩
]

def batch189 : List Edge := [
  ⟨⟨"SeedCore.V5.Witness.SlabWorld",5,27⟩,⟨"SeedCore.V5.Witness.SlabOrbit",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.SlabWorld",5,27⟩,⟨"SeedCore.V5.YangMills.B1YMProjection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistAlignment",5,27⟩,⟨"SeedCore.V5.Witness.PairNAlignment",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistAlignment",5,27⟩,⟨"SeedCore.V5.Witness.TwistParticle",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistAscent",5,28⟩,⟨"SeedCore.V5.Witness.TwistBarriers",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistBarriers",5,27⟩,⟨"SeedCore.V5.Witness.TwistShape",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistCompact",7,11⟩,⟨"SeedCore.V5.Witness.TwistEvolution",7,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistCompact",7,11⟩,⟨"SeedCore.V5.Witness.UniWitnessLimits",7,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistCurrent",5,27⟩,⟨"SeedCore.V5.Witness.TwistParticle",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistEnergy",5,25⟩,⟨"SeedCore.V5.Sector.OnsetJet",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistEnergy",5,25⟩,⟨"SeedCore.V5.Witness.TwistODE",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistEnvelope",5,30⟩,⟨"SeedCore.V5.Witness.TwistThreshold",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistEvolution",7,5⟩,⟨"SeedCore.V5.Witness.TwistLaw",7,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistEvolution",7,5⟩,⟨"SeedCore.V5.Witness.TwistTotals",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistExamples",7,13⟩,⟨"SeedCore.V5.Witness.TwistWitness",7,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistField",5,30⟩,⟨"SeedCore.V5.Witness.TwistMaxwell",5,29⟩,by decide,by decide⟩
]

def batch190 : List Edge := [
  ⟨⟨"SeedCore.V5.Witness.TwistField",5,30⟩,⟨"SeedCore.V5.Witness.UniOutside",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistGrid",5,24⟩,⟨"SeedCore.V5.Unification.UniFlavour",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistGrid",5,24⟩,⟨"SeedCore.V5.Witness.PullGridPeriod",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistLaw",7,4⟩,⟨"SeedCore.V5.Witness.PairNBridge",7,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistLaw",7,4⟩,⟨"SeedCore.V5.Witness.TwistAlignment",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistLaw",7,4⟩,⟨"SeedCore.V5.Witness.TwistMaxwell",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistMaxwell",5,29⟩,⟨"SeedCore.V5.Witness.TwistEnergy",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistMaxwell",5,29⟩,⟨"SeedCore.V5.Witness.TwistTime",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistODE",5,24⟩,⟨"SeedCore.V5.Unification.UniFlavour",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistODE",5,24⟩,⟨"SeedCore.V5.Witness.PullGridPeriod",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistODE",5,24⟩,⟨"SeedCore.V5.YangMills.B1YMPicard",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistParticle",5,26⟩,⟨"SeedCore.V5.Witness.TwistPhase",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistPhase",5,25⟩,⟨"SeedCore.V5.Witness.TwistGrid",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistPhase",5,25⟩,⟨"SeedCore.V5.Witness.TwistODE",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistRange",5,31⟩,⟨"SeedCore.V5.Witness.TwistEnvelope",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistRange",5,31⟩,⟨"SeedCore.V5.Witness.TwistField",5,30⟩,by decide,by decide⟩
]

def batch191 : List Edge := [
  ⟨⟨"SeedCore.V5.Witness.TwistShape",5,26⟩,⟨"SeedCore.V5.Witness.TwistEnergy",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistSpectrum",5,27⟩,⟨"SeedCore.V5.Witness.TwistParticle",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistStrong",5,32⟩,⟨"SeedCore.V5.Witness.TwistRange",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistThreshold",5,29⟩,⟨"SeedCore.V5.Witness.TwistAscent",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistTime",5,28⟩,⟨"SeedCore.V5.Witness.TwistCurrent",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistTime",5,28⟩,⟨"SeedCore.V5.Witness.TwistSpectrum",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistTotals",5,34⟩,⟨"SeedCore.V5.Sector.UniRotMaxwell",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistTotals",5,34⟩,⟨"SeedCore.V5.Witness.TwistField",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistWitness",7,12⟩,⟨"SeedCore.V5.Witness.TwistCompact",7,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.TwistWitness",7,12⟩,⟨"SeedCore.V5.Witness.TwistStrong",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniDuo",5,29⟩,⟨"SeedCore.V5.Sector.SpinUInitial",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniDuo",5,29⟩,⟨"SeedCore.V5.Unification.UniTrajectories",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniDuo",5,29⟩,⟨"SeedCore.V5.Witness.LightUWitness",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniDuoSignal",5,30⟩,⟨"SeedCore.V5.Witness.UniDuo",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniDuoSignal",5,30⟩,⟨"SeedCore.V5.Witness.UniOutside",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniDuoSignal",5,30⟩,⟨"SeedCore.V5.Witness.UniPulse",5,21⟩,by decide,by decide⟩
]

def batch192 : List Edge := [
  ⟨⟨"SeedCore.V5.Witness.UniOutside",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniOutside",5,21⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapEnergy",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniOutside",5,21⟩,⟨"SeedCore.V5.YangMills.B1RestrictWilson",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniPairMatched",7,7⟩,⟨"SeedCore.V5.Witness.UniPairSupport",7,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniPairSupport",7,6⟩,⟨"SeedCore.V5.Unification.UniMaxwell",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniPairSupport",7,6⟩,⟨"SeedCore.V5.Witness.PairNUniform",7,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniPairSupport",7,6⟩,⟨"SeedCore.V5.Witness.PairNWitness",7,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniPairSupport",7,6⟩,⟨"SeedCore.V5.Witness.UniOutside",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniPulse",5,21⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniSignsCommon",7,4⟩,⟨"SeedCore.V5.Witness.PairNBridge",7,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniSignsCommon",7,4⟩,⟨"SeedCore.V5.Witness.SlabBoundFaces",5,40⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniSignsCommon",7,4⟩,⟨"SeedCore.V5.Witness.UniSignsLaunch",5,44⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniSignsComparison",7,5⟩,⟨"SeedCore.V5.Witness.UniSignsCommon",7,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniSignsExperiments",7,6⟩,⟨"SeedCore.V5.Witness.UniSignsComparison",7,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniSignsExperiments",7,6⟩,⟨"SeedCore.V5.Witness.UniSignsImaging",5,46⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniSignsGrid",5,43⟩,⟨"SeedCore.V5.Sector.UniSignsFull",5,42⟩,by decide,by decide⟩
]

def batch193 : List Edge := [
  ⟨⟨"SeedCore.V5.Witness.UniSignsImaging",5,46⟩,⟨"SeedCore.V5.Sector.UniSignsReadout",5,45⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniSignsLaunch",5,44⟩,⟨"SeedCore.V5.Witness.LightUWitness",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniSignsLaunch",5,44⟩,⟨"SeedCore.V5.Witness.UniSignsGrid",5,43⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniSignsResults",7,7⟩,⟨"SeedCore.V5.Witness.UniSignsExperiments",7,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniWitnessBoth",7,11⟩,⟨"SeedCore.V5.Witness.UniWitnessLimits",7,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniWitnessCommon",7,17⟩,⟨"SeedCore.V5.Unification.UniSystem",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniWitnessCommon",7,17⟩,⟨"SeedCore.V5.Witness.UniWitnessPreset",7,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniWitnessExplicit",7,14⟩,⟨"SeedCore.V5.Witness.UniWitnessTrain",7,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniWitnessFields",7,8⟩,⟨"SeedCore.V5.Witness.UniSignsResults",7,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniWitnessLimits",7,10⟩,⟨"SeedCore.V5.Witness.UniWitnessOrbit",7,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniWitnessOrbit",7,9⟩,⟨"SeedCore.V5.Witness.UniWitnessFields",7,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniWitnessPreset",7,16⟩,⟨"SeedCore.V5.Witness.UniWitnessSweep",7,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniWitnessSweep",7,15⟩,⟨"SeedCore.V5.Witness.UniWitnessExplicit",7,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniWitnessTrain",7,13⟩,⟨"SeedCore.V5.Witness.UniWitnessWindow",7,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Witness.UniWitnessWindow",7,12⟩,⟨"SeedCore.V5.Witness.UniWitnessBoth",7,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Cap",7,2⟩,⟨"SeedCore.V5.YangMills.B1GeneralFlow",5,28⟩,by decide,by decide⟩
]

def batch194 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1Cap",7,2⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapGlobal",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Cap",7,2⟩,⟨"SeedCore.V5.YangMills.B1Trajectory",7,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Charged",5,23⟩,⟨"SeedCore.V5.YangMills.B1Lift",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Charged",5,23⟩,⟨"SeedCore.V5.YangMills.B1RescaledGauss",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Charged",5,23⟩,⟨"SeedCore.V5.YangMills.B1Scale",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1ChargedAxis",5,24⟩,⟨"SeedCore.V5.YangMills.B1Charged",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1ChargedAxis",5,24⟩,⟨"SeedCore.V5.YangMills.B1RestrictCentre",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1ChargedAxis",5,24⟩,⟨"SeedCore.V5.YangMills.B1RestrictCriterion",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Comparison",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Comparison",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMDynamics",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Equivalent",5,18⟩,⟨"SeedCore.V5.YangMills.B1Rate",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Gauss",5,21⟩,⟨"SeedCore.V5.YangMills.B1Comparison",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Gauss",5,21⟩,⟨"SeedCore.V5.YangMills.B1YMFlow",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1GeneralEquation",5,26⟩,⟨"SeedCore.V5.YangMills.B1GeneralRate",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1GeneralFlow",5,28⟩,⟨"SeedCore.V5.YangMills.B1GeneralEquation",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1GeneralFlow",5,28⟩,⟨"SeedCore.V5.YangMills.B1GeneralRegular",5,26⟩,by decide,by decide⟩
]

def batch195 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1GeneralFlow",5,28⟩,⟨"SeedCore.V5.YangMills.B1ModifiedSymmetry",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1GeneralRate",5,25⟩,⟨"SeedCore.V5.YangMills.B1GeneralScale",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1GeneralRate",5,25⟩,⟨"SeedCore.V5.YangMills.B1Perturbation",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1GeneralRegular",5,26⟩,⟨"SeedCore.V5.YangMills.B1GeneralRate",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1GeneralRegular",5,26⟩,⟨"SeedCore.V5.YangMills.B1ModifiedHamilton",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1GeneralRegular",5,26⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapRegular",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1GeneralRegular",5,26⟩,⟨"SeedCore.V5.YangMills.B1RestrictGaugeEnergy",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1GeneralScale",5,24⟩,⟨"SeedCore.V5.YangMills.B1Charged",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Lift",5,21⟩,⟨"SeedCore.V5.YangMills.B1Equivalent",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Lift",5,21⟩,⟨"SeedCore.V5.YangMills.B1RestrictPlus",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Lift",5,21⟩,⟨"SeedCore.V5.YangMills.B1YMFlow",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1ModifiedEnergy",5,25⟩,⟨"SeedCore.V5.YangMills.B1Perturbation",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1ModifiedFlow",5,26⟩,⟨"SeedCore.V5.YangMills.B1ModifiedEnergy",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1ModifiedHamilton",5,25⟩,⟨"SeedCore.V5.YangMills.B1Perturbation",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1ModifiedSymmetry",5,27⟩,⟨"SeedCore.V5.YangMills.B1ModifiedFlow",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1ModifiedSymmetry",5,27⟩,⟨"SeedCore.V5.YangMills.B1ModifiedHamilton",5,25⟩,by decide,by decide⟩
]

def batch196 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1Perturbation",5,24⟩,⟨"SeedCore.V5.YangMills.B1Charged",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Perturbation",5,24⟩,⟨"SeedCore.V5.YangMills.B1Windows",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Perturbation",5,24⟩,⟨"SeedCore.V5.YangMills.B1YMSystem",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Rate",5,17⟩,⟨"SeedCore.V5.YangMills.B1Comparison",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RescaledGauss",5,22⟩,⟨"SeedCore.V5.YangMills.B1Gauss",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RescaledGauss",5,22⟩,⟨"SeedCore.V5.YangMills.B1Units",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictAxial",5,11⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictAxial",5,11⟩,⟨"SeedCore.V5.YangMills.B1RestrictColour",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictBackground",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictCoordinates",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictBackground",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictPlus",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictBackground",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictWard",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictBalanced",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictAxial",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictBalanced",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictChiral",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictBalanced",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictComponents",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictBalanced",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictBianchi",5,1⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩
]

def batch197 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictBianchi",5,1⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlux",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictBound",5,11⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictBranch",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictBound",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictBranch",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictConservation",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictBranch",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictCut",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictBranch",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipal",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictC11",5,10⟩,⟨"SeedCore.V5.YangMills.B1RestrictTraceSmooth",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCanonical",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauss",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCanonical",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictHiggs",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCanonical",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictPlaquette",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCanonical",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictSpin",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCap",5,1⟩,⟨"SeedCore.V5.YangMills.B1RestrictAngle",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCapEnergy",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictCanonical",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCapEnergy",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapShape",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCapFlow",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictBranch",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCapFlow",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapEnergy",5,14⟩,by decide,by decide⟩
]

def batch198 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCapGlobal",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapFlow",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCapGlobal",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCapGlobal",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictPlus",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCapGlobal",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipalLift",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCapGlobal",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictTraceSmooth",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCapLip",5,2⟩,⟨"SeedCore.V5.YangMills.B1RestrictCap",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCapRegular",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictC11",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCapRegular",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapEnergy",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCapRegular",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapLip",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCapShape",5,2⟩,⟨"SeedCore.V5.YangMills.B1RestrictCap",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCentre",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictCut",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCentre",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictChiral",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictOneFlow",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCoherent",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictBackground",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCoherent",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictExamples",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCoherent",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauge",5,15⟩,by decide,by decide⟩
]

def batch199 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictColour",5,10⟩,⟨"SeedCore.L5_JRCurrent",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCompact",5,10⟩,⟨"SeedCore.L5_JRCurrent",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictComponents",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictWard",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictConservation",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCoordinates",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictEscape",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCoordinates",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictTraceSmooth",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCriterion",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlat",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCriterion",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCriterion",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictMixed",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCube",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipalChart",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCube",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictWinding",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCubeFlow",5,20⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapFlow",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCubeFlow",5,20⟩,⟨"SeedCore.V5.YangMills.B1RestrictCentre",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCubeFlow",5,20⟩,⟨"SeedCore.V5.YangMills.B1RestrictCube",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCubeFlow",5,20⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipalLift",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCut",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauss",5,11⟩,by decide,by decide⟩
]

def batch200 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCut",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictNoGo",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictCut",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictTangent",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictDelay",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictDelay",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictDelay",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictOscillationFlow",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictLayer",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictNoGo",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictEnvelope",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictCut",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictEnvelope",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipal",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictEscape",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictCanonical",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictEscape",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictEscape",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictRigidity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictEscape",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictWitness",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictEstimate",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictBound",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictEstimate",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictWilson",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictExamples",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,by decide,by decide⟩
]

def batch201 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictExamples",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictNeutral",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictExamples",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictWitness",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictField",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictReconstruction",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictField",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictVelocity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictField",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictWilson",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictFieldCauchy",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictField",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictFieldCauchy",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictOneFlow",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictFlat",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictHamilton",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictFlatLift",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictTransport",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictFlatLift",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictVelocity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictFlux",5,0⟩,⟨"SeedCore.L4_DiracWilsonConservation",4,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictForces",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictPlaquette",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictFramed",5,21⟩,⟨"SeedCore.V5.YangMills.B1RestrictBackground",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictFramed",5,21⟩,⟨"SeedCore.V5.YangMills.B1RestrictGaugeMotion",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictFramed",5,21⟩,⟨"SeedCore.V5.YangMills.B1RestrictStrong",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictFrozen",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlatLift",5,13⟩,by decide,by decide⟩
]

def batch202 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictFrozen",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictFrozen",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictRigidity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictFrozen",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictWard",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictGauge",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictCanonical",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictGauge",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictWard",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictGaugeEnergy",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapEnergy",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictGaugeEnergy",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauge",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictGaugeEnergy",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipal",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictGaugeMotion",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictGaugeEnergy",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictGaugeMotion",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictGaugeVelocity",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictGaugeVelocity",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauge",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictGauss",5,11⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictGauss",5,11⟩,⟨"SeedCore.V5.YangMills.B1RestrictColour",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictHamilton",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictSpin",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictHamilton",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictWilson",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictHiggs",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictColour",5,10⟩,by decide,by decide⟩
]

def batch203 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictHiggs",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictTangent",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictHomogeneous",5,11⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictLayer",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlat",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictLayer",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictOneFlow",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictCanonical",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictForces",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictHamilton",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictVelocity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictMatterSmooth",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictRegular",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictMixed",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictComponents",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictMultiplicity",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictBound",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictMultiplicity",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictProjection",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictNeutral",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauss",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictNeutral",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictSources",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictNoGo",5,11⟩,⟨"SeedCore.V5.YangMills.B1RestrictCompact",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictNoGo",5,11⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlux",5,0⟩,by decide,by decide⟩
]

def batch204 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictOneFlow",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictHamilton",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictOscillation",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictMixed",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictOscillationFlow",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictAxial",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictOscillationFlow",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictOscillation",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPlaquette",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictColour",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPlaquette",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictTangent",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPlaquette",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictWilson",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPlus",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictHomogeneous",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPlus",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPlus",5,15⟩,⟨"SeedCore.V5.YangMills.B1RestrictOneFlow",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPrincipal",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictAngle",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPrincipal",5,13⟩,⟨"SeedCore.V5.YangMills.B1RestrictPlaquette",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPrincipalChart",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictReconstruction",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPrincipalChart",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictSharp",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPrincipalFlow",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictBranch",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPrincipalFlow",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,by decide,by decide⟩
]

def batch205 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPrincipalFlow",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictPlus",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPrincipalFlow",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictWard",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPrincipalLift",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictFrozen",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPrincipalLift",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictReconstruction",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictPrincipalLift",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictSharp",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictProjection",5,12⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictProjection",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictNoGo",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictReconstruction",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictBianchi",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictReconstruction",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictCompact",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictReconstruction",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlatLift",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictReconstruction",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipal",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictReconstruction",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictProjection",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictRegular",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictCanonical",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictRegular",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictTraceSmooth",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictRigidity",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauss",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictRigidity",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictTangent",5,11⟩,by decide,by decide⟩
]

def batch206 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictSharp",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictBranch",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictSharp",5,17⟩,⟨"SeedCore.V5.YangMills.B1RestrictEnvelope",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictSources",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictColour",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictSources",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictTangent",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictSpin",5,11⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictStrong",5,20⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapGlobal",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictStrong",5,20⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapRegular",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictStrong",5,20⟩,⟨"SeedCore.V5.YangMills.B1RestrictCriterion",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictStrong",5,20⟩,⟨"SeedCore.V5.YangMills.B1RestrictUnique",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictTangent",5,11⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictTopological",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictCentre",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictTopological",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipalChart",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictTopological",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictWinding",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictTraceSmooth",5,9⟩,⟨"SeedCore.V5.YangMills.B1RestrictWilson",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictTransport",5,8⟩,⟨"SeedCore.L5_HopfEmbedding",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictUnbounded",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictCut",5,12⟩,by decide,by decide⟩
]

def batch207 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictUnbounded",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictMultiplicity",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictUnique",5,19⟩,⟨"SeedCore.V5.YangMills.B1RestrictVector",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictVector",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictC11",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictVector",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictCoordinates",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictVector",5,18⟩,⟨"SeedCore.V5.YangMills.B1RestrictMatterSmooth",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictVelocity",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauss",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictVelocity",5,12⟩,⟨"SeedCore.V5.YangMills.B1RestrictTangent",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictWard",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictForces",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictWard",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauss",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictWard",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictHiggs",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictWilson",5,8⟩,⟨"SeedCore.L5_HopfEmbedding",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictWilson",5,8⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlux",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictWinding",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipal",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictWinding",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictTransport",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictWitness",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlat",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictWitness",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictForces",5,13⟩,by decide,by decide⟩
]

def batch208 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictWitness",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauss",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictWitness",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictHiggs",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictWitness",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictProjection",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1RestrictWitness",5,14⟩,⟨"SeedCore.V5.YangMills.B1RestrictSources",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Scale",5,17⟩,⟨"SeedCore.V5.YangMills.B1Comparison",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Scale",5,17⟩,⟨"SeedCore.V5.YangMills.B1Units",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Trajectory",7,1⟩,⟨"SeedCore.L7_OneFlowTrajectory",7,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Trajectory",7,1⟩,⟨"SeedCore.V5.YangMills.B1ChargedAxis",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Trajectory",7,1⟩,⟨"SeedCore.V5.YangMills.B1RestrictOneFlow",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Units",5,16⟩,⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Units",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMDynamics",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Windows",5,11⟩,⟨"SeedCore.V5.YangMills.B1RestrictC11",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1Windows",5,11⟩,⟨"SeedCore.V5.YangMills.B1YMPicard",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMBounds",5,17⟩,⟨"SeedCore.V5.YangMills.B1YMConservation",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMBounds",5,17⟩,⟨"SeedCore.V5.YangMills.B1YMCoupling",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMBounds",5,17⟩,⟨"SeedCore.V5.YangMills.B1YMRegularity",5,16⟩,by decide,by decide⟩
]

def batch209 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1YMCanonical",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMJR",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMCanonical",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMVariation",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMCoercive",5,18⟩,⟨"SeedCore.V5.YangMills.B1YMBounds",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMColor",5,11⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMComponents",5,18⟩,⟨"SeedCore.V5.YangMills.B1YMElectricForce",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMComponents",5,18⟩,⟨"SeedCore.V5.YangMills.B1YMHiggsForce",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMConservation",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMDynamics",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMConservation",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMPicard",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMCoupling",5,14⟩,⟨"SeedCore.V5.YangMills.B1YMJR",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMCovariance",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMDynamics",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMCovariance",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMGauge",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMDynamics",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMEnergy",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMDynamics",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMKinematics",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMElectricForce",5,17⟩,⟨"SeedCore.V5.YangMills.B1YMMagnetic",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMElectricForce",5,17⟩,⟨"SeedCore.V5.YangMills.B1YMSources",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMElectricForce",5,17⟩,⟨"SeedCore.V5.YangMills.B1YMSpatial",5,15⟩,by decide,by decide⟩
]

def batch210 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1YMEnergy",5,14⟩,⟨"SeedCore.V5.YangMills.B1YMJR",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMFeedback",5,21⟩,⟨"SeedCore.V5.YangMills.B1YMComponents",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMFeedback",5,21⟩,⟨"SeedCore.V5.YangMills.B1YMFlow",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMFeedback",5,21⟩,⟨"SeedCore.V5.YangMills.B1YMSpinData",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMFlow",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMBounds",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMFlow",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMCovariance",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMFlow",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMNoether",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMFlow",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMSources",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMFlux",5,18⟩,⟨"SeedCore.V5.YangMills.B1YMGauss",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMFlux",5,18⟩,⟨"SeedCore.V5.YangMills.B1YMOrbit",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMFrame",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMCanonical",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMGauge",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMEnergy",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMGauge",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMKinematics",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMGauss",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMCoupling",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMGauss",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMGauge",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMHamiltonian",5,17⟩,⟨"SeedCore.V5.YangMills.B1YMCanonical",5,15⟩,by decide,by decide⟩
]

def batch211 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1YMHamiltonian",5,17⟩,⟨"SeedCore.V5.YangMills.B1YMConservation",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMHiggsForce",5,17⟩,⟨"SeedCore.V5.YangMills.B1YMSources",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMHiggsForce",5,17⟩,⟨"SeedCore.V5.YangMills.B1YMSpatial",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMHomeomorph",5,21⟩,⟨"SeedCore.V5.YangMills.B1YMFlow",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMHomeomorph",5,21⟩,⟨"SeedCore.V5.YangMills.B1YMStability",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMHomogeneous",5,19⟩,⟨"SeedCore.V5.YangMills.B1YMComponents",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMHomogeneous",5,19⟩,⟨"SeedCore.V5.YangMills.B1YMGauss",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMJR",5,13⟩,⟨"SeedCore.V5.YangMills.B1YMMetric",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMKinematics",5,13⟩,⟨"SeedCore.V5.YangMills.B1YMMetric",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMKinematics",5,13⟩,⟨"SeedCore.V5.YangMills.B1YMTransport",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMMagnetic",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMProbes",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMMagnetic",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMWilson",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMMetric",5,12⟩,⟨"SeedCore.V5.YangMills.B1YMColor",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMMoment",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMCanonical",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMMoment",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMCovariance",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMMoment",5,20⟩,⟨"SeedCore.V5.YangMills.B1YMNoether",5,19⟩,by decide,by decide⟩
]

def batch212 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1YMMomentumMap",5,21⟩,⟨"SeedCore.V5.YangMills.B1YMElectricForce",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMMomentumMap",5,21⟩,⟨"SeedCore.V5.YangMills.B1YMHamiltonian",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMMomentumMap",5,21⟩,⟨"SeedCore.V5.YangMills.B1YMMoment",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMNoether",5,19⟩,⟨"SeedCore.V5.YangMills.B1YMFlux",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMOrbit",5,17⟩,⟨"SeedCore.V5.YangMills.B1YMConservation",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMOrbit",5,17⟩,⟨"SeedCore.V5.YangMills.B1YMGauge",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMProbes",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMCoupling",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMProbes",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMKinematics",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMProjection",5,19⟩,⟨"SeedCore.V5.YangMills.B1YMFlux",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMProjection",5,19⟩,⟨"SeedCore.V5.YangMills.B1YMSources",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMRegularity",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMDynamics",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMSources",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMDynamics",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMSources",5,16⟩,⟨"SeedCore.V5.YangMills.B1YMProbes",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMSpatial",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMEnergy",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMSpatial",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMTransport",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMSpinData",5,12⟩,⟨"SeedCore.V5.YangMills.B1YMColor",5,11⟩,by decide,by decide⟩
]

def batch213 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.B1YMStability",5,1⟩,⟨"SeedCore.V5.YangMills.B1YMPicard",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMSystem",5,22⟩,⟨"SeedCore.V5.YangMills.B1YMCoercive",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMSystem",5,22⟩,⟨"SeedCore.V5.YangMills.B1YMFeedback",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMSystem",5,22⟩,⟨"SeedCore.V5.YangMills.B1YMFrame",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMSystem",5,22⟩,⟨"SeedCore.V5.YangMills.B1YMHomeomorph",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMSystem",5,22⟩,⟨"SeedCore.V5.YangMills.B1YMHomogeneous",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMSystem",5,22⟩,⟨"SeedCore.V5.YangMills.B1YMMomentumMap",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMSystem",5,22⟩,⟨"SeedCore.V5.YangMills.B1YMProjection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMSystem",5,22⟩,⟨"SeedCore.V5.YangMills.B1YMTilt",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMTilt",5,17⟩,⟨"SeedCore.V5.YangMills.B1YMMagnetic",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMTransport",5,12⟩,⟨"SeedCore.V5.YangMills.B1YMColor",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMVariation",5,14⟩,⟨"SeedCore.V5.YangMills.B1YMKinematics",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMWilson",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMEnergy",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.B1YMWilson",5,15⟩,⟨"SeedCore.V5.YangMills.B1YMTransport",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,⟨"SeedCore.V5.YangMills.B1Cap",7,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,⟨"SeedCore.V5.YangMills.B1RestrictBalanced",5,16⟩,by decide,by decide⟩
]

def batch214 : List Edge := [
  ⟨⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,⟨"SeedCore.V5.YangMills.B1RestrictCoherent",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,⟨"SeedCore.V5.YangMills.B1RestrictCubeFlow",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,⟨"SeedCore.V5.YangMills.B1RestrictDelay",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,⟨"SeedCore.V5.YangMills.B1RestrictEstimate",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,⟨"SeedCore.V5.YangMills.B1RestrictFieldCauchy",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,⟨"SeedCore.V5.YangMills.B1RestrictFramed",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipalFlow",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,⟨"SeedCore.V5.YangMills.B1RestrictTopological",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,⟨"SeedCore.V5.YangMills.B1RestrictUnbounded",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,⟨"SeedCore.V5.Yukawa.B2Scalar",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Yukawa.B2Scalar",5,9⟩,⟨"SeedCore.L5_JRChiralReduction",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Analytic",5,8⟩,⟨"SeedCore.V5.Rellich.B7RelAction",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Analytic",5,8⟩,⟨"SeedCore.V5.Zeeman.B7Applied",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Applied",5,7⟩,⟨"SeedCore.V5.Rellich.B7RelNormalization",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Applied",5,7⟩,⟨"SeedCore.V5.Zeeman.B7WilsonBounds",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Applied",5,7⟩,⟨"SeedCore.V5.Zeeman.B7WilsonSimpleUnit",5,6⟩,by decide,by decide⟩
]

def batch215 : List Edge := [
  ⟨⟨"SeedCore.V5.Zeeman.B7Bond",5,19⟩,⟨"SeedCore.L5_JRCurrent",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Bond",5,19⟩,⟨"SeedCore.L5_SpinorLLLAndChiralHF",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Color",5,23⟩,⟨"SeedCore.V5.Zeeman.B7Shift",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Color",5,23⟩,⟨"SeedCore.V5.Zeeman.B7SimpleJR",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Curved",5,20⟩,⟨"SeedCore.L5_JRChiralReduction",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Curved",5,20⟩,⟨"SeedCore.V5.Zeeman.B7Field",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Dual",5,9⟩,⟨"SeedCore.V5.Zeeman.B7Analytic",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Even",5,21⟩,⟨"SeedCore.L5_JRCurrent",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Even",5,21⟩,⟨"SeedCore.V5.Zeeman.B7Curved",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Even",5,21⟩,⟨"SeedCore.V5.Zeeman.B7Reflection",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Field",5,19⟩,⟨"SeedCore.L5_SpinorLLLAndChiralHF",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Field",5,19⟩,⟨"SeedCore.V5.Rellich.B7RelAction",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Reflection",5,18⟩,⟨"SeedCore.V5.Zeeman.B7Reversal",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Reversal",5,17⟩,⟨"SeedCore.L5_CurvedJRAndLandauG2",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Shift",5,22⟩,⟨"SeedCore.V5.Zeeman.B7Bond",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Shift",5,22⟩,⟨"SeedCore.V5.Zeeman.B7Even",5,21⟩,by decide,by decide⟩
]

def batch216 : List Edge := [
  ⟨⟨"SeedCore.V5.Zeeman.B7SimpleJR",5,21⟩,⟨"SeedCore.V5.Zeeman.B7Curved",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7SimpleJR",5,21⟩,⟨"SeedCore.V5.Zeeman.B7Triplet",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Triplet",5,19⟩,⟨"SeedCore.L0_SU2Characterization",0,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7Triplet",5,19⟩,⟨"SeedCore.L5_SpinorLLLAndChiralHF",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonAlternation",5,1⟩,⟨"SeedCore.V5.Zeeman.B7WilsonBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonBand",5,4⟩,⟨"SeedCore.V5.Zeeman.B7WilsonBranchBand",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonBand",5,4⟩,⟨"SeedCore.V5.Zeeman.B7WilsonEdges",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonBand",5,4⟩,⟨"SeedCore.V5.Zeeman.B7WilsonHF",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonBase",5,0⟩,⟨"SeedCore.L4_DiracWilsonConservation",4,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonBounds",5,3⟩,⟨"SeedCore.V5.Zeeman.B7WilsonHF",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonBranchBand",5,3⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFreeSplit",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonCorners",5,6⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFreeSpectrum",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonCounterexamples",5,5⟩,⟨"SeedCore.V5.Zeeman.B7WilsonDegeneracy",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonCounterexamples",5,5⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFreeNoGo",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonCounterexamples",5,5⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFreeSplit",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonCurrent",5,3⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩
]

def batch217 : List Edge := [
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonCurrent",5,3⟩,⟨"SeedCore.V5.Zeeman.B7WilsonHF",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonDegeneracy",5,4⟩,⟨"SeedCore.L4_DiracKramersAndWilsonSelection",4,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonDegeneracy",5,4⟩,⟨"SeedCore.V5.Zeeman.B7WilsonModes",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonDegeneracy",5,4⟩,⟨"SeedCore.V5.Zeeman.B7WilsonOperator",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonDeriv",5,1⟩,⟨"SeedCore.V5.Zeeman.B7WilsonBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonEdges",5,2⟩,⟨"SeedCore.L4_ClockDiracWilson",4,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonEdges",5,2⟩,⟨"SeedCore.V5.Zeeman.B7WilsonMatrix",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonEdges",5,2⟩,⟨"SeedCore.V5.Zeeman.B7WilsonModes",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonFluxNecessity",5,7⟩,⟨"SeedCore.V5.Zeeman.B7WilsonAlternation",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonFluxNecessity",5,7⟩,⟨"SeedCore.V5.Zeeman.B7WilsonCorners",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonFormula",5,3⟩,⟨"SeedCore.V5.Zeeman.B7WilsonHF",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonFree",5,2⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonFree",5,2⟩,⟨"SeedCore.V5.Zeeman.B7WilsonModes",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonFreeFlux",5,8⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFluxNecessity",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonFreeFlux",5,8⟩,⟨"SeedCore.V5.Zeeman.B7WilsonPlanes",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonFreeNoGo",5,3⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFree",5,2⟩,by decide,by decide⟩
]

def batch218 : List Edge := [
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonFreeNoGo",5,3⟩,⟨"SeedCore.V5.Zeeman.B7WilsonHF",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonFreeSpectrum",5,5⟩,⟨"SeedCore.V5.Zeeman.B7WilsonCurrent",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonFreeSpectrum",5,5⟩,⟨"SeedCore.V5.Zeeman.B7WilsonEdges",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonFreeSpectrum",5,5⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFreeNoGo",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonFreeSpectrum",5,5⟩,⟨"SeedCore.V5.Zeeman.B7WilsonTranslation",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonFreeSplit",5,2⟩,⟨"SeedCore.V5.Zeeman.B7WilsonModes",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonGauge",5,9⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFreeFlux",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonHF",5,2⟩,⟨"SeedCore.V5.Zeeman.B7WilsonDeriv",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonHF",5,2⟩,⟨"SeedCore.V5.Zeeman.B7WilsonMatrix",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonHilbert",5,4⟩,⟨"SeedCore.V5.Zeeman.B7WilsonOperator",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonMatrix",5,1⟩,⟨"SeedCore.V5.Zeeman.B7WilsonBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonModes",5,1⟩,⟨"SeedCore.V5.Zeeman.B7WilsonBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonNorm",5,5⟩,⟨"SeedCore.V5.Zeeman.B7WilsonBounds",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonNorm",5,5⟩,⟨"SeedCore.V5.Zeeman.B7WilsonHilbert",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonOperator",5,3⟩,⟨"SeedCore.V5.Zeeman.B7WilsonHF",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonPlanes",5,7⟩,⟨"SeedCore.V5.Zeeman.B7WilsonAlternation",5,1⟩,by decide,by decide⟩
]

def batch219 : List Edge := [
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonPlanes",5,7⟩,⟨"SeedCore.V5.Zeeman.B7WilsonCorners",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonSharp",5,6⟩,⟨"SeedCore.V5.Zeeman.B7WilsonModes",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonSharp",5,6⟩,⟨"SeedCore.V5.Zeeman.B7WilsonNorm",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonSimple",5,5⟩,⟨"SeedCore.V5.Zeeman.B7WilsonSimpleRows",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonSimple",5,5⟩,⟨"SeedCore.V5.Zeeman.B7WilsonTranslation",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonSimpleAlgebra",5,1⟩,⟨"SeedCore.V5.Zeeman.B7WilsonBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonSimpleField",5,2⟩,⟨"SeedCore.V5.Zeeman.B7WilsonModes",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonSimpleRows",5,3⟩,⟨"SeedCore.V5.Zeeman.B7WilsonSimpleAlgebra",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonSimpleRows",5,3⟩,⟨"SeedCore.V5.Zeeman.B7WilsonSimpleField",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonSimpleUnit",5,6⟩,⟨"SeedCore.V5.Zeeman.B7WilsonSimple",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonSimpleUnit",5,6⟩,⟨"SeedCore.V5.Zeeman.B7WilsonUnit",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonTranslation",5,4⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonTranslation",5,4⟩,⟨"SeedCore.V5.Zeeman.B7WilsonOperator",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonUnit",5,5⟩,⟨"SeedCore.V5.Zeeman.B7WilsonHilbert",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonV4",5,19⟩,⟨"SeedCore.L5_SpinorLLLAndChiralHF",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonV4",5,19⟩,⟨"SeedCore.V5.Zeeman.B7WilsonDeriv",5,1⟩,by decide,by decide⟩
]

def batch220 : List Edge := [
  ⟨⟨"SeedCore.V5.Zeeman.B7WilsonV4",5,19⟩,⟨"SeedCore.V5.Zeeman.B7WilsonMatrix",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe",5,24⟩,⟨"SeedCore.V5.Rellich.B7RelAlong",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe",5,24⟩,⟨"SeedCore.V5.Rellich.B7RelCounter",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe",5,24⟩,⟨"SeedCore.V5.Rellich.B7RelEntries",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe",5,24⟩,⟨"SeedCore.V5.Zeeman.B7Color",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe",5,24⟩,⟨"SeedCore.V5.Zeeman.B7Dual",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe",5,24⟩,⟨"SeedCore.V5.Zeeman.B7WilsonBand",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe",5,24⟩,⟨"SeedCore.V5.Zeeman.B7WilsonCounterexamples",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe",5,24⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFormula",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe",5,24⟩,⟨"SeedCore.V5.Zeeman.B7WilsonGauge",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe",5,24⟩,⟨"SeedCore.V5.Zeeman.B7WilsonSharp",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe",5,24⟩,⟨"SeedCore.V5.Zeeman.B7WilsonV4",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L0_Abstract",0,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L0_HilbertExchangeAndFlavorBounds",0,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L0_RayActionAndPhaseSymmetry",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L0_SU2Characterization",0,5⟩,by decide,by decide⟩
]

def batch221 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L0_SpinorLorentz",0,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L1_AxisSamplingAndDimension",1,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L1_GeometricExtremaToClock",1,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L1_PhaseSplitAndPeriodSignature",1,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L2_DirectionHistoryMemory",2,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L2_HistoryCoding240",2,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L2_OddAxisObstructionAndSheets",2,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L2_OptimalPackingAndTetraReadout",2,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L3_BondTransferAndWeightedLaplacian",3,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L3_GraphPhaseReductionAndFaceSigns",3,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L3_LatticeHodge",3,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L3_LatticeNonAbelian",3,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L3_R63Hodge",3,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L3_SL2CGravity",3,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L4_ClockDiracWilson",4,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L4_DiracKramersAndWilsonSelection",4,3⟩,by decide,by decide⟩
]

def batch222 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L4_DiracWilsonConservation",4,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L4_DiracWilsonMaxwell",4,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L4_DiracWilsonWellPosed",4,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_BPSConnection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_BPSHedgehog",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_BPSIntegralAndRNAsymptotics",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_BPSLocalization",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_BPSMinimum3D",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_BPSProfiles",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_BPSTail",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_BargmannChargeAndTwistedJR",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_BargmannCounterexampleAndOpticsLink",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_BargmannPhaseAndBlochFiber",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_BargmannTriangleAndKoideNoGo",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_BlochHiggsJackiwRebbi",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_CFLInstabilityAndNonlinearFermat",5,13⟩,by decide,by decide⟩
]

def batch223 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_CoulombAndGreen",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_CoulombCasimir",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_CurvedJRAndLandauG2",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_DiracMaxwellPhysics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_DiracMaxwellTwoSpecies",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_DiracQuantizationAndColorCenter",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_DiscreteConsistency",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_DiscreteIntegrator",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_DiscreteOpticalInvariants",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_EmbeddedJRMaxwell",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_Euclidean4DWilsonMC",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_FockSphereAndMadelungBounds",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_GeorgiGlashowSpectrum",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_HiggsSelectionAndDerrickScale",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_HopfEmbedding",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_HydrogenLevels",5,1⟩,by decide,by decide⟩
]

def batch224 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_HydrogenOperator",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_JR3DSymmetriesAnd4DBeta",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_JRChiralReduction",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_JRCurrent",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_LandauAbsAndHellmannFeynman",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_LinearChargeProbeAndDipoleBounds",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_MonopoleBianchiBridge",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_MonopoleChargeBianchi",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_OpticalMaxwellLattice",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_OpticalStabilityAndRemainder",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_R63Optical",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_SO4Lie",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_SO4Shell",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_SO4Spin",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_SU3YangMillsDynamics",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_SUNConfinementAndOpticalMetric",5,4⟩,by decide,by decide⟩
]

def batch225 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_SeedLorentzLinks",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_SeedSelectionHypotheses",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_SharpCFLAndFermatRay",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_SolitonNoGo",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_SpinMagneticAndNoether",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_SpinorLLLAndChiralHF",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_THooftProjectionAndDirac1D",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_THooftProjectorAndResidualU1",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_TransverseMaxwellAndOpticsImpact",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_UnifiedEYMHPlebanski",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_WeakFieldOpticsIntegrals",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L5_WilsonLoopsAndConfinementBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L6_FourierSymbols",6,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L6_LinearContinuum",6,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L6_LinearGauss",6,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L6_LocalConsistency",6,3⟩,by decide,by decide⟩
]

def batch226 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L6_LocalizationCriterion",6,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L6_NonlinearCoupledContinuumGate",6,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L6_StandingModes",6,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L6_UnifiedGates",6,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L6_UnifiedGatesV2",6,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L6_VariantB",6,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L7_BlockPassage",7,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L7_CanonicalFlow",7,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L7_MeshCauchy",7,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L7_NeutralTrace",7,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L7_OneFlowTrajectory",7,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L7_SeedUniverse",7,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L7_SpatialCriterion",7,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L7_UnifiedArchitecture",7,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L7_UnifiedArchitectureV4",7,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.L8_LegacyCompat",8,0⟩,by decide,by decide⟩
]

def batch227 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Architecture.UniArchitecture",5,39⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCAction",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCActive",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCAdjoint",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCAllHiggs",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCAlternating",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCArithmetic",5,39⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCAxial",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCBackground",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCBackgroundEnergy",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCBalance",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCBlocks",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCBonds",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCBranchBound",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCCanonical",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCCharacter",5,11⟩,by decide,by decide⟩
]

def batch228 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCChiral",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCClifford",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCColour",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCCompensation",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCCopies",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCCopySignal",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCCriterion",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCCurrentBound",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCCurrentExact",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCCycle",5,39⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCCycleBound",5,40⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCDataLift",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCDataRigidity",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCDetect",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCDilation",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCDilationEnergy",5,19⟩,by decide,by decide⟩
]

def batch229 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCDipoleCurve",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCDipoles",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCDivisor",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCEdgeEnergy",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCEnergy",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCExact",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCExtension",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCFibreMetric",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCFiniteOrbit",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCFit",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCFlavour",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCFlavourBonds",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCForms",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCFourVectors",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCFrames",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCFrequency",5,12⟩,by decide,by decide⟩
]

def batch230 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCFrontier",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCFundamental",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCGauss",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCGenerator",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCGlobalExact",5,48⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCGradedGauge",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCGradedVariation",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCGrading",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCGroupScale",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCHarmonic",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCHiggs",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCHiggsEnergy",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCHiggsLink",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCHiggsProbe",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCHopSquare",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCIsometry",5,30⟩,by decide,by decide⟩
]

def batch231 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCJR",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCJoint",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCJointBond",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCJointLaw",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCJointVacuum",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCKinetic",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCKramers",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCLineModel",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCLines",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCLinkTest",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCLocalAction",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCLocalGauss",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCLocalUnique",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCLoopSign",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCMarker",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCMinimum",5,24⟩,by decide,by decide⟩
]

def batch232 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCMissing",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCMoment",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCMultiplicity",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCNaive",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCNeutralSite",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCNoGo",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCNonlinear",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCNonlocal",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCNonlocalPair",5,45⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCObservableExact",5,44⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCOnsite",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCOperator",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCOrbit",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCOrbitBase",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCOrbitMap",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCOrbitPeriod",5,32⟩,by decide,by decide⟩
]

def batch233 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCPadding",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCPairLines",5,43⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCParameter",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCParity",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCPartners",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCPencil",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCPeriodic",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCPinning",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCPlacements",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCPolar",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCProbes",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCProduct",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCProjectors",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCPureLines",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCQuadratic",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCRadial",5,34⟩,by decide,by decide⟩
]

def batch234 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCReal",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCRealBound",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCRealLinear",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCRegular",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCRegularCode",5,46⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCResidual",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCRigidity",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSaturation",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCScalarSite",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSelfLink",5,41⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSeparation",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSharp",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCShiftedPair",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSignHiggs",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSignTwist",5,36⟩,by decide,by decide⟩
]

def batch235 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSinglePair",5,42⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSite",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSources",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSpectral",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSphereBound",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSphereLine",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSpherePhase",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSphereTest",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCStagger",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCStateBound",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCStateExact",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCStatePack",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSupport",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCSwap",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCTangent",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCTrace",5,22⟩,by decide,by decide⟩
]

def batch236 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCTransport",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCTwoEnds",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCUnified",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCUniversal",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCVacuum",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCVacuumLift",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCVariation",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCWeighted",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCWeyl",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.ChargeCWilson",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniLocalMaps",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRank",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankCoefficients",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankDuo",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankExtent",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankFailure",5,51⟩,by decide,by decide⟩
]

def batch237 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankGauge",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankJet",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankMagnetic",5,49⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankMinimum",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankObservation",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankOrbit",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankOscillation",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankResponse",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankSamples",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankSharp",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRankSpin",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Charge.UniRepresentation",5,53⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkCharts",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkConstraints",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkConverse",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkCoordinates",5,5⟩,by decide,by decide⟩
]

def batch238 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkCurvature",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkDerivatives",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkDiagonal",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkEinstein",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkElectrovac",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkExact",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkExamples",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkField",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkForms",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkGeometric",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkKilling",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkMass",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkMaxwell",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkMetric",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkNormal",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkOptics",5,23⟩,by decide,by decide⟩
]

def batch239 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkSeed",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkStress",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4BirkTheorem",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4Dyon",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYBFM",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYBPS",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYBoundary",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYBridge",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYC1",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYCompact",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYComponents",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYConsequences",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYContinuity",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYCounter",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYEuler",5,2⟩,by decide,by decide⟩
]

def batch240 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYFlux",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYFundamental",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYHessian",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYJet",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYMain",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYOrigin",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYParametric",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYParts",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYProbe",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYRN",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYReduction",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYSmoothTest",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYSmoothWeak",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYSolved",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYSplit",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYStatic",5,16⟩,by decide,by decide⟩
]

def batch241 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYStationary",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYVariation",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4EYWeak",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4ExteriorChart",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4ExteriorRegion",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4GlobalOptics",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4GlobalRadius",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricCoordinates",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricCoulomb",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricCovariance",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricExterior",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricFlat",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricFlow",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricFrame",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricInverse",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricIsotropy",5,7⟩,by decide,by decide⟩
]

def batch242 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricJacobian",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricMaxwell",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricMedium",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricPull",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricQuadrature",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricRadial",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricReduction",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricRegularity",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricReparametrize",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricRigidity",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricSampling",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricSchwarzschild",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricSeed",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4MetricTensor",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4OpticalCharge",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4StaticAction",5,20⟩,by decide,by decide⟩
]

def batch243 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4StaticCoordinate",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4StaticFactor",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4StaticJet",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4StaticScalar",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.B4StaticTest",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.EYMH.EYMHBirkhoff_probe",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBAcceleration",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBAdjoint",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBAxis",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBAxisFlow",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBAxisForces",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBAxisLaw",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBCancellation",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBCentre",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBCompatible",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBCorrection",5,33⟩,by decide,by decide⟩
]

def batch244 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBCurl",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBCurvature",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBDefect",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBEnergy",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBFlow",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBFrames",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBGauge",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBGauss",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBLarge",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBLocal",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBMaxwell",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBModel",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBNoether",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBProjection",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBReduction",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBRegular",5,22⟩,by decide,by decide⟩
]

def batch245 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBResult",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBSecond",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBSmallAngle",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBStartup",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBStationary",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBSurjective",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBTransport",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBWard",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBWitness",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.JacBBalance",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.JacBCandidate",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.JacBCounterterm",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.JacBFace",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.JacBForce",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.JacBJacobi",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.JacBKinetic",5,20⟩,by decide,by decide⟩
]

def batch246 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.JacBLink",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.JacBModel",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.JacBOrbit",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.JacBSystem",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.UniFaceGlobal",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.FaceFlux.UniFaceIdentity",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Action",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6AlmostEverywhere",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Approximation",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Blocks",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Character",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6CompactAction",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6CompactCriterion",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Diagonal",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockBounds",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockBridge",5,5⟩,by decide,by decide⟩
]

def batch247 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockChange",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockCone",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockContinuity",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockCoordinates",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockDerivative",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockEquation",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockExtension",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockGeometry",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockKernelMass",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockL2",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockLevels",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockModes",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockMomentum",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockPole",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockRadial",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockRegularity",5,10⟩,by decide,by decide⟩
]

def batch248 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockRotations",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockSolutions",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockSurface",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockSymmetry",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6FockTail",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6IntegralOperator",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6IntegralSpectrum",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6MatrixMean",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6MeanZero",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6MomentumBlock",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Orbits",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Orthogonal",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Packets",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Peak",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Quantization",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6SpectralTransfer",5,25⟩,by decide,by decide⟩
]

def batch249 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6SphereFrame",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6SpinWave",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Strong",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Total",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Weights",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Zonal",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Fock.B6Zone",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Approach",6,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Band",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Bias",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8BinLap",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8BinShift",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Binning",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8BoxConvergence",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8CellInversion",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Centered",6,8⟩,by decide,by decide⟩
]

def batch250 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Channels",6,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8ContinuousEnergy",6,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8CornerData",6,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8CornerDynamics",6,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8CornerEnergy",6,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8CornerGain",6,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8CornerGrowth",6,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8CornerLimit",6,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8CornerScale",6,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8CornerWave",6,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8CourantCriterion",6,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8CourantRatio",6,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8CriticalClock",6,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8CriticalSamples",6,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaAffine",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaAffineDefect",5,71⟩,by decide,by decide⟩
]

def batch251 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaAffineGrid",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaAffineOscillation",5,76⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaAffineProfile",5,68⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaAffineStability",5,69⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaAffineTile",5,67⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaAliasing",5,71⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaAsymptotic",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaAverages",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaAxisAverage",5,66⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaAxisEnergy",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaAxisIdentity",5,67⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaBarrier",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaBarrierAlgebra",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaBias",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaBisector",5,28⟩,by decide,by decide⟩
]

def batch252 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaBoxAverage",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaBoxes",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaBridge",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaCells",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaCenteredCube",5,56⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaCenteredDistance",5,58⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaCenteredKernel",5,57⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaCenteredTransport",5,57⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaClassical",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaCoarseShell",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaCompactConvergence",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaCompactCore",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaCompactQuadrature",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaComplex",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaContinuumLimit",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaCoulomb",5,15⟩,by decide,by decide⟩
]

def batch253 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaDecay",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaDipoleCorrection",5,53⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaDipoleVolume",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaDistribution",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaDistributionLimit",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaEdgeTaylor",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectric",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricAtoms",5,59⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricBand",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricBias",5,57⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricBound",5,54⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricCells",5,55⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricDistribution",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricGeometry",5,53⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricImage",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricInfinite",5,54⟩,by decide,by decide⟩
]

def batch254 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricLimit",5,56⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricLp",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricRate",5,58⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricSample",5,56⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricSampleLimit",5,58⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricShift",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricStencil",5,57⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricStep",5,51⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricStrong",5,57⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricVolume",5,55⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricWeak",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaEnergy",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaEnergySum",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaErrorCoefficient",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaErrorDistinct",5,53⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaErrorExtrema",5,54⟩,by decide,by decide⟩
]

def batch255 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaErrorLimit",5,49⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaErrorParity",5,48⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaErrorScale",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaFixed",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaFlow",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaFlux",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaFreeStencil",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaGlobal",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaGlobalLimit",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaGradient",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaGrid",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaGridEnergy",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaGridInverse",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaGridLimit",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaGridPole",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaHessianDirection",5,68⟩,by decide,by decide⟩
]

def batch256 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaHessianEnergy",5,65⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaInfiniteGreen",5,46⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaInfinitePositive",5,48⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaInfiniteUnique",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaInfiniteVolume",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerComparison",5,45⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerEven",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerGrid",5,42⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerHarmonic",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerInterior",5,48⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerLap",5,43⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerLine",5,43⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerMaximum",5,44⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerMonotone",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerQuartic",5,51⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerReflection",5,49⟩,by decide,by decide⟩
]

def batch257 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerResidual",5,44⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaIntegerSlope",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaIntegrability",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaInterior",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaInterpolation",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaJointEstimate",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaKernelHolder",5,71⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaKernelOscillation",5,72⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaLattice",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaLocal",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaLocalEnergy",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaLocalError",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaLocalForce",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaLocalOscillation",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaLocalSlope",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaLocalSplit",5,3⟩,by decide,by decide⟩
]

def batch258 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaLp",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaMass",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaMidpoint",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaModelInterpolation",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaMomentAlias",5,73⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaMomentFilter",5,71⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaMomentLinfty",5,75⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaMomentMass",5,72⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaMomentOperator",5,72⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaMomentSharp",5,77⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaMomentSolve",5,70⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaMomentUniform",5,74⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaMomentWeight",5,73⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaNeighbor",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaNewton",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaNewtonLimit",5,13⟩,by decide,by decide⟩
]

def batch259 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaNodeCoulomb",5,41⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaNodeRate",5,40⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaNodeScale",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaNormalizedOperator",5,63⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaOperator",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaOscillation",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaParts",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPeriod",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodDual",5,60⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodL2",5,59⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodMove",5,57⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodPartition",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodResponse",5,60⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodTransport",5,58⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodic",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodicInverse",5,12⟩,by decide,by decide⟩
]

def batch260 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodicMean",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPeriodize",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPhysicalError",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPhysicalKernel",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedBound",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedCell",5,51⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedDistance",5,54⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedIntegral",5,53⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedProfile",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedRate",5,55⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPlacedScale",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPlacement",5,51⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPlacementIntegral",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPointDefect",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPointMean",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPointRate",5,29⟩,by decide,by decide⟩
]

def batch261 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPointScale",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaPointwise",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaProbeDefect",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaProbeLift",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaProbeMass",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaProbePair",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaProduct",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaQuadrature",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaRadialBound",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaRate",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaRawOperator",5,62⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaRenormalized",5,49⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaRenormalizedLimit",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaResolution",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaResponseMean",5,62⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaResponseProjection",5,62⟩,by decide,by decide⟩
]

def batch262 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaResponseShift",5,70⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaSampleCompare",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaSampling",5,63⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaScaleRecovery",5,49⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaSecondOrder",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaSharpLower",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaSharpRate",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaSharpUpper",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaShellError",5,39⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaShellGap",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaShellIntegral",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaShellProfile",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaShellScale",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaShellTranslate",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaShift",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaShiftEnergy",5,33⟩,by decide,by decide⟩
]

def batch263 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaSlices",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaSmoothL2",5,64⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaSquare",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaStencil",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaStrong",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaStrongLp",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaSymmetry",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTangentBox",5,69⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTangentMean",5,70⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTaylor",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTensorTent",5,68⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTestLimit",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTileAverage",5,66⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTileShift",5,69⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTiles",5,65⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusAsymptotic",5,19⟩,by decide,by decide⟩
]

def batch264 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusCells",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusComplex",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusCubic",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusExpand",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusExpansion",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusHessian",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusIdentity",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusKernel",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusL2",5,62⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusL2Unique",5,63⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusMesh",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusParts",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusPoisson",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusRegular",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusRemainder",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusSample",5,13⟩,by decide,by decide⟩
]

def batch265 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusScale",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusStrong",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusThreshold",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusUnique",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusVolume",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTranslateCalculus",5,65⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTranslateEstimate",5,67⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTranslation",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTruncation",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTwoCube",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTwoGrid",5,48⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTwoGridDual",5,52⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTwoGridKernel",5,50⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTwoGridLp",5,51⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaTwoGridOperator",5,61⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaUniformRate",5,30⟩,by decide,by decide⟩
]

def batch266 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaUnitRegular",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaVolumePair",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaWeak",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaWeight",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaWeightedGreen",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8DeltaWindow",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Dominated",6,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8ExactDynamics",6,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8ExactPotential",6,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8FieldEnergy",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8FixedPeriod",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8FixedStep",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8FourierRead",6,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8FrequencyCost",6,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8FromLattice",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenAlias",5,17⟩,by decide,by decide⟩
]

def batch267 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenContinuum",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenCutoff",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenDensity",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenDispersion",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenEstimates",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenFourier",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenKernel",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenL2",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenMean",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenPeriodic",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenRates",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenSeries",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenSharp",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenTail",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenTorus",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenTorusPDE",5,14⟩,by decide,by decide⟩
]

def batch268 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenUnique",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GreenWeak",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8GridTrace",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8InterpolationCost",6,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8InversionCriterion",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Lacunary",6,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Longitudinal",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8ModeBounds",6,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8ModeOrder",6,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Mult",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Operators",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8OriginCell",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Oscillator",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8PeriodDistance",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8PeriodicTail",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Periods",6,7⟩,by decide,by decide⟩
]

def batch269 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Phase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Physical",6,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8PhysicalBound",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8PhysicalGreen",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8PhysicalLimit",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8PhysicalPotential",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8PhysicalPower",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8PhysicalTestFunctions",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8PhysicalThreshold",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Potential",6,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8PotentialOrder",6,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8PotentialTail",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Projected",6,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8RealData",6,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Recovery",6,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Reference",6,6⟩,by decide,by decide⟩
]

def batch270 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8RiemannAsymptotic",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8RiemannCells",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8RiemannContinuum",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8RiemannFourier",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8RiemannHeat",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8RiemannLimit",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8RiemannMaximum",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8RiemannModes",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8RiemannPower",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8RiemannSeed",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8RiemannShell",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8RiemannSymbol",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8RiemannTorus",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Sampling",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8SamplingCost",6,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Sharp",6,9⟩,by decide,by decide⟩
]

def batch271 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8SingleGrid",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Slow",6,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8SourcePairing",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8SpinEnergy",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8StencilPoint",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8StencilUniform",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8StencilWeak",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8StepError",6,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8StrongFields",6,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8TemporalOrder",6,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8TileLimit",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Timed",6,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Translations",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Transport",6,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Transverse",6,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8Trapezoid",6,7⟩,by decide,by decide⟩
]

def batch272 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8UniformEnergy",6,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.B8UniformRate",6,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6Cover",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6CoverAction",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6CoverCoordinates",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6CoverExp",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6CoverKernel",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6CoverLie",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6CoverQuaternion",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6CoverSurjective",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6CoverTypes",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertBasis",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertBridge",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertCompact",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertContinuous",5,6⟩,by decide,by decide⟩
]

def batch273 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertEigen",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertMatrix",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertOperator",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertSpace",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertSpectrum",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertUnitary",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinAngle",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinCenter",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinCoherent",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinExp",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinFlow",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinGroup",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinIntegral",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinKernel",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinLadders",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinLieBridge",5,6⟩,by decide,by decide⟩
]

def batch274 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinLog",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinPower",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinSUExp",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinStructure",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Hydrogen.HydrogenHilbertFock_probe",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAAbstract",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAAction",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAAffine",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAAlternating",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAAngles",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAApprox",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAAxes",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAAxial",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchABijection",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchABound",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchACanonical",5,27⟩,by decide,by decide⟩
]

def batch275 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchACentral",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchACharge",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAChoice",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchACircle",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAClassification",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAClosed",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchACompactAxis",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAConnectivity",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAContinuity",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchACut",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchADiagonal",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchADiscrete",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchADisplacement",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAEdges",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAExp",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAFibres",5,17⟩,by decide,by decide⟩
]

def batch276 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAField",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAFirstClass",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAFlat",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAFlip",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAForm",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAGauss",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAGradient",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAGroup",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAHamiltonian",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAInfimum",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAInfinitesimal",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchALimits",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchALocal",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchALower",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAMaximal",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAMirror",5,19⟩,by decide,by decide⟩
]

def batch277 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAMoment",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchANeutral",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchANoAction",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchANormalizer",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAOffAxis",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrbit",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrientation",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonal",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalEdges",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalGrid",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalMatter",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalPath",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalRange",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalSharp",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalSteps",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalTotal",5,24⟩,by decide,by decide⟩
]

def batch278 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAPauli",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAPlate",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAPolar",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAPrincipal",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAProbeBounds",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAProbeLocal",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAProbePath",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAProbeSharp",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAProbeTangent",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAProbes",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAProjection",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchARadial",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchARebranch",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchARecords",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAReflection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAResonance",5,14⟩,by decide,by decide⟩
]

def batch279 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAResults",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchARigidity",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAScope",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchASeparation",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchASignBound",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchASignedFlat",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchASignedState",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchASigns",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchASlope",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchASpectral",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAStrict",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchATiles",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchATorsion",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchATransport",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAUniform",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAUnique",5,24⟩,by decide,by decide⟩
]

def batch280 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAWalls",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAWard",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAWeyl",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.BchAWitness",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAAcceleration",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAAxis",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAAxisForces",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAAxisHamilton",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieACurl",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieADegenerate",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieADifferential",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAEdges",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAEnergy",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAExtension",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAFixed",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAFlow",5,21⟩,by decide,by decide⟩
]

def batch281 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAForceRank",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAForces",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAFrame",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAGaugeLift",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAGauss",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAGaussLoss",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAGlobal",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAGrading",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAHamilton",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAInitial",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAInvariant",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieALayer",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieALinks",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAMoment",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieANoether",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAParity",5,20⟩,by decide,by decide⟩
]

def batch282 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAProjection",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAPulse",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieARadial",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieARadialCriterion",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieARadialFlow",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieARadialGauge",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieARadialGauss",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieARadialGlobal",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieARadialHamilton",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieARank",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAReduction",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieASeparation",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieASpinModes",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAStagger",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieASymmetry",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieATwo",5,26⟩,by decide,by decide⟩
]

def batch283 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAUniform",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAWitness",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.LieAYukawa",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.UniCoverBarrier",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.UniCoverIdentity",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.LiePotential.UniCoverSigned",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3Boundary",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3C1",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3Continuity",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3Flux",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxAlgebra",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxApprox",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxBase",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxCOne",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxCurl",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxCurrent",5,22⟩,by decide,by decide⟩
]

def batch284 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxEnergy",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxExact",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxExterior",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxFamily",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxFinite",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxGeneral",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxHedgehog",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxIdentity",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxJacobian",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxKronecker",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxMeasure",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxMonopole",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxNormalize",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxRateFamily",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxRates",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxSmooth",5,22⟩,by decide,by decide⟩
]

def batch285 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxSphere",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxTail",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxTrace",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxVolume",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3FluxWeights",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3HomBase",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3HomCartesian",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3HomClosure",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3HomCylinder",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3HomDeterminant",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3HomHedgehog",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3HomHomotopy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3HomIntegrals",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3HomReparam",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3IntAlgebra",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3IntBase",5,0⟩,by decide,by decide⟩
]

def batch286 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3IntDegree",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3IntDifferential",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3IntEdge",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3IntGreen",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3IntGrid",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3IntManifold",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3IntNormalize",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3IntPhase",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3IntRadius",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3IntSphere",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3IntWinding",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3Quantized",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.B3Stability",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Monopole.BPSTopologicalDegree_probe",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5Asymptote",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5AxialBand",5,21⟩,by decide,by decide⟩
]

def batch287 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5Barrier",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendBranch",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendCriterion",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendCritical",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendEscape",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendExistence",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendExterior",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendGeometry",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendHierarchy",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendIncident",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendIncoming",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendJet",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendModels",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendOrientation",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendPPN",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendRay",5,14⟩,by decide,by decide⟩
]

def batch288 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendResults",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendSchwarzschild",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendSimple",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendSimpleOrbit",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendSimpleRay",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendStraight",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendTrap",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5BendWeak",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLBoundary",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLExact",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLFixed",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLGrid",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLGrowth",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLJordan",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLMatrix",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLModes",5,15⟩,by decide,by decide⟩
]

def batch289 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLMultiplicity",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLNorm",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLPhysical",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLPolarization",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLPower",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLScalar",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLSharp",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLSpectrum",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLTransfer",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLWeights",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLYee",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5CFLZero",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5Crossing",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5LinearNoise",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5Observed",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5Outgoing",5,24⟩,by decide,by decide⟩
]

def batch290 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayArcLength",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayBarrier",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayBouguer",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayCalculus",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayCenter",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayCentral",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayContinuation",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayDuBois",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayDynamics",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayEuler",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayExterior",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayFermat",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayGlobalODE",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayHessian",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayIVP",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayInvariants",5,4⟩,by decide,by decide⟩
]

def batch291 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayInverse",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayLocalODE",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayMinimum",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayOnInterval",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayOptical",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayOpticalProfile",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayPlanarity",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayPlane",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayPunctured",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayRadial",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayRegular",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayReparam",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RaySeed",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RaySingular",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5RayVariation",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroAxis",5,6⟩,by decide,by decide⟩
]

def batch292 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroBridge",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroCell",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroCentered",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroClock",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroCompact",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroComparison",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroConsistency",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroContinuum",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroCut",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroDelay",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroDiagonal",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroEstimate",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroFixed",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroFrequency",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroFull",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroFullIntegral",5,12⟩,by decide,by decide⟩
]

def batch293 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroGrowth",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroIntegral",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroInterface",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroInterior",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroJet",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroLimit",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroLowObserved",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroLowPhase",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroLowPorts",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroMesh",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroMetric",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroModes",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroObserved",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroPackets",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroPhysical",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroPolynomial",5,14⟩,by decide,by decide⟩
]

def batch294 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroPorts",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroPower",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroProbe",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroProduct",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroReadout",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroRecognition",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroResonance",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroResponse",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroRigidity",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroRing",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroScatter",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroSensor",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroSmooth",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroStack",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroSymbol",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroThree",5,15⟩,by decide,by decide⟩
]

def batch295 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroThreeClock",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroThrough",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroTransfer",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroWave",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroWindow",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.B5Stationary",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelAction",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelAlong",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelBranch",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelCounter",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelCurve",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelEntries",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelEquation",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelHF",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelImplicit",5,2⟩,by decide,by decide⟩
]

def batch296 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelJacobian",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelMatrix",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelMatrixBase",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelNeighborhood",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelNormalization",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Rellich.B7RelSpectral",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFCanonical",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFChirality",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFConstraint",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFFlux",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFFrames",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFGeometry",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFGlobal",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFInstant",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFLayer",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFLift",5,33⟩,by decide,by decide⟩
]

def batch297 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFNeutral",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFParallel",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFParity",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFProbe",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFProjection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFScale",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFSharp",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFSmall",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFSpin",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFStatic",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFSymmetry",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFSymplectic",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFTransverse",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFVacuum",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFWide",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.AxisFZero",5,34⟩,by decide,by decide⟩
]

def batch298 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestActive",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestAlignment",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestAlternating",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestAngle",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestBands",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestCanonical",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestCharge",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestCombined",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestCounter",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestDensity",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestDeparture",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestEmbed",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestEscape",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestExcitation",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestFlow",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestFrozen",5,34⟩,by decide,by decide⟩
]

def batch299 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestFull",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestGrade",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestGradeAxis",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestHelicity",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestIntersect",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestJoint",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestLattice",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestNoExtension",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestParitySign",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestQuarter",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestRadial",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestReverse",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestScalar",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestSharp",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestSheets",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestSigns",5,20⟩,by decide,by decide⟩
]

def batch300 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestSpatial",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestSwap",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestSymmetries",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestTangent",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestTilt",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestVariation",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestWeyl",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestYMParity",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestYMParityCost",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestYMShift",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestYMTurn",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.CPTestYukawa",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetAlternatives",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetBonds",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetBound",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetCoincide",7,8⟩,by decide,by decide⟩
]

def batch301 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetCoordinates",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetCriterion",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetDirac",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetExact",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetFinite",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetFiniteAdjoin",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetFiniteBound",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetFiniteData",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetFiniteIdeal",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetFiniteODE",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetFiniteSpan",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetFiniteZeros",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetMeasured",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetMeasuredFinite",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetObserver",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetOrigin",7,9⟩,by decide,by decide⟩
]

def batch302 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetOriginTransfer",7,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetRates",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetReadout",7,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetRing",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.JetSystem",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.LockU",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.LockUAction",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.LockUAlgebra",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.LockUAlignment",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.LockUDynamics",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.LockUEnergy",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.LockUGauss",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.LockUMatter",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.LockUProjection",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.LockUPropagation",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.LockUShape",5,25⟩,by decide,by decide⟩
]

def batch303 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.OnsetComplete",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.OnsetDelay",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.OnsetJet",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.OnsetMotion",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.OnsetOrders",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.OnsetScalar",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.OnsetSheet",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.OnsetSource",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.OnsetSpin",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.OnsetSystem",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialU",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUAmplitude",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUBoson",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUClock",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUCopy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUCriterion",5,28⟩,by decide,by decide⟩
]

def batch304 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUData",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUDelay",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUFrozen",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUModes",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUPeriod",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUPeriodic",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUPolar",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUPolarSolution",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUQuartic",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUQuarticEq",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialURate",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUSites",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUSources",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUSpin",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUStanding",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUUniform",5,28⟩,by decide,by decide⟩
]

def batch305 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.RadialUWave",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUAction",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUAlgebra",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUAligned",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUCurl",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUDefect",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUEnergy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUFeedback",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUFixed",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUInitial",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUInterference",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUMotion",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUNeutral",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUObstruction",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUPopulation",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinURadial",5,24⟩,by decide,by decide⟩
]

def batch306 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUScalar",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUSharp",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUSupport",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUSymplectic",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUWave",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUWitness",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.SpinUYukawa",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsBands",5,42⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsBandsData",5,43⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsBandsJet",5,45⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsBandsLimits",5,46⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsBandsRate",5,44⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsBandsResult",5,47⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsBlocks",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsContrast",5,41⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsData",5,37⟩,by decide,by decide⟩
]

def batch307 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsDelay",5,40⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsFlat",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsLeading",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsRate",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsSolutions",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniHiggsTangent",5,39⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniLocked",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniLockedCritical",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniLockedFix",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniLockedForm",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniPairBalance",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniPairExchange",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniPairIntensity",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniPairMirror",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniPairProjection",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniPairPulse",5,34⟩,by decide,by decide⟩
]

def batch308 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniPairRadiation",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniPairWaves",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniPhase",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniPhaseAction",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniRadialEnergy",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniRadialFlow",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniRadialTotal",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniResponses",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniRotAlign",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniRotMaxwell",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniRotSymmetry",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniRotation",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniSigns",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniSignsAlign",5,41⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniSignsCurrent",5,40⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniSignsFixed",5,39⟩,by decide,by decide⟩
]

def batch309 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniSignsFrame",5,43⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniSignsFull",5,42⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniSignsPhysical",5,44⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Sector.UniSignsReadout",5,45⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.B1InvariantSector_probe",7,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.B1NeutralWitness_probe",7,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.B1Unification_probe",7,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.B1UnifiedHamiltonian_probe",7,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GaugeUAction",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GaugeUForce",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GaugeUFrame",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GaugeUGauss",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GaugeUMatter",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GaugeUMotion",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUAcceleration",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUAccelerationForce",5,23⟩,by decide,by decide⟩
]

def batch310 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUAmbient",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUCauchy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUCharged",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUCoercive",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUContinuation",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUDrift",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUEnergy",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUFlat",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUFlow",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUMatter",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUMaxwell",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthURates",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUSaturation",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUSharp",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUVacuum",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.GrowthUValidity",5,21⟩,by decide,by decide⟩
]

def batch311 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.LocalF",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.LocalFMatter",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniCanonicalAction",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniChanging",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniDyson",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniExistence",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniFlavour",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniForm",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniFormsClosed",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniFrameOrigin",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniFramePath",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniFrameRate",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniFrames",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniFrozen",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniGauge",5,29⟩,by decide,by decide⟩
]

def batch312 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniGaugeGen",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniGroup",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniHamilton",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniInitial",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniMaxwell",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniMomentR",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniMomentSU",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniMoving",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniNoether",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniOne",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniOneFlow",7,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniOperator",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniParallel",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniPointwise",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniProjection",5,21⟩,by decide,by decide⟩
]

def batch313 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniPullback",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniReduce",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniSmooth",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniSpinVariation",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniSystem",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniTrajectories",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniTransport",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniVelocity",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.UniWork",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.WardUBoson",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.WardUContinuity",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.WardUGauss",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Unification.WardUSpin",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.UnifiedArchitectureV5",7,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.LightUCurrent",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.LightUEnergy",5,27⟩,by decide,by decide⟩
]

def batch314 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.LightUFlux",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.LightUGrid",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.LightULocal",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.LightUMatter",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.LightUODE",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.LightUSolution",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.LightUSpin",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.LightUWitness",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNAlignment",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNBridge",7,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNCap",7,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNChirality",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNConjugation",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNData",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNEdge",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNExcitation",5,16⟩,by decide,by decide⟩
]

def batch315 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNFailure",7,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNHuge",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNInformation",7,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNInitial",7,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNLayer",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNLocal",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNMirror",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNOrbit",7,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNPlanar",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNQuadratic",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNReflectFlow",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNSharp",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNSolution",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNThreshold",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNTranslation",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNUniform",7,5⟩,by decide,by decide⟩
]

def batch316 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNWitness",7,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PairNWound",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridBounds",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridCompanion",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridDescent",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridEnergy",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridFields",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridJoint",5,37⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridLaunch",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridMotion",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridPeriod",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridProbe",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridRadial",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridRates",5,36⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridSites",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridSlab",5,33⟩,by decide,by decide⟩
]

def batch317 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridV4",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.PullGridWitness",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabBound",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabBoundFaces",5,40⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabBoundKinetic",5,38⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabBoundReplicas",5,39⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabCertificate",5,33⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabContinuity",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabCurrent",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabDirac",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabDouble",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabEnergy",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabLift",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabOrbit",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabOscillator",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabShooting",5,32⟩,by decide,by decide⟩
]

def batch318 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabSignal",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabSpin",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabTargets",5,35⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.SlabWorld",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistAlignment",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistAscent",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistBarriers",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistCompact",7,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistCurrent",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistEnergy",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistEnvelope",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistEvolution",7,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistExamples",7,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistField",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistGrid",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistLaw",7,4⟩,by decide,by decide⟩
]

def batch319 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistMaxwell",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistODE",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistParticle",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistPhase",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistRange",5,31⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistShape",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistSpectrum",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistStrong",5,32⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistThreshold",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistTime",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistTotals",5,34⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.TwistWitness",7,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniDuo",5,29⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniDuoSignal",5,30⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniOutside",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniPairMatched",7,7⟩,by decide,by decide⟩
]

def batch320 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniPairSupport",7,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniPulse",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniSignsCommon",7,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniSignsComparison",7,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniSignsExperiments",7,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniSignsGrid",5,43⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniSignsImaging",5,46⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniSignsLaunch",5,44⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniSignsResults",7,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniWitnessBoth",7,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniWitnessCommon",7,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniWitnessExplicit",7,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniWitnessFields",7,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniWitnessLimits",7,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniWitnessOrbit",7,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniWitnessPreset",7,16⟩,by decide,by decide⟩
]

def batch321 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniWitnessSweep",7,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniWitnessTrain",7,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Witness.UniWitnessWindow",7,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1Cap",7,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1Charged",5,23⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1ChargedAxis",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1Comparison",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1Equivalent",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1Gauss",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1GeneralEquation",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1GeneralFlow",5,28⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1GeneralRate",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1GeneralRegular",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1GeneralScale",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1Lift",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1ModifiedEnergy",5,25⟩,by decide,by decide⟩
]

def batch322 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1ModifiedFlow",5,26⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1ModifiedHamilton",5,25⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1ModifiedSymmetry",5,27⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1Perturbation",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1Rate",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RescaledGauss",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictAngle",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictAxial",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictBackground",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictBalanced",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictBianchi",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictBound",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictBranch",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictC11",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCanonical",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCap",5,1⟩,by decide,by decide⟩
]

def batch323 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapEnergy",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapFlow",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapGlobal",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapLip",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapRegular",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCapShape",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCentre",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictChiral",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCoherent",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictColour",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCompact",5,10⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictComponents",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictConservation",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCoordinates",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCriterion",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCube",5,19⟩,by decide,by decide⟩
]

def batch324 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCubeFlow",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCut",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictDelay",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictDeparture",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictEnvelope",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictEscape",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictEstimate",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictExamples",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictField",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictFieldCauchy",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlat",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlatLift",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictFlux",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictForces",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictFramed",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictFrozen",5,15⟩,by decide,by decide⟩
]

def batch325 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauge",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictGaugeEnergy",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictGaugeMotion",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictGaugeVelocity",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictGauss",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictHamilton",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictHiggs",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictHomogeneous",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictLayer",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictLift",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictMatterSmooth",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictMixed",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictMultiplicity",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictNeutral",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictNoGo",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictOneFlow",5,13⟩,by decide,by decide⟩
]

def batch326 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictOscillation",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictOscillationFlow",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictPlaquette",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictPlus",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipal",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipalChart",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipalFlow",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipalLift",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictProjection",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictReconstruction",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictRegular",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictRigidity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictSharp",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictSources",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictSpin",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictStrong",5,20⟩,by decide,by decide⟩
]

def batch327 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictTangent",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictTopological",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictTraceSmooth",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictTransport",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictUnbounded",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictUnique",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictVector",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictVelocity",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictWard",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictWilson",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictWinding",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictWitness",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1Scale",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1Trajectory",7,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1Units",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1Windows",5,11⟩,by decide,by decide⟩
]

def batch328 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMBounds",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMCanonical",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMCoercive",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMColor",5,11⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMComponents",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMConservation",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMCoupling",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMCovariance",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMDynamics",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMElectricForce",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMEnergy",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMFeedback",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMFlow",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMFlux",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMFrame",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMGauge",5,15⟩,by decide,by decide⟩
]

def batch329 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMGauss",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMHamiltonian",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMHiggsForce",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMHomeomorph",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMHomogeneous",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMJR",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMKinematics",5,13⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMMagnetic",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMMetric",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMMoment",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMMomentumMap",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMNoether",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMOrbit",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMPicard",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMProbes",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMProjection",5,19⟩,by decide,by decide⟩
]

def batch330 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMRegularity",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMSources",5,16⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMSpatial",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMSpinData",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMStability",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMSystem",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMTilt",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMTransport",5,12⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMVariation",5,14⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.B1YMWilson",5,15⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Yukawa.B2Scalar",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7Analytic",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7Applied",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7Bond",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7Color",5,23⟩,by decide,by decide⟩
]

def batch331 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7Curved",5,20⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7Dual",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7Even",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7Field",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7Reflection",5,18⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7Reversal",5,17⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7Shift",5,22⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7SimpleJR",5,21⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7Triplet",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonAlternation",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonBand",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonBase",5,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonBounds",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonBranchBand",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonCorners",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonCounterexamples",5,5⟩,by decide,by decide⟩
]

def batch332 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonCurrent",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonDegeneracy",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonDeriv",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonEdges",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFluxNecessity",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFormula",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFree",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFreeFlux",5,8⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFreeNoGo",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFreeSpectrum",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFreeSplit",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonGauge",5,9⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonHF",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonHilbert",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonMatrix",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonModes",5,1⟩,by decide,by decide⟩
]

def batch333 : List Edge := [
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonNorm",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonOperator",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonPlanes",5,7⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonSharp",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonSimple",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonSimpleAlgebra",5,1⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonSimpleField",5,2⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonSimpleRows",5,3⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonSimpleUnit",5,6⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonTranslation",5,4⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonUnit",5,5⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonV4",5,19⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2",9,0⟩,⟨"SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe",5,24⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2PortalIndex",11,0⟩,⟨"SeedCoreV2",9,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2PortalIndex",11,0⟩,⟨"SeedCoreV2Registry",10,0⟩,by decide,by decide⟩,
  ⟨⟨"SeedCoreV2Registry",10,0⟩,⟨"SeedCoreV2",9,0⟩,by decide,by decide⟩
]

def batch334 : List Edge := [
  ⟨⟨"Wave91Tests.B3Boundary",12,0⟩,⟨"SeedCore.V5.Monopole.B3Boundary",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B3Flux",12,0⟩,⟨"SeedCore.V5.Monopole.B3Flux",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B3Hom",12,0⟩,⟨"SeedCore.V5.Monopole.B3HomCartesian",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B3Hom",12,0⟩,⟨"SeedCore.V5.Monopole.B3HomHomotopy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B3Int",12,0⟩,⟨"SeedCore.V5.Monopole.B3IntManifold",5,6⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B3Int",12,0⟩,⟨"SeedCore.V5.Monopole.B3IntRadius",5,6⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B3Int",12,0⟩,⟨"SeedCore.V5.Monopole.B3IntWinding",5,3⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B7Rel",12,0⟩,⟨"SeedCore.V5.Rellich.B7RelAction",5,4⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B7Rel",12,0⟩,⟨"SeedCore.V5.Rellich.B7RelAlong",5,3⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B7Rel",12,0⟩,⟨"SeedCore.V5.Rellich.B7RelCounter",5,1⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B7Rel",12,0⟩,⟨"SeedCore.V5.Rellich.B7RelEntries",5,5⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B7Rel",12,0⟩,⟨"SeedCore.V5.Rellich.B7RelNormalization",5,5⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaBias",5,4⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaCenteredDistance",5,58⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaDipoleCorrection",5,53⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricAtoms",5,59⟩,by decide,by decide⟩
]

def batch335 : List Edge := [
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricBias",5,57⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaElectricRate",5,58⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaJointEstimate",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaMomentSharp",5,77⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaMomentWeight",5,73⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaNormalizedOperator",5,63⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaRate",5,3⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaRenormalizedLimit",5,50⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaSampling",5,63⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaTorusComplex",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Delta",12,0⟩,⟨"SeedCore.V5.Green.B8DeltaTwoCube",5,6⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Green",12,0⟩,⟨"SeedCore.V5.Green.B8GreenAlias",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Inversion",12,0⟩,⟨"SeedCore.V5.Green.B8InversionCriterion",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Multiplier",12,0⟩,⟨"SeedCore.V5.Green.B8Bias",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Multiplier",12,0⟩,⟨"SeedCore.V5.Green.B8GridTrace",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8PhysicalGreen",12,0⟩,⟨"SeedCore.V5.Green.B8FromLattice",5,19⟩,by decide,by decide⟩
]

def batch336 : List Edge := [
  ⟨⟨"Wave91Tests.B8PhysicalGreen",12,0⟩,⟨"SeedCore.V5.Green.B8PhysicalThreshold",5,11⟩,by decide,by decide⟩,
  ⟨⟨"Wave91Tests.B8Riemann",12,0⟩,⟨"SeedCore.V5.Green.B8RiemannContinuum",5,7⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B6Compact",12,0⟩,⟨"SeedCore.V5.Fock.B6CompactCriterion",5,12⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B6Cover",12,0⟩,⟨"SeedCore.V5.Hydrogen.B6CoverLie",5,6⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B6Fock",12,0⟩,⟨"SeedCore.V5.Fock.B6FockModes",5,13⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B6Hilbert",12,0⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertBasis",5,5⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B6Hilbert",12,0⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertBridge",5,7⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B6Hilbert",12,0⟩,⟨"SeedCore.V5.Hydrogen.B6HilbertMatrix",5,6⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B6Sphere",12,0⟩,⟨"SeedCore.V5.Fock.B6AlmostEverywhere",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B6Sphere",12,0⟩,⟨"SeedCore.V5.Fock.B6IntegralSpectrum",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B6Spin",12,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinCenter",5,5⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B6Spin",12,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinLieBridge",5,6⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B6Spin",12,0⟩,⟨"SeedCore.V5.Hydrogen.B6SpinStructure",5,7⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B7Applied",12,0⟩,⟨"SeedCore.V5.Zeeman.B7Analytic",5,8⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B7Color",12,0⟩,⟨"SeedCore.V5.Zeeman.B7Color",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B7Wilson",12,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonBand",5,4⟩,by decide,by decide⟩
]

def batch337 : List Edge := [
  ⟨⟨"Wave92Tests.B7Wilson",12,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonCounterexamples",5,5⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B7Wilson",12,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonFormula",5,3⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B7Wilson",12,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonGauge",5,9⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B7Wilson",12,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonSharp",5,6⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B7Wilson",12,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonSimpleUnit",5,6⟩,by decide,by decide⟩,
  ⟨⟨"Wave92Tests.B7Wilson",12,0⟩,⟨"SeedCore.V5.Zeeman.B7WilsonV4",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4Birk",12,0⟩,⟨"SeedCore.V5.EYMH.B4BirkElectrovac",5,9⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4Birk",12,0⟩,⟨"SeedCore.V5.EYMH.B4BirkExamples",5,9⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4Birk",12,0⟩,⟨"SeedCore.V5.EYMH.B4BirkKilling",5,8⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4Birk",12,0⟩,⟨"SeedCore.V5.EYMH.B4BirkSeed",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4EY",12,0⟩,⟨"SeedCore.V5.EYMH.B4EYBPS",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4EY",12,0⟩,⟨"SeedCore.V5.EYMH.B4EYCounter",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4EY",12,0⟩,⟨"SeedCore.V5.EYMH.B4EYMain",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4EY",12,0⟩,⟨"SeedCore.V5.EYMH.B4EYOrigin",5,1⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4EY",12,0⟩,⟨"SeedCore.V5.EYMH.B4EYRN",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4EY",12,0⟩,⟨"SeedCore.V5.EYMH.B4EYReduction",5,16⟩,by decide,by decide⟩
]

def batch338 : List Edge := [
  ⟨⟨"Wave93Tests.B4Metric",12,0⟩,⟨"SeedCore.V5.EYMH.B4MetricCoulomb",5,6⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4Metric",12,0⟩,⟨"SeedCore.V5.EYMH.B4MetricInverse",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4Metric",12,0⟩,⟨"SeedCore.V5.EYMH.B4MetricSampling",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4Metric",12,0⟩,⟨"SeedCore.V5.EYMH.B4MetricSchwarzschild",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4Optics",12,0⟩,⟨"SeedCore.V5.EYMH.B4BirkExamples",5,9⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B4Optics",12,0⟩,⟨"SeedCore.V5.EYMH.B4BirkOptics",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Bend",12,0⟩,⟨"SeedCore.V5.Optics.B5BendCritical",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Bend",12,0⟩,⟨"SeedCore.V5.Optics.B5BendExterior",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Bend",12,0⟩,⟨"SeedCore.V5.Optics.B5BendHierarchy",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Bend",12,0⟩,⟨"SeedCore.V5.Optics.B5BendIncoming",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Bend",12,0⟩,⟨"SeedCore.V5.Optics.B5BendStraight",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5CFL",12,0⟩,⟨"SeedCore.V5.Optics.B5CFLExact",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5CFL",12,0⟩,⟨"SeedCore.V5.Optics.B5CFLFixed",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5CFL",12,0⟩,⟨"SeedCore.V5.Optics.B5CFLPolarization",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5CFL",12,0⟩,⟨"SeedCore.V5.Optics.B5CFLTransfer",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Ray",12,0⟩,⟨"SeedCore.V5.Optics.B5RayContinuation",5,16⟩,by decide,by decide⟩
]

def batch339 : List Edge := [
  ⟨⟨"Wave93Tests.B5Ray",12,0⟩,⟨"SeedCore.V5.Optics.B5RayInverse",5,5⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Ray",12,0⟩,⟨"SeedCore.V5.Optics.B5RayMinimum",5,3⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Ray",12,0⟩,⟨"SeedCore.V5.Optics.B5RayPlanarity",5,5⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Ray",12,0⟩,⟨"SeedCore.V5.Optics.B5RayPunctured",5,14⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Ray",12,0⟩,⟨"SeedCore.V5.Optics.B5RayRegular",5,7⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Ray",12,0⟩,⟨"SeedCore.V5.Optics.B5RayReparam",5,3⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Shapiro",12,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroComparison",5,14⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Shapiro",12,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroConsistency",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Shapiro",12,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroCut",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Shapiro",12,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroInterface",5,12⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Shapiro",12,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroMetric",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Shapiro",12,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroPolynomial",5,14⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Shapiro",12,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroReadout",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Shapiro",12,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroRecognition",5,15⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Shapiro",12,0⟩,⟨"SeedCore.V5.Optics.B5ShapiroRing",5,13⟩,by decide,by decide⟩,
  ⟨⟨"Wave93Tests.B5Stationary",12,0⟩,⟨"SeedCore.V5.Optics.B5Outgoing",5,24⟩,by decide,by decide⟩
]

def batch340 : List Edge := [
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFCanonical",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFChirality",5,11⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFConstraint",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFFlux",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFFrames",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFGeometry",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFGlobal",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFInstant",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFLayer",5,35⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFLift",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFNeutral",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFParallel",5,14⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFParity",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFProbe",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFProjection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFScale",5,35⟩,by decide,by decide⟩
]

def batch341 : List Edge := [
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFSharp",5,31⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFSmall",5,36⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFSpin",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFStatic",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFSymmetry",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFSymplectic",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFTransverse",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFVacuum",5,31⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFWide",5,35⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.AxisFTests",12,0⟩,⟨"SeedCore.V5.Sector.AxisFZero",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.B1Charged",12,0⟩,⟨"SeedCore.V5.YangMills.B1ChargedAxis",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.B1Charged",12,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictBalanced",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.B1Charged",12,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictExamples",5,15⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.B1Restrict",12,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictBalanced",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.B1Restrict",12,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCoherent",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.B1Restrict",12,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictCubeFlow",5,20⟩,by decide,by decide⟩
]

def batch342 : List Edge := [
  ⟨⟨"Wave94Tests.B1Restrict",12,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictDelay",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.B1Restrict",12,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictEstimate",5,12⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.B1Restrict",12,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictFieldCauchy",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.B1Restrict",12,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictFramed",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.B1Restrict",12,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictPrincipalFlow",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.B1Restrict",12,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictTopological",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.B1Restrict",12,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictUnbounded",5,14⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.B1YM",12,0⟩,⟨"SeedCore.V5.YangMills.B1YMSystem",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.B2Scalar",12,0⟩,⟨"SeedCore.V5.Yukawa.B2Scalar",5,9⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAAbstract",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAAction",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAAffine",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAAlternating",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAAngles",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAApprox",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAAxes",5,13⟩,by decide,by decide⟩
]

def batch343 : List Edge := [
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAAxial",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchABijection",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchABound",5,14⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchACanonical",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchACentral",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchACharge",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAChoice",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchACircle",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAClassification",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAClosed",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchACompactAxis",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAConnectivity",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAContinuity",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchACut",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchADiagonal",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchADiscrete",5,20⟩,by decide,by decide⟩
]

def batch344 : List Edge := [
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchADisplacement",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAEdges",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAExp",5,12⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAFibres",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAField",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAFirstClass",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAFlat",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAFlip",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAForm",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAGauss",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAGradient",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAGroup",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAHamiltonian",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAInfimum",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAInfinitesimal",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchALimits",5,21⟩,by decide,by decide⟩
]

def batch345 : List Edge := [
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchALocal",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchALower",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAMaximal",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAMirror",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAMoment",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchANeutral",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchANoAction",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchANormalizer",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAOffAxis",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrbit",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrientation",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonal",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalEdges",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalGrid",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalMatter",5,31⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalPath",5,29⟩,by decide,by decide⟩
]

def batch346 : List Edge := [
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalRange",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalSharp",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalSteps",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAOrthogonalTotal",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAPauli",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAPlate",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAPolar",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAPrincipal",5,13⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAProbeBounds",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAProbeLocal",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAProbePath",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAProbeSharp",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAProbeTangent",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAProbes",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAProjection",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchARadial",5,14⟩,by decide,by decide⟩
]

def batch347 : List Edge := [
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchARebranch",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchARecords",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAReflection",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAResonance",5,14⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAResults",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchARigidity",5,13⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAScope",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchASeparation",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchASignBound",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchASignedFlat",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchASignedState",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchASigns",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchASlope",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchASpectral",5,13⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAStrict",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchATiles",5,22⟩,by decide,by decide⟩
]

def batch348 : List Edge := [
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchATorsion",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchATransport",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAUniform",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAUnique",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAWalls",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAWard",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAWeyl",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.BchATests",12,0⟩,⟨"SeedCore.V5.LiePotential.BchAWitness",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestActive",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestAlignment",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestAlternating",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestAngle",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestBands",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestCanonical",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestCharge",5,10⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestCombined",5,33⟩,by decide,by decide⟩
]

def batch349 : List Edge := [
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestCounter",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestDensity",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestDeparture",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestEmbed",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestEscape",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestExcitation",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestFlow",5,11⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestFrozen",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestFull",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestGrade",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestGradeAxis",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestHelicity",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestIntersect",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestJoint",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestLattice",5,1⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestNoExtension",5,33⟩,by decide,by decide⟩
]

def batch350 : List Edge := [
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestParitySign",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestQuarter",5,12⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestRadial",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestReverse",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestScalar",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestSharp",5,35⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestSheets",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestSigns",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestSpatial",5,11⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestSwap",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestSymmetries",5,31⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestTangent",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestTilt",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestVariation",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestWeyl",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestYMParity",5,29⟩,by decide,by decide⟩
]

def batch351 : List Edge := [
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestYMParityCost",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestYMShift",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestYMTurn",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.CPTestTests",12,0⟩,⟨"SeedCore.V5.Sector.CPTestYukawa",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCAction",5,15⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCActive",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCAdjoint",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCAllHiggs",5,35⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCAlternating",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCArithmetic",5,39⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCAxial",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCBackground",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCBackgroundEnergy",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCBalance",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCBlocks",5,13⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCBonds",5,21⟩,by decide,by decide⟩
]

def batch352 : List Edge := [
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCBranchBound",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCCanonical",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCCharacter",5,11⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCChiral",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCClifford",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCColour",5,11⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCCompensation",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCCopies",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCCopySignal",5,31⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCCriterion",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCCurrentBound",5,36⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCCurrentExact",5,37⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCCycle",5,39⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCCycleBound",5,40⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCDataLift",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCDataRigidity",5,35⟩,by decide,by decide⟩
]

def batch353 : List Edge := [
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCDetect",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCDilation",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCDilationEnergy",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCDipoleCurve",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCDipoles",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCDivisor",5,38⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCEdgeEnergy",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCEnergy",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCExact",5,36⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCExtension",5,35⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCFibreMetric",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCFiniteOrbit",5,13⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCFit",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCFlavour",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCFlavourBonds",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCForms",5,14⟩,by decide,by decide⟩
]

def batch354 : List Edge := [
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCFourVectors",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCFrames",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCFrequency",5,12⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCFrontier",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCFundamental",5,10⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCGauss",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCGenerator",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCGlobalExact",5,48⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCGradedGauge",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCGradedVariation",5,37⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCGrading",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCGroupScale",5,35⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCHarmonic",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCHiggs",5,12⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCHiggsEnergy",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCHiggsLink",5,17⟩,by decide,by decide⟩
]

def batch355 : List Edge := [
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCHiggsProbe",5,15⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCHopSquare",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCIsometry",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCJR",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCJoint",5,31⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCJointBond",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCJointLaw",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCJointVacuum",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCKinetic",5,31⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCKramers",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCLineModel",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCLines",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCLinkTest",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCLocalAction",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCLocalGauss",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCLocalUnique",5,29⟩,by decide,by decide⟩
]

def batch356 : List Edge := [
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCLoopSign",5,37⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCMarker",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCMinimum",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCMissing",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCMoment",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCMultiplicity",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCNaive",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCNeutralSite",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCNoGo",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCNonlinear",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCNonlocal",5,35⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCNonlocalPair",5,45⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCObservableExact",5,44⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCOnsite",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCOperator",5,15⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCOrbit",5,30⟩,by decide,by decide⟩
]

def batch357 : List Edge := [
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCOrbitBase",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCOrbitMap",5,36⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCOrbitPeriod",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCPadding",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCPairLines",5,43⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCParameter",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCParity",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCPartners",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCPencil",5,12⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCPeriodic",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCPinning",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCPlacements",5,47⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCPolar",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCProbes",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCProduct",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCProjectors",5,31⟩,by decide,by decide⟩
]

def batch358 : List Edge := [
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCPureLines",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCQuadratic",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCRadial",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCReal",5,12⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCRealBound",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCRealLinear",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCRegular",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCRegularCode",5,46⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCResidual",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCResults",5,49⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCRigidity",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSaturation",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCScalarSite",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSelfLink",5,41⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSeparation",5,38⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSharp",5,18⟩,by decide,by decide⟩
]

def batch359 : List Edge := [
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCShiftedPair",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSignHiggs",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSignTwist",5,36⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSinglePair",5,42⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSite",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSources",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSpectral",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSphereBound",5,38⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSphereLine",5,37⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSpherePhase",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSphereTest",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCStagger",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCStateBound",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCStateExact",5,37⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCStatePack",5,31⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSupport",5,34⟩,by decide,by decide⟩
]

def batch360 : List Edge := [
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCSwap",5,31⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCTangent",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCTrace",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCTransport",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCTwoEnds",5,37⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCUnified",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCUniversal",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCVacuum",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCVacuumLift",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCVariation",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCWeighted",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCWeyl",5,12⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.ChargeCTests",12,0⟩,⟨"SeedCore.V5.Charge.ChargeCWilson",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBAcceleration",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBAdjoint",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBAxis",5,22⟩,by decide,by decide⟩
]

def batch361 : List Edge := [
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBAxisFlow",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBAxisForces",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBAxisLaw",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBCancellation",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBCentre",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBCompatible",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBCorrection",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBCurl",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBCurvature",5,31⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBDefect",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBEnergy",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBFlow",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBFrames",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBGauge",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBGauss",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBLarge",5,33⟩,by decide,by decide⟩
]

def batch362 : List Edge := [
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBLocal",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBMaxwell",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBModel",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBNoether",5,31⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBProjection",5,32⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBReduction",5,31⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBRegular",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBResult",5,36⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBSecond",5,31⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBSmallAngle",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBStartup",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBStationary",5,35⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBSurjective",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBTransport",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBWard",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.FaceBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.FaceBWitness",5,32⟩,by decide,by decide⟩
]

def batch363 : List Edge := [
  ⟨⟨"Wave94Tests.GaugeUTests",12,0⟩,⟨"SeedCore.V5.Unification.GaugeUAction",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GaugeUTests",12,0⟩,⟨"SeedCore.V5.Unification.GaugeUForce",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GaugeUTests",12,0⟩,⟨"SeedCore.V5.Unification.GaugeUFrame",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GaugeUTests",12,0⟩,⟨"SeedCore.V5.Unification.GaugeUGauss",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GaugeUTests",12,0⟩,⟨"SeedCore.V5.Unification.GaugeUMatter",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GaugeUTests",12,0⟩,⟨"SeedCore.V5.Unification.GaugeUMotion",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GaugeUTests",12,0⟩,⟨"SeedCore.V5.YangMills.B1YMTilt",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUAcceleration",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUAccelerationForce",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUAmbient",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUCauchy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUCharged",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUCoercive",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUContinuation",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUDrift",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUEnergy",5,22⟩,by decide,by decide⟩
]

def batch364 : List Edge := [
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUFlat",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUFlow",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUMatter",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUMaxwell",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthURates",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUSaturation",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUSharp",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUVacuum",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.Unification.GrowthUValidity",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.GrowthUTests",12,0⟩,⟨"SeedCore.V5.YangMills.B1RescaledGauss",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JacBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.JacBBalance",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JacBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.JacBCandidate",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JacBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.JacBCounterterm",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JacBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.JacBFace",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JacBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.JacBForce",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JacBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.JacBJacobi",5,19⟩,by decide,by decide⟩
]

def batch365 : List Edge := [
  ⟨⟨"Wave94Tests.JacBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.JacBKinetic",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JacBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.JacBLink",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JacBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.JacBModel",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JacBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.JacBOrbit",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JacBTests",12,0⟩,⟨"SeedCore.V5.FaceFlux.JacBSystem",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JetFiniteTests",12,0⟩,⟨"SeedCore.V5.Sector.JetFinite",5,3⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JetFiniteTests",12,0⟩,⟨"SeedCore.V5.Sector.JetFiniteAdjoin",5,1⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JetFiniteTests",12,0⟩,⟨"SeedCore.V5.Sector.JetFiniteBound",5,4⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JetFiniteTests",12,0⟩,⟨"SeedCore.V5.Sector.JetFiniteData",5,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JetFiniteTests",12,0⟩,⟨"SeedCore.V5.Sector.JetFiniteIdeal",5,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JetFiniteTests",12,0⟩,⟨"SeedCore.V5.Sector.JetFiniteODE",5,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JetFiniteTests",12,0⟩,⟨"SeedCore.V5.Sector.JetFiniteSpan",5,2⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.JetFiniteTests",12,0⟩,⟨"SeedCore.V5.Sector.JetFiniteZeros",5,4⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAAcceleration",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAAxis",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAAxisForces",5,21⟩,by decide,by decide⟩
]

def batch366 : List Edge := [
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAAxisHamilton",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieACurl",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieADegenerate",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieADifferential",5,16⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAEdges",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAEnergy",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAExtension",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAFixed",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAFlow",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAForceRank",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAForces",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAFrame",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAGaugeLift",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAGauss",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAGaussLoss",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAGlobal",5,20⟩,by decide,by decide⟩
]

def batch367 : List Edge := [
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAGrading",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAHamilton",5,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAInitial",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAInvariant",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieALayer",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieALinks",5,15⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAMoment",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieANoether",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAParity",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAProjection",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAPulse",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieARadial",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieARadialCriterion",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieARadialFlow",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieARadialGauge",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieARadialGauss",5,25⟩,by decide,by decide⟩
]

def batch368 : List Edge := [
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieARadialGlobal",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieARadialHamilton",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieARank",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAReduction",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieASeparation",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieASpinModes",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAStagger",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieASymmetry",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieATwo",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAUniform",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAWitness",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LieATests",12,0⟩,⟨"SeedCore.V5.LiePotential.LieAYukawa",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LightUTests",12,0⟩,⟨"SeedCore.V5.Witness.LightUCurrent",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LightUTests",12,0⟩,⟨"SeedCore.V5.Witness.LightUEnergy",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LightUTests",12,0⟩,⟨"SeedCore.V5.Witness.LightUFlux",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LightUTests",12,0⟩,⟨"SeedCore.V5.Witness.LightUGrid",5,22⟩,by decide,by decide⟩
]

def batch369 : List Edge := [
  ⟨⟨"Wave94Tests.LightUTests",12,0⟩,⟨"SeedCore.V5.Witness.LightULocal",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LightUTests",12,0⟩,⟨"SeedCore.V5.Witness.LightUMatter",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LightUTests",12,0⟩,⟨"SeedCore.V5.Witness.LightUODE",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LightUTests",12,0⟩,⟨"SeedCore.V5.Witness.LightUSolution",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LightUTests",12,0⟩,⟨"SeedCore.V5.Witness.LightUSpin",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LightUTests",12,0⟩,⟨"SeedCore.V5.Witness.LightUWitness",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LocalFTests",12,0⟩,⟨"SeedCore.V5.Unification.LocalF",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LocalFTests",12,0⟩,⟨"SeedCore.V5.Unification.LocalFMatter",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LockUTests",12,0⟩,⟨"SeedCore.V5.Sector.LockU",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LockUTests",12,0⟩,⟨"SeedCore.V5.Sector.LockUAction",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LockUTests",12,0⟩,⟨"SeedCore.V5.Sector.LockUAlgebra",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LockUTests",12,0⟩,⟨"SeedCore.V5.Sector.LockUAlignment",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LockUTests",12,0⟩,⟨"SeedCore.V5.Sector.LockUDynamics",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LockUTests",12,0⟩,⟨"SeedCore.V5.Sector.LockUEnergy",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LockUTests",12,0⟩,⟨"SeedCore.V5.Sector.LockUGauss",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LockUTests",12,0⟩,⟨"SeedCore.V5.Sector.LockUMatter",5,24⟩,by decide,by decide⟩
]

def batch370 : List Edge := [
  ⟨⟨"Wave94Tests.LockUTests",12,0⟩,⟨"SeedCore.V5.Sector.LockUProjection",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LockUTests",12,0⟩,⟨"SeedCore.V5.Sector.LockUPropagation",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.LockUTests",12,0⟩,⟨"SeedCore.V5.Sector.LockUShape",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUStanding",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridBounds",5,36⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridCompanion",5,36⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridDescent",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridEnergy",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridFields",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridJoint",5,37⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridLaunch",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridMotion",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridPeriod",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridProbe",5,35⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridRadial",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridRates",5,36⟩,by decide,by decide⟩
]

def batch371 : List Edge := [
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridSites",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridSlab",5,33⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridV4",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.PullGridTests",12,0⟩,⟨"SeedCore.V5.Witness.PullGridWitness",5,35⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialU",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUAmplitude",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUBoson",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUClock",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUCopy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUCriterion",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUData",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUDelay",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUFrozen",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUModes",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUPeriod",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUPeriodic",5,32⟩,by decide,by decide⟩
]

def batch372 : List Edge := [
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUPolar",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUPolarSolution",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUQuartic",5,31⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUQuarticEq",5,30⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialURate",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUSites",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUSources",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUSpin",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUStanding",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUUniform",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.RadialUTests",12,0⟩,⟨"SeedCore.V5.Sector.RadialUWave",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUAction",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUAlgebra",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUAligned",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUCurl",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUDefect",5,27⟩,by decide,by decide⟩
]

def batch373 : List Edge := [
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUEnergy",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUFeedback",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUFixed",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUInitial",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUInterference",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUMotion",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUNeutral",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUObstruction",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUPopulation",5,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinURadial",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUScalar",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUSharp",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUSupport",5,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUSymplectic",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUWave",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUWitness",5,26⟩,by decide,by decide⟩
]

def batch374 : List Edge := [
  ⟨⟨"Wave94Tests.SpinUTests",12,0⟩,⟨"SeedCore.V5.Sector.SpinUYukawa",5,28⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.WardUTests",12,0⟩,⟨"SeedCore.V5.Unification.UniData",5,20⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.WardUTests",12,0⟩,⟨"SeedCore.V5.Unification.UniLocal",5,21⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.WardUTests",12,0⟩,⟨"SeedCore.V5.Unification.WardUBoson",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.WardUTests",12,0⟩,⟨"SeedCore.V5.Unification.WardUContinuity",5,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.WardUTests",12,0⟩,⟨"SeedCore.V5.Unification.WardUGauss",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.WardUTests",12,0⟩,⟨"SeedCore.V5.Unification.WardUSpin",5,22⟩,by decide,by decide⟩,
  ⟨⟨"Wave94Tests.WardUTests",12,0⟩,⟨"SeedCore.V5.YangMills.B1YMTilt",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave95Tests.B8Courant",12,0⟩,⟨"SeedCore.V5.Green.B8CourantCriterion",6,26⟩,by decide,by decide⟩,
  ⟨⟨"Wave95Tests.B8Courant",12,0⟩,⟨"SeedCore.V5.Green.B8CourantRatio",6,23⟩,by decide,by decide⟩,
  ⟨⟨"Wave95Tests.B8Energy",12,0⟩,⟨"SeedCore.V5.Green.B8Longitudinal",6,7⟩,by decide,by decide⟩,
  ⟨⟨"Wave95Tests.B8Energy",12,0⟩,⟨"SeedCore.V5.Green.B8Slow",6,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave95Tests.B8Energy",12,0⟩,⟨"SeedCore.V5.Green.B8Timed",6,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave95Tests.B8Physical",12,0⟩,⟨"SeedCore.L6_VariantB",6,5⟩,by decide,by decide⟩,
  ⟨⟨"Wave95Tests.B8Physical",12,0⟩,⟨"SeedCore.V5.Green.B8Physical",6,5⟩,by decide,by decide⟩,
  ⟨⟨"Wave95Tests.B8Sharp",12,0⟩,⟨"SeedCore.V5.Green.B8Sharp",6,9⟩,by decide,by decide⟩
]

def batch375 : List Edge := [
  ⟨⟨"Wave95Tests.B8Transport",12,0⟩,⟨"SeedCore.V5.Green.B8Transport",6,6⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.B1Cap",12,0⟩,⟨"SeedCore.V5.YangMills.B1Cap",7,2⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.B1Cap",12,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictNoGo",5,11⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.CoreTests",12,0⟩,⟨"SeedCore.V5.Unification.B1Unification_probe",7,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"SeedCore.V5.EYMH.EYMHBirkhoff_probe",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"SeedCore.V5.Green.GreenAsymptoticsAndJointLimit_probe",6,27⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"SeedCore.V5.Hydrogen.HydrogenHilbertFock_probe",5,29⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"SeedCore.V5.Monopole.BPSTopologicalDegree_probe",5,34⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"SeedCore.V5.Optics.FermatAndCFLBoundary_probe",5,25⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"SeedCore.V5.Unification.B1Unification_probe",7,19⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"SeedCore.V5.YangMills.DynamicSU2YMH_probe",7,3⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"SeedCore.V5.Zeeman.RellichAndWilsonZeeman_probe",5,24⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"SeedCoreV2PortalIndex",11,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave91Tests.B3Boundary",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave91Tests.B3Flux",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave91Tests.B3Hom",12,0⟩,by decide,by decide⟩
]

def batch376 : List Edge := [
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave91Tests.B3Int",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave91Tests.B7Rel",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave91Tests.B8Delta",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave91Tests.B8Green",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave91Tests.B8Inversion",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave91Tests.B8Multiplier",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave91Tests.B8PhysicalGreen",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave91Tests.B8Riemann",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave92Tests.B6Compact",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave92Tests.B6Cover",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave92Tests.B6Fock",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave92Tests.B6Hilbert",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave92Tests.B6Sphere",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave92Tests.B6Spin",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave92Tests.B7Applied",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave92Tests.B7Color",12,0⟩,by decide,by decide⟩
]

def batch377 : List Edge := [
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave92Tests.B7Wilson",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave93Tests.B4Birk",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave93Tests.B4EY",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave93Tests.B4Metric",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave93Tests.B4Optics",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave93Tests.B5Bend",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave93Tests.B5CFL",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave93Tests.B5Ray",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave93Tests.B5Shapiro",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave93Tests.B5Stationary",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.AxisFTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.B1Charged",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.B1Restrict",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.B1YM",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.B2Scalar",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.BchATests",12,0⟩,by decide,by decide⟩
]

def batch378 : List Edge := [
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.CPTestTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.ChargeCTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.FaceBTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.GaugeUTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.GrowthUTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.JacBTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.JetFiniteTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.LieATests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.LightUTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.LocalFTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.LockUTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.PullGridTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.RadialUTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.SpinUTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave94Tests.WardUTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave95Tests.B8Courant",12,0⟩,by decide,by decide⟩
]

def batch379 : List Edge := [
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave95Tests.B8Energy",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave95Tests.B8Physical",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave95Tests.B8Sharp",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave95Tests.B8Transport",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave96Tests.B1Cap",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave96Tests.CoreTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave96Tests.PairNTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.Coverage",13,0⟩,⟨"Wave96Tests.UnificationTests",12,0⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.PairNTests",12,0⟩,⟨"SeedCore.V5.Witness.PairNConjugation",5,14⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.PairNTests",12,0⟩,⟨"SeedCore.V5.Witness.PairNEdge",5,17⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.PairNTests",12,0⟩,⟨"SeedCore.V5.Witness.PairNInformation",7,6⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.PairNTests",12,0⟩,⟨"SeedCore.V5.Witness.PairNInitial",7,4⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.PairNTests",12,0⟩,⟨"SeedCore.V5.Witness.PairNSharp",5,18⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.PairNTests",12,0⟩,⟨"SeedCore.V5.Witness.PairNUniform",7,5⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.PairNTests",12,0⟩,⟨"SeedCore.V5.YangMills.B1RestrictSources",5,12⟩,by decide,by decide⟩,
  ⟨⟨"Wave96Tests.UnificationTests",12,0⟩,⟨"SeedCore.V5.Unification.B1Unification_probe",7,19⟩,by decide,by decide⟩
]

def verifiedEdges : List Edge := [
  batch000,
  batch001,
  batch002,
  batch003,
  batch004,
  batch005,
  batch006,
  batch007,
  batch008,
  batch009,
  batch010,
  batch011,
  batch012,
  batch013,
  batch014,
  batch015,
  batch016,
  batch017,
  batch018,
  batch019,
  batch020,
  batch021,
  batch022,
  batch023,
  batch024,
  batch025,
  batch026,
  batch027,
  batch028,
  batch029,
  batch030,
  batch031,
  batch032,
  batch033,
  batch034,
  batch035,
  batch036,
  batch037,
  batch038,
  batch039,
  batch040,
  batch041,
  batch042,
  batch043,
  batch044,
  batch045,
  batch046,
  batch047,
  batch048,
  batch049,
  batch050,
  batch051,
  batch052,
  batch053,
  batch054,
  batch055,
  batch056,
  batch057,
  batch058,
  batch059,
  batch060,
  batch061,
  batch062,
  batch063,
  batch064,
  batch065,
  batch066,
  batch067,
  batch068,
  batch069,
  batch070,
  batch071,
  batch072,
  batch073,
  batch074,
  batch075,
  batch076,
  batch077,
  batch078,
  batch079,
  batch080,
  batch081,
  batch082,
  batch083,
  batch084,
  batch085,
  batch086,
  batch087,
  batch088,
  batch089,
  batch090,
  batch091,
  batch092,
  batch093,
  batch094,
  batch095,
  batch096,
  batch097,
  batch098,
  batch099,
  batch100,
  batch101,
  batch102,
  batch103,
  batch104,
  batch105,
  batch106,
  batch107,
  batch108,
  batch109,
  batch110,
  batch111,
  batch112,
  batch113,
  batch114,
  batch115,
  batch116,
  batch117,
  batch118,
  batch119,
  batch120,
  batch121,
  batch122,
  batch123,
  batch124,
  batch125,
  batch126,
  batch127,
  batch128,
  batch129,
  batch130,
  batch131,
  batch132,
  batch133,
  batch134,
  batch135,
  batch136,
  batch137,
  batch138,
  batch139,
  batch140,
  batch141,
  batch142,
  batch143,
  batch144,
  batch145,
  batch146,
  batch147,
  batch148,
  batch149,
  batch150,
  batch151,
  batch152,
  batch153,
  batch154,
  batch155,
  batch156,
  batch157,
  batch158,
  batch159,
  batch160,
  batch161,
  batch162,
  batch163,
  batch164,
  batch165,
  batch166,
  batch167,
  batch168,
  batch169,
  batch170,
  batch171,
  batch172,
  batch173,
  batch174,
  batch175,
  batch176,
  batch177,
  batch178,
  batch179,
  batch180,
  batch181,
  batch182,
  batch183,
  batch184,
  batch185,
  batch186,
  batch187,
  batch188,
  batch189,
  batch190,
  batch191,
  batch192,
  batch193,
  batch194,
  batch195,
  batch196,
  batch197,
  batch198,
  batch199,
  batch200,
  batch201,
  batch202,
  batch203,
  batch204,
  batch205,
  batch206,
  batch207,
  batch208,
  batch209,
  batch210,
  batch211,
  batch212,
  batch213,
  batch214,
  batch215,
  batch216,
  batch217,
  batch218,
  batch219,
  batch220,
  batch221,
  batch222,
  batch223,
  batch224,
  batch225,
  batch226,
  batch227,
  batch228,
  batch229,
  batch230,
  batch231,
  batch232,
  batch233,
  batch234,
  batch235,
  batch236,
  batch237,
  batch238,
  batch239,
  batch240,
  batch241,
  batch242,
  batch243,
  batch244,
  batch245,
  batch246,
  batch247,
  batch248,
  batch249,
  batch250,
  batch251,
  batch252,
  batch253,
  batch254,
  batch255,
  batch256,
  batch257,
  batch258,
  batch259,
  batch260,
  batch261,
  batch262,
  batch263,
  batch264,
  batch265,
  batch266,
  batch267,
  batch268,
  batch269,
  batch270,
  batch271,
  batch272,
  batch273,
  batch274,
  batch275,
  batch276,
  batch277,
  batch278,
  batch279,
  batch280,
  batch281,
  batch282,
  batch283,
  batch284,
  batch285,
  batch286,
  batch287,
  batch288,
  batch289,
  batch290,
  batch291,
  batch292,
  batch293,
  batch294,
  batch295,
  batch296,
  batch297,
  batch298,
  batch299,
  batch300,
  batch301,
  batch302,
  batch303,
  batch304,
  batch305,
  batch306,
  batch307,
  batch308,
  batch309,
  batch310,
  batch311,
  batch312,
  batch313,
  batch314,
  batch315,
  batch316,
  batch317,
  batch318,
  batch319,
  batch320,
  batch321,
  batch322,
  batch323,
  batch324,
  batch325,
  batch326,
  batch327,
  batch328,
  batch329,
  batch330,
  batch331,
  batch332,
  batch333,
  batch334,
  batch335,
  batch336,
  batch337,
  batch338,
  batch339,
  batch340,
  batch341,
  batch342,
  batch343,
  batch344,
  batch345,
  batch346,
  batch347,
  batch348,
  batch349,
  batch350,
  batch351,
  batch352,
  batch353,
  batch354,
  batch355,
  batch356,
  batch357,
  batch358,
  batch359,
  batch360,
  batch361,
  batch362,
  batch363,
  batch364,
  batch365,
  batch366,
  batch367,
  batch368,
  batch369,
  batch370,
  batch371,
  batch372,
  batch373,
  batch374,
  batch375,
  batch376,
  batch377,
  batch378,
  batch379
].flatten

def Direct (s t : Node) : Prop := ∃ e ∈ verifiedEdges, e.src = s ∧ e.dst = t

theorem step {s t : Node} (h : Direct s t) : t.rank < s.rank ∧ t.layer ≤ s.layer := by
  obtain ⟨e,_,rfl,rfl⟩ := h
  exact ⟨e.desc,e.respects⟩

theorem descent {s t : Node} (h : Relation.TransGen Direct s t) :
    t.rank < s.rank ∧ t.layer ≤ s.layer := by
  induction h with
  | single h => exact step h
  | tail _ h ih => exact ⟨(step h).1.trans ih.1,(step h).2.trans ih.2⟩

theorem no_cycle (s : Node) : ¬ Relation.TransGen Direct s s :=
  fun h => (Nat.lt_irrefl _) (descent h).1

theorem no_backward {s t : Node} (h : s.layer < t.layer) :
    ¬ Relation.TransGen Direct s t :=
  fun p => Nat.not_le.mpr h (descent p).2

theorem original_count : SeedCoreV2Registry.Wave33B.entries.length = 100 :=
  SeedCoreV2Registry.Wave33B.module_count

theorem original_architecture : SeedCore.L7_UnifiedArchitectureV4.UnifiedArchitectureV4 :=
  SeedCore.L7_UnifiedArchitectureV4.unifiedV4

end SeedCore.V5.Coverage
