#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
JOBS="${JOBS:-4}"
if ! [[ "$JOBS" =~ ^[1-9][0-9]*$ ]]; then
  echo "JOBS must be a positive integer" >&2
  exit 1
fi

# Use one list for comparison with the Lean environment and for kernel replay.
modules=(
  Leaves.M12_ConditionalFieldProbe
  Plane
  Pulse
  ReferencePulse
  SID_Canonical.Act0_UnifiedPrimitives
  SeedAlternatives
  SeedCore.Bridges.Book_LekcjaModulo_CircleBridge
  SeedCore.Bridges.Condense_CanonicalCharts_Bridge
  SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge
  SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
  SeedCore.Bridges.Gravity_ClockRedshift_Bridge
  SeedCore.Bridges.Hilbert_PauliQubit_Bridge
  SeedCore.Bridges.Matter_BandMass_Bridge
  SeedCore.Bridges.Matter_ChangingGeometry_Bridge
  SeedCore.Bridges.Matter_ClockDirac_Bridge
  SeedCore.Bridges.Matter_ClockInertia_Bridge
  SeedCore.Bridges.Matter_DelayGeometry_Bridge
  SeedCore.Bridges.Matter_GeometricGap_Bridge
  SeedCore.Bridges.Matter_Inertia_Bridge
  SeedCore.Bridges.Matter_InvariantMass_Bridge
  SeedCore.Bridges.Matter_RestFrame_Bridge
  SeedCore.Bridges.Matter_SelfClock_Bridge
  SeedCore.Bridges.Matter_SpatialMode_Bridge
  SeedCore.Bridges.Matter_ThreeAxisBand_Bridge
  SeedCore.Bridges.Matter_WalkGenerator_Bridge
  SeedCore.Bridges.TDM240_BrickwallGenerator_Bridge
  SeedCore.Bridges.TDM240_CoexistingSites_Discharge
  SeedCore.Bridges.TDM240_ContinuumDiracWalk_Bridge
  SeedCore.Bridges.TDM240_CoupledEcho_VacuumBridge
  SeedCore.Bridges.TDM240_GlobalTransport_Bridge
  SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge
  SeedCore.Gates
  SeedCore.L0_Abstract
  SeedCore.L0_Seed
  SeedCore.L0_SpinorLorentz
  SeedCore.L0_SU2Characterization
  SeedCore.L0_RayActionAndPhaseSymmetry
  SeedCore.L1_Clock12_60
  SeedCore.L1_GeometricExtremaToClock
  SeedCore.L2_Memory240
  SeedCore.L2_DirectionHistoryMemory
  SeedCore.L3_LatticeHodge
  SeedCore.L3_LatticeNonAbelian
  SeedCore.L3_SL2CGravity
  SeedCore.L3_LinkTransport
  SeedCore.L4_ClockDiracWilson
  SeedCore.L4_DiracKramersAndWilsonSelection
  SeedCore.L4_DiracMaxwellBridge
  SeedCore.L4_DiracWilsonConservation
  SeedCore.L4_DiracWilsonMaxwell
  SeedCore.L4_DiracWilsonWellPosed
  SeedCore.L5_BlochHiggsJackiwRebbi
  SeedCore.L5_CoulombAndGreen
  SeedCore.L5_FockSphereAndMadelungBounds
  SeedCore.L5_DiracMaxwellPhysics
  SeedCore.L5_DiracMaxwellTwoSpecies
  SeedCore.L5_DiracQuantizationAndColorCenter
  SeedCore.L5_DiscreteConsistency
  SeedCore.L5_DiscreteIntegrator
  SeedCore.L5_GeorgiGlashowSpectrum
  SeedCore.L5_HiggsSelectionAndDerrickScale
  SeedCore.L5_MonopoleChargeBianchi
  SeedCore.L5_MonopoleBianchiBridge
  SeedCore.L5_WilsonLoopsAndConfinementBase
  SeedCore.L5_THooftProjectionAndDirac1D
  SeedCore.L5_Euclidean4DWilsonMC
  SeedCore.L5_THooftProjectorAndResidualU1
  SeedCore.L5_JR3DSymmetriesAnd4DBeta
  SeedCore.L5_BargmannPhaseAndBlochFiber
  SeedCore.L5_SUNConfinementAndOpticalMetric
  SeedCore.L5_BargmannChargeAndTwistedJR
  SeedCore.L5_WeakFieldOpticsIntegrals
  SeedCore.L5_TransverseMaxwellAndOpticsImpact
  SeedCore.L5_BargmannCounterexampleAndOpticsLink
  SeedCore.L5_OpticalMaxwellLattice
  SeedCore.L5_DiscreteOpticalInvariants
  SeedCore.L5_OpticalStabilityAndRemainder
  SeedCore.L5_SharpCFLAndFermatRay
  SeedCore.L5_CFLInstabilityAndNonlinearFermat
  SeedCore.L5_UnifiedEYMHPlebanski
  SeedCore.L5_BPSIntegralAndRNAsymptotics
  SeedCore.L5_CurvedJRAndLandauG2
  SeedCore.L5_LandauAbsAndHellmannFeynman
  SeedCore.L5_SpinorLLLAndChiralHF
  SeedCore.L5_SU3YangMillsDynamics
  SeedCore.L5_SeedLorentzLinks
  SeedCore.L5_SolitonNoGo
  SeedCore.L5_SpinMagneticAndNoether
  SeedCore.L6_UnifiedGates
  SeedCore.L6_UnifiedGatesV2
  SeedCore.L7_SeedUniverse
  SeedCore.L7_OneFlowTrajectory
  SeedCore.L8_LegacyCompat
  SeedCore.Spine
  SeedCore.L0_HilbertExchangeAndFlavorBounds
  SeedCore.L1_AxisSamplingAndDimension
  SeedCore.L2_OddAxisObstructionAndSheets
  SeedCore.L3_BondTransferAndWeightedLaplacian
  SeedCore.L5_BargmannTriangleAndKoideNoGo
  SeedCore.L1_PhaseSplitAndPeriodSignature
  SeedCore.L2_HistoryCoding240
  SeedCore.L2_OptimalPackingAndTetraReadout
  SeedCore.L3_GraphPhaseReductionAndFaceSigns
  SeedCore.L5_LinearChargeProbeAndDipoleBounds
  SeedCore.L3_R63Hodge
  SeedCore.L5_R63Optical
  SeedCore.L5_HopfEmbedding
  SeedCore.L5_JRChiralReduction
  SeedCore.L5_JRCurrent
  SeedCore.L5_EmbeddedJRMaxwell
  SeedCore.L5_SeedSelectionHypotheses
  SeedCore.L7_UnifiedArchitecture
  SeedCore.L5_BPSProfiles
  SeedCore.L5_BPSTail
  SeedCore.L5_BPSHedgehog
  SeedCore.L5_BPSConnection
  SeedCore.L5_BPSMinimum3D
  SeedCore.L5_BPSLocalization
  SeedCore.L5_SO4Lie
  SeedCore.L5_SO4Spin
  SeedCore.L5_SO4Shell
  SeedCore.L5_CoulombCasimir
  SeedCore.L5_HydrogenOperator
  SeedCore.L5_HydrogenLevels
  SeedCore.L6_LocalConsistency
  SeedCore.L6_FourierSymbols
  SeedCore.L6_LinearContinuum
  SeedCore.L6_LinearGauss
  SeedCore.L6_VariantB
  SeedCore.L6_NonlinearCoupledContinuumGate
  SeedCore.L6_StandingModes
  SeedCore.L6_LocalizationCriterion
  SeedCore.L7_CanonicalFlow
  SeedCore.L7_MeshCauchy
  SeedCore.L7_BlockPassage
  SeedCore.L7_SpatialCriterion
  SeedCore.L7_NeutralTrace
  SeedCore.L7_UnifiedArchitectureV4
  SeedCoreV2
  SeedCoreV2Registry
  SeedCoreV2PortalIndex
)
export SEED_REPLAY_LIST
SEED_REPLAY_LIST="$(printf '%s\n' "${modules[@]}")"

# Read the working sources before Lake can reuse a previous result.
python3 -B - <<'PY_SOURCE'
import hashlib, json, os, re
from pathlib import Path

def fail(reason):
    raise SystemExit(reason)

def proof_text(s):
    # Skip nested Lean comments and quoted literals, keeping token boundaries.
    i, depth = 0, 0
    while i < len(s):
        if s.startswith("/-", i):
            depth += 1
            yield " "
            i += 2
        elif depth and s.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif s.startswith("--", i):
            i = s.find("\n", i)
            if i < 0:
                return
        elif s[i] == '"':
            i += 1
            while i < len(s) and s[i] != '"':
                i += 2 if s[i] == "\\" else 1
            if i >= len(s):
                fail("Unterminated string")
            yield " "
            i += 1
        else:
            yield s[i]
            i += 1
    if depth:
        fail("Unterminated block comment")

modules = os.environ["SEED_REPLAY_LIST"].splitlines()
paths = [m.replace(".", "/") + ".lean" for m in modules]
actual = set()
for root, dirs, names in os.walk("."):
    dirs[:] = [d for d in dirs if d not in (".lake", ".git")]
    actual.update(str(Path(root, name)) for name in names if name.endswith(".lean"))
if len(paths) != 141 or len(actual) != 141 or set(paths) != actual:
    fail("Local sources differ from the 141 replay targets")
unchanged = {}
for m, f in zip(modules, paths):
    p = Path(f)
    if p.resolve() != Path.cwd() / f or not p.is_file():
        fail(f"Missing or linked source {f}")
    buf = p.read_bytes()
    code = "".join(proof_text(buf.decode("utf-8")))
    found = re.search(r"\b(?:axiom|axioms|partial|unsafe|native_decide|admit|sorry|sorryAx)\b", re.sub(
        r"#print\s+axioms\b", "#print", code))
    if found:
        fail(f"Forbidden Lean token {found[0]} in {f}")
    if m not in {
        "SeedCore.L6_LocalConsistency",
        "SeedCore.L6_FourierSymbols",
        "SeedCore.L6_LinearContinuum",
        "SeedCore.L6_LinearGauss",
        "SeedCore.L6_VariantB",
        "SeedCore.L6_NonlinearCoupledContinuumGate",
        "SeedCore.L6_StandingModes",
        "SeedCore.L6_LocalizationCriterion",
        "SeedCore.L7_CanonicalFlow",
        "SeedCore.L7_MeshCauchy",
        "SeedCore.L7_BlockPassage",
        "SeedCore.L7_SpatialCriterion",
        "SeedCore.L7_NeutralTrace",
        "SeedCore.L7_UnifiedArchitectureV4",
        "SeedCoreV2",
        "SeedCoreV2Registry",
        "SeedCoreV2PortalIndex",
    }:
        unchanged[f] = hashlib.sha256(buf).hexdigest()
raw = json.dumps(unchanged, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
if len(unchanged) != 124 or hashlib.sha256(raw).hexdigest() != "6ec87d4d7883ff509e7ac91260e893e2d1b16691e637fd838fbe6a53ac14b0d3":
    fail("Changed protected 33A Lean sources")
print("Checked 141 Lean sources and 124 unchanged modules from 33A.")
PY_SOURCE

echo "=== 1. Strict build of SeedCoreV2, SeedCoreV2Registry and SeedCoreV2PortalIndex (-DwarningAsError=true) ==="
lake --wfail build SeedCoreV2 SeedCoreV2Registry SeedCoreV2PortalIndex

echo "=== 2. Check the actual local import closure, strict layer order, isolation and axiom dependencies ==="
lake env lean -DwarningAsError=true --stdin <<'LEAN_AUDIT'
import SeedCoreV2PortalIndex
open Lean
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Layers 0 to 8, then aggregate, registry and index. An unnumbered helper
inherits the highest layer among its imports, including other helpers. -/
private def declaredLayer (m : Name) : Option Nat := do
  if m == `SeedCoreV2PortalIndex then return 11
  if m == `SeedCoreV2Registry then return 10
  if m == `SeedCoreV2 then return 9
  (List.range 9).find? fun k => m.toString.startsWith s!"SeedCore.L{k}_"

-- Lean loads dependencies first. The same-layer rank is the length of the
-- longest path within that layer. Missing predecessors include any cycle.
private def checkOrder (graph : List (Name × List Name)) :
    Elab.Command.CommandElabM Unit := do
  let mut ranks : NameMap (Nat × Nat) := {}
  let mut edges : Nat := 0
  let mut horizontal : Nat := 0
  for (m, deps) in graph do
    if ranks.contains m || deps.eraseDups != deps then
      throwError "Duplicate module or import at {m}"
    let mut above : Nat := 0
    for d in deps do
      let some (l, _) := ranks.find? d | throwError "Cycle or unordered import {m} -> {d}"
      above := max above l
    let level := (declaredLayer m).getD above
    if above > level then
      throwError "Upward dependency: {m} at L{level} reaches L{above}"
    let mut sub : Nat := 0
    for d in deps do
      let some (l, s) := ranks.find? d | throwError "Unknown dependency {d}"
      if l == level then
        sub := max sub (s + 1)
        if (declaredLayer m).isSome && (declaredLayer d).isSome then
          horizontal := horizontal + 1
    ranks := ranks.insert m (level, sub)
  for (m, deps) in graph do
    let some (l, s) := ranks.find? m | throwError "No rank for {m}"
    for d in deps do
      let some (k, t) := ranks.find? d | throwError "No rank for {d}"
      unless k < l || (k == l && t < s) do throwError "Non-decreasing edge {m} -> {d}"
      edges := edges + 1
  unless edges == 452 do throwError "Review changed local graph: {edges} edges"
  IO.println s!"Strict layer order: {edges}/{edges} edges, {horizontal} between modules of the same numbered layer. No upward dependencies or cycles."

run_cmd do
  let some raw ← IO.getEnv "SEED_REPLAY_LIST" | throwError "Missing replay list"
  let expected := (raw.splitOn "\n").map String.toName
  unless expected.length == 141 && expected.eraseDups.length == 141 do
    throwError "Expected exactly 141 distinct replay targets"
  let env ← getEnv
  let names := env.header.moduleNames
  let mut graph : Array (Name × List Name) := #[]
  let mut decls : Nat := 0
  let mut theorems : Nat := 0
  let mut direct : Nat := 0
  let additions := [`SeedCore.L4_DiracKramersAndWilsonSelection,
    `SeedCore.L5_HiggsSelectionAndDerrickScale, `SeedCore.L5_DiracQuantizationAndColorCenter,
    `SeedCore.L0_RayActionAndPhaseSymmetry,
    `SeedCore.L1_GeometricExtremaToClock,
    `SeedCore.L2_DirectionHistoryMemory,
    `SeedCore.L5_TransverseMaxwellAndOpticsImpact,
    `SeedCore.L5_FockSphereAndMadelungBounds,
    `SeedCore.L0_HilbertExchangeAndFlavorBounds,
    `SeedCore.L1_AxisSamplingAndDimension,
    `SeedCore.L2_OddAxisObstructionAndSheets,
    `SeedCore.L3_BondTransferAndWeightedLaplacian,
    `SeedCore.L5_BargmannTriangleAndKoideNoGo,
    `SeedCore.L1_PhaseSplitAndPeriodSignature,
    `SeedCore.L2_HistoryCoding240,
    `SeedCore.L2_OptimalPackingAndTetraReadout,
    `SeedCore.L3_GraphPhaseReductionAndFaceSigns,
    `SeedCore.L5_LinearChargeProbeAndDipoleBounds,
    `SeedCore.L3_R63Hodge,
    `SeedCore.L5_R63Optical,
    `SeedCore.L5_HopfEmbedding,
    `SeedCore.L5_JRChiralReduction,
    `SeedCore.L5_JRCurrent,
    `SeedCore.L5_EmbeddedJRMaxwell,
    `SeedCore.L5_SeedSelectionHypotheses,
    `SeedCore.L7_UnifiedArchitecture,
    `SeedCore.L5_BPSProfiles,
    `SeedCore.L5_BPSTail,
    `SeedCore.L5_BPSHedgehog,
    `SeedCore.L5_BPSConnection,
    `SeedCore.L5_BPSMinimum3D,
    `SeedCore.L5_BPSLocalization,
    `SeedCore.L5_SO4Lie,
    `SeedCore.L5_SO4Spin,
    `SeedCore.L5_SO4Shell,
    `SeedCore.L5_CoulombCasimir,
    `SeedCore.L5_HydrogenOperator,
    `SeedCore.L5_HydrogenLevels,
    `SeedCore.L6_LocalConsistency,
    `SeedCore.L6_FourierSymbols,
    `SeedCore.L6_LinearContinuum,
    `SeedCore.L6_LinearGauss,
    `SeedCore.L6_VariantB,
    `SeedCore.L6_NonlinearCoupledContinuumGate,
    `SeedCore.L6_StandingModes,
    `SeedCore.L6_LocalizationCriterion,
    `SeedCore.L7_CanonicalFlow,
    `SeedCore.L7_MeshCauchy,
    `SeedCore.L7_BlockPassage,
    `SeedCore.L7_SpatialCriterion,
    `SeedCore.L7_NeutralTrace,
    `SeedCore.L7_UnifiedArchitectureV4]
  let blocked := [`SeedCore.L5_LatticeQCD, `SeedCore.L5_ElectroweakChiral,
    `SeedCore.L5_SolitonAndDerrick, `SeedCore.L5_LatticeGravityGEM,
    `SeedExtensions, `SeedArithmetic, `TorusPhysics, `LekcjaModulo, `TorusPortalR4, `R4]
  for h : i in [:names.size] do
    let m := names[i]
    if blocked.any (fun b => b.isPrefixOf m) then
      throwError "Forbidden transitive dependency {m}"
    let source : System.FilePath := ((toString m).replace "." "/") ++ ".lean"
    unless ← source.pathExists do continue
    unless expected.contains m do throwError "Missing replay target for local module {m}"
    let md := env.header.moduleData[i]!
    let imports := (md.imports.toList.map (·.module)).filter (· != `Init)
    -- Pin the actual local imports of the 30B, 30C, 31A, 31B, 32, 33A and 33B additions, including same-layer edges.
    let localImports := imports.filter expected.contains
    let allowed := match m with
      | `SeedCore.L0_RayActionAndPhaseSymmetry => [`SeedCore.L0_Seed]
      | `SeedCore.L1_GeometricExtremaToClock => [`SeedCore.L0_RayActionAndPhaseSymmetry, `SeedCore.L1_Clock12_60]
      | `SeedCore.L2_DirectionHistoryMemory => [`SeedCore.L0_RayActionAndPhaseSymmetry, `SeedCore.L2_Memory240]
      | `SeedCore.L5_TransverseMaxwellAndOpticsImpact => [`SeedCore.L5_DiracMaxwellPhysics, `SeedCore.L5_OpticalMaxwellLattice, `SeedCore.L5_WeakFieldOpticsIntegrals]
      | `SeedCore.L5_FockSphereAndMadelungBounds => [`SeedCore.L0_RayActionAndPhaseSymmetry]
      | `SeedCore.L0_HilbertExchangeAndFlavorBounds => [`SeedCore.L0_RayActionAndPhaseSymmetry]
      | `SeedCore.L1_AxisSamplingAndDimension => [`SeedCore.L1_GeometricExtremaToClock]
      | `SeedCore.L2_OddAxisObstructionAndSheets => [`SeedCore.L1_GeometricExtremaToClock, `SeedCore.L2_Memory240]
      | `SeedCore.L3_BondTransferAndWeightedLaplacian => [`SeedCore.L0_RayActionAndPhaseSymmetry, `SeedCore.L3_LinkTransport, `SeedCore.L3_LatticeHodge]
      | `SeedCore.L5_BargmannTriangleAndKoideNoGo => [`SeedCore.L0_Abstract, `SeedCore.L0_RayActionAndPhaseSymmetry, `SeedCore.L5_BargmannPhaseAndBlochFiber]
      | `SeedCore.L1_PhaseSplitAndPeriodSignature => [`SeedCore.L1_GeometricExtremaToClock]
      | `SeedCore.L2_HistoryCoding240 => [`SeedCore.L1_AxisSamplingAndDimension, `SeedCore.L1_GeometricExtremaToClock, `SeedCore.L2_Memory240, `SeedCore.L0_Seed]
      | `SeedCore.L2_OptimalPackingAndTetraReadout => [`SeedCore.L1_GeometricExtremaToClock, `SeedCore.L1_PhaseSplitAndPeriodSignature, `SeedCore.L2_HistoryCoding240, `SeedCore.L2_OddAxisObstructionAndSheets]
      | `SeedCore.L3_GraphPhaseReductionAndFaceSigns => [`SeedCore.L3_BondTransferAndWeightedLaplacian, `SeedCore.L2_Memory240]
      | `SeedCore.L5_LinearChargeProbeAndDipoleBounds => [`SeedCore.L5_DiracQuantizationAndColorCenter, `SeedCore.L5_CoulombAndGreen]
      | `SeedCore.L3_R63Hodge => [`SeedCore.L3_BondTransferAndWeightedLaplacian]
      | `SeedCore.L5_R63Optical => [`SeedCore.L3_R63Hodge, `SeedCore.L5_DiscreteOpticalInvariants]
      | `SeedCore.L5_HopfEmbedding => [`SeedCore.L0_SU2Characterization, `SeedCore.L5_DiscreteIntegrator, `SeedCore.L5_THooftProjectorAndResidualU1]
      | `SeedCore.L5_JRChiralReduction => [`SeedCore.L5_HopfEmbedding]
      | `SeedCore.L5_JRCurrent => [`SeedCore.L5_JRChiralReduction]
      | `SeedCore.L5_EmbeddedJRMaxwell => [`SeedCore.L5_JRCurrent]
      | `SeedCore.L5_SeedSelectionHypotheses => [`SeedCore.L4_DiracKramersAndWilsonSelection, `SeedCore.L5_HiggsSelectionAndDerrickScale, `SeedCore.L5_DiracQuantizationAndColorCenter]
      | `SeedCore.L7_UnifiedArchitecture =>
        (SeedCoreV2Registry.Wave32.entries.map (·.sourceModule)).filter fun d =>
          d != `SeedCore.L8_LegacyCompat && d != `SeedCore.L7_UnifiedArchitecture
      | `SeedCore.L5_BPSProfiles => [`SeedCore.L5_BPSIntegralAndRNAsymptotics]
      | `SeedCore.L5_BPSTail => [`SeedCore.L5_BPSProfiles]
      | `SeedCore.L5_BPSHedgehog => [`SeedCore.L5_BPSTail, `SeedCore.L5_BargmannPhaseAndBlochFiber, `SeedCore.L5_HiggsSelectionAndDerrickScale]
      | `SeedCore.L5_BPSConnection => [`SeedCore.L5_BPSHedgehog, `SeedCore.L5_BPSProfiles]
      | `SeedCore.L5_BPSMinimum3D => [`SeedCore.L5_BPSConnection, `SeedCore.L5_CurvedJRAndLandauG2, `SeedCore.L5_BPSTail, `SeedCore.L5_BPSProfiles, `SeedCore.L5_HiggsSelectionAndDerrickScale]
      | `SeedCore.L5_BPSLocalization => [`SeedCore.L5_BPSHedgehog, `SeedCore.L5_BPSMinimum3D, `SeedCore.L5_BPSConnection]
      | `SeedCore.L5_SO4Lie => [`SeedCore.L5_FockSphereAndMadelungBounds, `SeedCore.L5_GeorgiGlashowSpectrum]
      | `SeedCore.L5_SO4Spin => []
      | `SeedCore.L5_SO4Shell => [`SeedCore.L5_SO4Spin]
      | `SeedCore.L5_CoulombCasimir => [`SeedCore.L5_HydrogenLevels, `SeedCore.L5_SO4Lie, `SeedCore.L5_SO4Shell]
      | `SeedCore.L5_HydrogenOperator => [`SeedCore.L5_CoulombCasimir]
      | `SeedCore.L5_HydrogenLevels => [`SeedCore.L5_FockSphereAndMadelungBounds]
      | `SeedCore.L6_LocalConsistency => [`SeedCore.L6_FourierSymbols]
      | `SeedCore.L6_FourierSymbols => [`SeedCore.L6_UnifiedGatesV2, `SeedCore.L5_TransverseMaxwellAndOpticsImpact]
      | `SeedCore.L6_LinearContinuum => [`SeedCore.L6_FourierSymbols, `SeedCore.L5_DiscreteIntegrator]
      | `SeedCore.L6_LinearGauss => [`SeedCore.L6_LinearContinuum]
      | `SeedCore.L6_VariantB => [`SeedCore.L6_LinearGauss, `SeedCore.L6_LinearContinuum]
      | `SeedCore.L6_NonlinearCoupledContinuumGate => [`SeedCore.L6_VariantB, `SeedCore.L6_LinearContinuum]
      | `SeedCore.L6_StandingModes => [`SeedCore.L6_UnifiedGatesV2, `SeedCore.L5_DiscreteIntegrator]
      | `SeedCore.L6_LocalizationCriterion => [`SeedCore.L6_StandingModes]
      | `SeedCore.L7_CanonicalFlow => [`SeedCore.L6_NonlinearCoupledContinuumGate, `SeedCore.L7_OneFlowTrajectory]
      | `SeedCore.L7_MeshCauchy => [`SeedCore.L7_CanonicalFlow]
      | `SeedCore.L7_BlockPassage => [`SeedCore.L7_MeshCauchy, `SeedCore.L6_LocalConsistency]
      | `SeedCore.L7_SpatialCriterion => [`SeedCore.L7_BlockPassage]
      | `SeedCore.L7_NeutralTrace => [`SeedCore.L7_SpatialCriterion, `SeedCore.L6_LinearContinuum]
      | `SeedCore.L7_UnifiedArchitectureV4 => [`SeedCore.L7_UnifiedArchitecture,
          `SeedCore.L5_BPSProfiles,
          `SeedCore.L5_BPSTail,
          `SeedCore.L5_BPSHedgehog,
          `SeedCore.L5_BPSConnection,
          `SeedCore.L5_BPSMinimum3D,
          `SeedCore.L5_BPSLocalization,
          `SeedCore.L5_SO4Lie,
          `SeedCore.L5_SO4Spin,
          `SeedCore.L5_SO4Shell,
          `SeedCore.L5_CoulombCasimir,
          `SeedCore.L5_HydrogenOperator,
          `SeedCore.L5_HydrogenLevels,
          `SeedCore.L6_LocalConsistency,
          `SeedCore.L6_FourierSymbols,
          `SeedCore.L6_LinearContinuum,
          `SeedCore.L6_LinearGauss,
          `SeedCore.L6_VariantB,
          `SeedCore.L6_NonlinearCoupledContinuumGate,
          `SeedCore.L6_StandingModes,
          `SeedCore.L6_LocalizationCriterion,
          `SeedCore.L7_CanonicalFlow,
          `SeedCore.L7_MeshCauchy,
          `SeedCore.L7_BlockPassage,
          `SeedCore.L7_SpatialCriterion,
          `SeedCore.L7_NeutralTrace]
      | _ => localImports
    if m == `SeedCore.L7_UnifiedArchitectureV4 then
      unless allowed.length == 26 && imports == allowed && !imports.contains `SeedCore.L8_LegacyCompat do
        throwError "V4 must import the original L7, twelve modules from 33A and thirteen from 33B"
    if m == `SeedCore.L7_UnifiedArchitecture && (allowed.length != 72 || imports != allowed) then
      throwError "Architecture must import exactly 65 earlier L0-L7 modules and seven Wave 32 modules"
    unless allowed == localImports do throwError "Unexpected 30B/30C/31A/31B/32/33A/33B dependencies at {m}"
    if m == `SeedCore.L5_FockSphereAndMadelungBounds && imports != allowed then
      throwError "The Fock and Madelung module must import only the L0 direction module"
    if m == `SeedCoreV2 then
      direct := imports.length
      unless direct == 100 && imports.eraseDups.length == 100 &&
          imports == SeedCoreV2Registry.Wave33B.entries.map (·.sourceModule) do
        throwError "Expected the 100 distinct registered core imports"
      unless additions.all imports.contains do
        throwError "Missing direct import of a Wave 29A, 30B, 30C, 31A, 31B, 32, 33A or 33B module"
    if m == `SeedCoreV2Registry && imports != [`SeedCoreV2, `Lean] then
      throwError "The registry imports only SeedCoreV2 and Lean"
    if m == `SeedCoreV2PortalIndex && imports != [`SeedCoreV2, `SeedCoreV2Registry] then
      throwError "The portal index must import exactly the aggregate and the registry"
    for dep in imports do
      if dep == `SeedCoreV2PortalIndex ||
          (dep == `SeedCoreV2Registry && m != `SeedCoreV2PortalIndex) ||
          (dep == `SeedCoreV2 && !([`SeedCoreV2Registry, `SeedCoreV2PortalIndex].contains m)) then
        throwError "Reverse import {m} -> {dep}"
      if (`SeedCore.L8_LegacyCompat).isPrefixOf dep && m != `SeedCoreV2 then
        throwError "Legacy import {m} -> {dep}"
      unless expected.contains dep || [`Mathlib, `Lean, `Std, `Init].any (·.isPrefixOf dep) do
        throwError "Unlisted dependency {m} -> {dep}"
      if m == `SeedCore.L0_SU2Characterization &&
          (`SeedCore).isPrefixOf dep && !([`SeedCore.L0_Abstract, `SeedCore.L0_SpinorLorentz].contains dep) then
        throwError "Invalid SU(2) dependency {dep}"
    graph := graph.push (m, localImports)
    for ci in md.constants do
      decls := decls + 1
      if let .thmInfo _ := ci then theorems := theorems + 1
      if let .axiomInfo _ := ci then throwError "Local axiom {ci.name}"
      if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any Expr.hasSorry then
        throwError "Incomplete declaration {ci.name} in {m}"
      for a in (← collectAxioms ci.name) do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "Unexpected axiom {a} in {ci.name} from {m}"
  let found := graph.toList.map Prod.fst
  unless found.length == 141 && expected.all found.contains && direct == 100 do
    throwError "Replay list differs from local closure. Missing {expected.filter (!found.contains ·)}"
  checkOrder graph.toList
  IO.println s!"Checked {direct}/100 direct imports and {found.length}/141 local modules in dependency order."
  IO.println s!"Axioms OK for {decls} local declarations ({theorems} theorem declarations including generated lemmas)."
  IO.println "No local axioms or incomplete proofs."
LEAN_AUDIT

# Include sources outside the closure. Match forbidden module prefixes at a token
# boundary so the local Book_LekcjaModulo_CircleBridge remains a valid import.
import_line='^[[:space:]]*((public|private|meta|all)[[:space:]]+)*import[[:space:]]+'
blocked='SeedCore\.L8_LegacyCompat|SeedCoreV2PortalIndex|SeedCoreV2Registry|SeedCoreV2|SeedExtensions|SeedArithmetic|TorusPhysics|LekcjaModulo|TorusPortalR4|R4'
if grep -rnE --include='*.lean' "${import_line}(.*[[:space:]])?(${blocked})([.[:space:]]|$)" SeedCore/; then
  echo "Forbidden legacy, reverse or external import inside SeedCore/" >&2
  exit 1
else
  status=$?
  [[ "$status" == 1 ]] || exit "$status"
fi

echo "=== 3. Kernel replay of all 141 local modules (leanchecker -v, -P ${JOBS}) ==="
replay_log="$(mktemp)"
trap 'rm -f "$replay_log"' EXIT
printf '%s\n' "${modules[@]}" | lake env xargs -P "${JOBS}" -n 1 leanchecker -v 2>&1 | tee "$replay_log"
python3 -B - "$replay_log" <<'PY_REPLAY'
from collections import Counter
import os, re, sys
from pathlib import Path

expected = Counter(os.environ["SEED_REPLAY_LIST"].splitlines())
output = Path(sys.argv[1]).read_text(encoding="utf-8")
seen = Counter(re.findall(r"^replaying (\S+)$", output, re.M))
if seen != expected or re.search(r"(?im)\b(?:warning|error):|sorryAx|panic|failed", output):
    raise SystemExit("Incomplete, duplicated or invalid kernel replay")
print(f"Verified the exact kernel replay list ({len(seen)}/141).")
PY_REPLAY
unset SEED_REPLAY_LIST
echo "OK: SEED v2 AUDITED CORE (100 core modules / 141 local modules, parallel -P ${JOBS}) verified."
