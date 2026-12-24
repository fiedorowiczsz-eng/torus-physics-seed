#!/usr/bin/env python3
"""Read the compiled SEED 33B environment and six frozen protocols, offline.

Python 3.9+ with only the standard library. Run after building the three Lake
targets. --numerics is a flat directory of the 30 unmodified registry files.
Only the requested JSON output is written. No rebuild or network is needed.
Add --check to reproduce and compare an existing JSON without rewriting it.

    python3 scripts/export_seed_portal_manifest.py --numerics DIR --output portal_manifest_33B.json

To verify the data digest, remove the top-level dataSha256 property, serialize
with canonical() below, then take SHA-256. The CLI also prints the digest of
the final file, including its newline. The public theorem list comes from Lean.
Versioned digests below guard against silent substitutions of equally sized
catalogues. Review these pins, the sample and the graph for the next release.
"""

import argparse
import collections
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
AGG = "SeedCoreV2"
REG = "SeedCoreV2Registry"
INDEX = "SeedCoreV2PortalIndex"
ROOTS = (AGG, REG, INDEX)
FLOW = "SeedCore.L7_OneFlowTrajectory."
V1 = "SeedCore.L6_UnifiedGates."
V2 = "SeedCore.L6_UnifiedGatesV2."
SAMPLE = FLOW + "one_flow_variantB"
GATE = V2 + "GateV2"
WEAK = V1 + "PhysicalSolitonLocalizationGate"
HISTORY = {GATE, WEAK}
NONLINEAR = "SeedCore.L6_NonlinearCoupledContinuumGate.NonlinearCoupledContinuumGate"
CANDIDATE = "SeedCore.L6_LocalizationCriterion.LocalizationCandidate"
LITERAL = "SeedCore.L6_StandingModes.Standing.literal_gate"
INSUFFICIENCY = "SeedCore.L6_LocalizationCriterion.small_scale_insufficiency"
EQUIVALENCE = "SeedCore.L6_NonlinearCoupledContinuumGate.gateV2_iff"
REGULAR = "SeedCore.L7_SpatialCriterion.regular_gateV2"
OPEN = {NONLINEAR, CANDIDATE}
# GateV2 remains an equivalent formulation. The old localization gate has a witness.
ACTIVE_TYPES = OPEN | {GATE}
PREDECESSOR = {NONLINEAR: GATE, CANDIDATE: WEAK}
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
AXES = {"UnconditionalCore", "ConditionalSelection", "SeparateGaugeSector",
        "ExternalParameter", "OpenGate", "NumericalEvidence"}
WAVE_B = (
    "SeedCore.L0_RayActionAndPhaseSymmetry",
    "SeedCore.L1_GeometricExtremaToClock",
    "SeedCore.L2_DirectionHistoryMemory",
    "SeedCore.L5_TransverseMaxwellAndOpticsImpact",
)
WAVE_C = ("SeedCore.L5_FockSphereAndMadelungBounds",)
WAVE_31A = (
    "SeedCore.L0_HilbertExchangeAndFlavorBounds",
    "SeedCore.L1_AxisSamplingAndDimension",
    "SeedCore.L2_OddAxisObstructionAndSheets",
    "SeedCore.L3_BondTransferAndWeightedLaplacian",
    "SeedCore.L5_BargmannTriangleAndKoideNoGo",
)
WAVE_31B = (
    "SeedCore.L1_PhaseSplitAndPeriodSignature",
    "SeedCore.L2_HistoryCoding240",
    "SeedCore.L2_OptimalPackingAndTetraReadout",
    "SeedCore.L3_GraphPhaseReductionAndFaceSigns",
    "SeedCore.L5_LinearChargeProbeAndDipoleBounds",
)
WAVE_32 = (
    "SeedCore.L3_R63Hodge",
    "SeedCore.L5_R63Optical",
    "SeedCore.L5_HopfEmbedding",
    "SeedCore.L5_JRChiralReduction",
    "SeedCore.L5_JRCurrent",
    "SeedCore.L5_EmbeddedJRMaxwell",
    "SeedCore.L5_SeedSelectionHypotheses",
    "SeedCore.L7_UnifiedArchitecture",
)
WAVE_33A = (
    "SeedCore.L5_BPSProfiles",
    "SeedCore.L5_BPSTail",
    "SeedCore.L5_BPSHedgehog",
    "SeedCore.L5_BPSConnection",
    "SeedCore.L5_BPSMinimum3D",
    "SeedCore.L5_BPSLocalization",
    "SeedCore.L5_SO4Lie",
    "SeedCore.L5_SO4Spin",
    "SeedCore.L5_SO4Shell",
    "SeedCore.L5_CoulombCasimir",
    "SeedCore.L5_HydrogenOperator",
    "SeedCore.L5_HydrogenLevels",
)
WAVE_33B = (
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
)
ADDITIONS = WAVE_B + WAVE_C + WAVE_31A + WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B
PREVIOUS_COUNT = REG + ".Wave30B.module_count"
FROZEN_COUNT = REG + ".Wave30C.module_count"
COUNT_31A = REG + ".Wave31A.module_count"
COUNT_31B = REG + ".Wave31B.module_count"
COUNT_32 = REG + ".Wave32.module_count"
COUNT_33A = REG + ".Wave33A.module_count"
CURRENT_COUNT = REG + ".Wave33B.module_count"

# SHA-256 over canonical sorted rows. Each release retains independent pins.
# Operators can verify the 30A, 30B, 30C, 31A, 31B, 32 and 33A subsets without a second tree or network access.
PINS = {
    "v24Interface": "56aa71b3eccf3bed49e1d7440c8d1f1ed1fc1d108a0a34e22eaa441e8a0fb12c",
    "30ATypes": "95c689b34c181b8df4c30beb791da9b58aee3fb3e47912b7edecd472e9aaa99c",
    "evidence": "7ac454377b1f92dd14addd75f7640004f9abacacc2d7f3701895f462798e9247",
    "30AModules": "13f210526207312e40d432fff6f49c0b09541bccb45305b86be51cbf244c57f8",
    "30APublic": "59545afc91822d2d8365f9ee9cb992e466e8819cdc909a48803d348fc34fece0",
    "30APriority": "aacf776a0e2d44eb32776cc8822a09211eea29564e92697c65f7a89205193a37",
    "30ARegistry": "04062de4f14b8d8564b8b1e0cd2783a0ab05827c865be3714824f2c2d5abcb21",
    "modules": "373014362833c2cf930faedde59d656d1a9abb8caf43d048d211db31040f1fde",
    "registry": "12f5bc00614637b77929a787f48f0cfeba7a31e56b4c0308b2e0c25a8dc428e3",
    "priority": "dc52a8cac201fd44bcb7483cad65e00142aba32edbd3768b775be89602a467f5",
    "public": "3affc86a090257d59cf9e25945eb34ab219d4aa73c0b41bbafb6edd6afe72d83",
    "30BTypes": "161b8bae516b34a4d90ddd08c1adda6a2e3d9c80097d86e1a72883a3f5d86994",
    "30AOwners": "cf4c86a2b64c6f711d41eaf6bdbcdc1b456bdbb57adc042737d482c4b8c0e74c",
    "30BOwners": "c68e5b7785652eebf3eeb8deda7a1df65d553787bf5163ec322af8d0edc87cca",
    "30ASources": "2b829a62eab53631974667d15d26049d91ae3db7df535eb095cfa765cfa0ce84",
    "30AOrder": "637cd961e2fd1d7f06bc3af127eedfecee470b5b5dbd509b6cfff1276206ef49",
    "roleData": "f353b4e822c2df94b1382b3a207f23a9e7e8d8b1408da4840cb555c9700c08ff",
    "topicData": "baa59f124bf670e950d2de56dc7273f6d4621b71dd58d3d77b4ab98c73525044",
    "graph": "10a7b3281d4d44623faa6336ab331b56bf2c38434459516025eb0b932dff3e3b",
    "30CTypes": "93a3e6e2ccb88ed317ccf96981578129403836d60df4f0881d65c21239b918fe",
    "30COwners": "7a8177940e5b1b3dbd4d49e5ea6f2b1a72c0c07770422b3961c8dc09ea158e9c",
    "30ADependencies": "5edda8f578de6942de655445c9853a6058d084e404a48fb87de56bb78f1a7d96",
    "30BDependencies": "b412912834cdfd6b13a69fc622bacf0a7c94c32a7ee1d737b9e5a88c76e1db5c",
    "30CDependencies": "c6fea3031dd7e0ebba09705afefbe4440861eabb85fbfa97e4e1b40681c2f948",
    "30BSources": "99f948471e4438afcf0f0abea7c74d083ed1b3ab5071a27e9a5686f773a4992f",
    "30CSources": "be0774d2c578f6c589c4ad48d974dd81bbffdef464d28027c8fd88fc644a2d14",
    "30BOrder": "79246318eb5c5003f352c568c7cb28b75775d42baab5285a93e60bd115fcafa8",
    "30BModules": "7236be47c4c25762453835f785f6c2726974a99dbff8a5b10e75e3de4d2fe7b1",
    "30BPublic": "8756d78adb08cd7685b5f14132d1edae97eccb05985ba0d8b1d52bfc120095a3",
    "30BPriority": "56db779cc712831068fc93bbd41334489f5c601ccc001cdb4a1e5291a6d969a3",
    "30BRegistry": "0daa099649655e98c940d126c8eebe65861e24e461659610826df1c21684e74a",
    "30BRoleData": "963906bd397612b33a117aa98e208236cbdf9c478be0ed6d691dc9fdb21716a9",
    "30CModules": "a1b73920b226118e9dc099a6692d6745df46a150ff00e0027ef3d91b9a37f354",
    "30CRegistry": "14b9d77b11aee5fe2e387c4bde257d130bc151ba122208b871baf9bb181035ba",
    "30CPriority": "f76fca7862c662fcd2ca34d8f31f378bde21db2ef9c068f878ac02c978fd20b0",
    "30CPublic": "c9f43a61ab86a5edf88030a7fdbf525645cb71c9a9369f98587a68f7008e26a0",
    "30CRoleData": "707e84eed5087c1bea0661754dbb050fc3f330de130eef2e7e4c2705d1beb8d2",
    "30CTopicData": "be087ee11b4aa64fd1290108202c93b34ef165c80893e2ec7dda6a7c6a6fe13a",
    "30CGraph": "9a14a1e35b022e5fb0067907c33a27d5bd24032f4bbb9c3e52b74258bc7a1e83",
    "31ATypes": "cedc3577db884c39ac27f84ac875a17901a3d946344893fcb8b46929d2773a8d",
    "31AOwners": "5dd3ddcc73b076b13ad6691f62d147a71bfbf25600733d9bc641337ea2cc7e8d",
    "31ADependencies": "ace7d52c0b3fd46c0aa1a8c71b0e5a28956b46ef5cdecfd11c9193fb29bad87e",
    "30CUnchanged": "860e58b118b9d9e6185de4fb5f9ae383e60bc2a21d4258ae9651760f28c72102",
    "31ASources": "449a643ec9f0723e64e03ddf7be32b0d178640b1af17debad819299330468689",
    "30COrder": "7cc0445f1db043ab06718eb4de93635b3041ac3f73310489c4caf3a3b89dbf10",
    "31AOrder": "5d4f58c9854312a9e98e8aebfdad6a6c27205d26a1de3f0441c150a2d85eff99",
    "31AConfig": "da51cd850bccc301b41b0f07549cbb5a1464b306aaf87900f753f85ca8b51054",
    "30CFrozenMeta": "e8ef4f6acbed054b5d91913d6a1d847879804a19ebfbb9cca3dde5478da1191b",
    "30CManifest": "8462c414c0b9dcfcbd151d29f65b1bf61817b8e40e2cd01704bd78f98855cac1",
    "30CCards": "579831785d8a4575ca50da3804ec05f03118090c4f9b89f9db2904edf87e2d30",
    "31AModules": "bbff786e53a8c097d43d845cf480cba9a2bf92fa42ec86d20ea6f763874f476d",
    "31ARegistry": "e1cc0f9ab7a3fc4ec7a9d3b3a85c4a96c0fa9801a9ec403ae2fad9c6c6b6d487",
    "31APriority": "8d7a527cb200e076f61276124ffb0cff50d43c34d0a4e8f4073de001d33e2f26",
    "31APublic": "833da6826a422a21703c60c91626eca472c01453a0c707ad135886b2463f1743",
    "31ARoleData": "708f0520a16c6fe52a12d32f115c58ed80ff53685daa688508a376e6200b3091",
    "31ATopicData": "9edfe7f3d7637776fc71737547d911e7f59c3ce289d91adacb3c91d699004595",
    "31AGraph": "c07bca23f51693e164313f20e0822bb69959fc63be2ddd26a9f48dddc97ec6d7",
    "31BTypes": "73fb1f45f38061d1563b75915642aec0d4a059b92626819f77c2048f335f12cc",
    "31BOwners": "17e49583cf3b2aaf01d953e0e25163c98b610bdb64b63f71dae458128e5d542b",
    "31BDependencies": "bdbeff80fd121a2a1cafe39bd59a5b600c30132c589b32ee8bd8b8230aa7f58f",
    "31AUnchanged": "f166aaf7888e850fea30cb40b27d84afa5588c9fe9f17664ae48faa705a471b0",
    "31BSources": "3876906f16dd3e8baa00d9ff7f31587f2df8f85537d431485dbc57421b180556",
    "31BOrder": "d81c11a4063c9f33fb3c51f692ad46b89238864194165c9d9d32f1359ff9bc9c",
    "31BConfig": "c6da05c112411d3c93a6184e59a26ba4262fa49974e28ce999fea4c7278ee058",
    "31AFrozenMeta": "63c9e6048d20b984b7f12a5b73bad0ab28ba4825f31d1c0177971448dc92551c",
    "31AManifest": "a582e6063267ab8be23d639c4b8d5cecb8676406b021873d2cc48b4857e37999",
    "31ACards": "f34ed345b54a903b5d0deb6689eb553120f30cc5244583f7b0a727df8f3c5921",
    "31BCards": "b28378d40f90bd9dd63271a5215303bd18b3ab72fb72fee73a6733b4e6eefe66",
    "31BModules": "959b6c3251644cc403f483934b6c73880109491f1f4c1ee88da9f352a45dd662",
    "31BRegistry": "811ef3575f0b91a462fda518604f9ae4d25b8196e963cab23dcf0267d9fca63f",
    "31BPriority": "bcaed7eb0f1d1d34cd3547bfe88bfe0da5829b116926c1b39d754b03412ea742",
    "31BPublic": "6aecb92647e5d164fbeb230f15f3a9bbf78c39aee6c9a2b6f77cc0f38641061f",
    "31BRoleData": "94e6919a37daff807df0d253aab9e97116a5f813162ed27a3ee06efd15670b50",
    "31BTopicData": "7a224be6fe70d8b0c7b3aa524be5f490ef3faf1f48494f79ba9f168342eb5e2f",
    "31BGraph": "ff3428c86dffa8f184e95a98e97d41eee87db9c2f0ef18b29165165d7d227ed5",
    "32Types": "394e0dd7b3c35cee57dc2be2fde17651307f2cd774248acaf50d8f184301354d",
    "32Owners": "d8bc9157574bfeef8eba8992ee873d741bf08edcbc56b520268421a3059521ca",
    "32Dependencies": "4b3401dabfa0568f34d8120c865a8e0da6fe932f7ffb9b96f1abafb27de9c6c7",
    "31BUnchanged": "6f5b886136f5e51f07251c1149a4a3eccb66050cbcde8f672ccc8ee99663c131",
    "32Sources": "cd064a2b244c317cb3e61e1c6a1435bf69f2350ac6c34eb2477eefbbf1bfe547",
    "32Order": "04acb7382c7b2108cd523cdde7fa8ab5f5e32f68824e5afa8fd7b36a79d412a6",
    "32Config": "bd45db2e553fb5895fbfbe6f3712e7c8ca9fed00df327836940e534597045937",
    "31BFrozenMeta": "95ce90361b39fa451832df56fa6533f85a7ea8b6031a324998ee6b7a670fb643",
    "31BManifest": "924078470f7c6fc834c6d752090ca14418a2bcab802e7e326d1f4b742a559271",
    "32Cards": "e31a04f7dbd946ddc2d3c423d4f8690d1e2912396b7d7695bf2e1d1d34bdfc62",
    "32Modules": "e24d10272aa698abeb356cb53256e7bfb25b967c1798e6612efbc74ae5efc826",
    "32Registry": "834e87147c3daea81cd114b3356fb67cd05d52a028475e91d0618f744a7d1794",
    "32Priority": "739743172aa105b9db255b56777216377e7afbe89f2f38d60a0bc5ab0c3379ad",
    "32Public": "b399519ea602f3126e82878de06f09a1eaa53497c7edb8142cdf80392128b4bf",
    "32RoleData": "28604c8dbf9f8d3ab299640e6ba316e66fe0e99b1acf8b7f58f4ded3debb9374",
    "32TopicData": "6e2028f2a12fd129e2d3cbd43ce689f9c372fc41683e48708c0d474f468672b4",
    "32Graph": "6c231537feed4b2d91c319b4f63f7bcea6107682723b08737c4b8d1ef728016f",
    "33ATypes": "09df214103d9513b0edaf419ce602c8538f017d77225175a3cc6d45d346b9485",
    "33AOwners": "019f20840077d528eb467e92bb4c9b6cbadd2bcebc00facfe61acb51542ec280",
    "33ADependencies": "9701d29aa59b5fa94618df0e4bf040fc72943cb60c9a7c0a8467801bf094a849",
    "32Unchanged": "f064ef1d2f6ef369e23861c71ba62f147fd431e37a4ae88a143c2aef0fc1ae51",
    "33ASources": "f4b8275cd040253aed7b60e28c9807480f080e5bebf936ffdc8432fad701f193",
    "33AOrder": "7e72c2e0c0128d3ec5679db1e437f5285e59c6a57963f44b4ec792b26f3e8252",
    "33AConfig": "6677107dc037d0e07e35b6e33791f2ac1fd46e93fefef81da34568a33ac77654",
    "32FrozenMeta": "f32970b9423d9f37216b1dd25972bc143ff0d96df0bab24916052ae1add97828",
    "32Manifest": "ff5f89fe71f9ba6c54fc3090f5e94f0edb3608c23def4b00ec52148ebe544bbe",
    "33ACards": "eb2d17d02b1170de2da2fea8c0cc6edb2d288560865a40791ae50ee5ca91c5b0",
    "33AModules": "dec662046e91009e9cb44de6088fa267e420ad89cf7e7b6618645eec8328314e",
    "33ARegistry": "4590d52f55c084ba925419ffbb5282a3d9fe13f0fb429d9d4af70cb7962c4b0f",
    "33APriority": "107d67e15cec397657dce3aaa2f1825aaf17117a5740096ed0da8374f41dd952",
    "33APublic": "a8aad734c77d80c8674ae4f784f27ce7b6ba2806259313821a0d59249204fc34",
    "33ARoleData": "4046e90e91309969aa685a1fd0abf5ac489675c97471831e81b03b13677a58e9",
    "33ATopicData": "41f611c176fe780d855e69774e5ba73e6156fdb1db5064f9f808281ad3611759",
    "33AGraph": "22f542140074839519c0ebc7a3ffeb2e1d4acb5399c96af50be173324b654587",
    "33BTypes": "3f08c5206c2e981645259df16c973fd08c3f186b856e9c59ed8eba0f0e2673f4",
    "33BOwners": "2936879f3c775f8c14964305e0db814958637dc0cf6b3e3825b9306de35b2710",
    "33BDependencies": "6ebf6546ec0d2b71071980cae8afda9225d8a742266e6934c9552ba75f2f5b0e",
    "33AUnchanged": "8a89cbd420df820635f5e26b51ad87539835fb93d3c1b98e0e5d0072c880ebf8",
    "33BSources": "687d7f56e289a35961564ba31ad563e583600e55cd81b07353fc9ae6f6553ccf",
    "33BOrder": "67acb20d8203c5749f8f11bb15dd65548ad87d4f1cb814d5fd2f845b1b866ff9",
    "33BConfig": "152a71838736dd40f1dda086864dadd35183b760ddba9e44ad229b5cc542bbfc",
    "33AFrozenMeta": "32f12da838b87ce42bcb31abcbb2e9b604b45e0abb18e0e99c65bb59ae8cb7d1",
    "33AManifest": "f5f7327abaeb3ac346f69785eab6257495f5fbe129632efcf026414810040292",
    "33BCards": "45b2b1d9baf06f129cb9961d77437e4e51bea9fb571518edc99dda72e3e3adea",
    "33BFrontier": "d3c18d157334b16fcdf842d67c48d6a091045b245afa4de376347057340f5a41"
}

# Recover the prior inventories by undoing each release's additions and
# restoring its six replaced input hashes. The manifest hashes the complete
# live source tree including this script, which cannot pin its own bytes.
REPLACED_IN_33B = {
    "SeedCoreV2.lean": "18716c4ee5863e61a792eee9a60e1d53e99d00590ea0ec7e23300cbc81aae9f2",
    "SeedCoreV2Registry.lean": "d7c63cd6d03f3447c69e3b8d08a38655916a3b035b6c566f311bfbbdd4f0f124",
    "SeedCoreV2PortalIndex.lean": "f79a7f924213b0c153f6e7a0bce7ce6aca512dc7cc6246105dfc5ac7e423b1f0",
    "lakefile.toml": "5cf856fb39254154a3089c1d38c17f7a12abb918c14fac35eead21e2c0bdd609",
    "verify_seedcore_v2.sh": "03fb85a3f933b587b97c7a3aa9c77711474c698b751a4d746c3e48595d58fb18",
    "scripts/export_seed_portal_manifest.py": "4f18d515d6f79f02ae5a4bbf53bb3d398523a1cf193ab86afa4597cda4a9f18e"
}
REPLACED_IN_33A = {
    "SeedCoreV2.lean": "4a6811805b16502ef13ea379948c3fd827f211bf8c21436b8573f2877500e633",
    "SeedCoreV2Registry.lean": "eeca6f72103a6cca982a5c68dd7f3e09ec9eb2b016f8cbc8ae298ac42e199a17",
    "SeedCoreV2PortalIndex.lean": "756f184023eff2b42d9643d8af5f958c62dd284cfcffd785ae035016a1efe14c",
    "lakefile.toml": "b0753384264b8f317d37589fec89219a59be9007f723be0126751f6891560f43",
    "verify_seedcore_v2.sh": "f44542c9f8a209f880c9e8860df68828a7bc1e1c32394020e491ecbf55cf1ab1",
    "scripts/export_seed_portal_manifest.py": "5c20117a1dfc34b818ba892792f1871ca08835320156a9f6bb82605b795fb7c0"
}
REPLACED_IN_32 = {
    "SeedCoreV2.lean": "2bb97edbe4c79b9576987d0974356780fd069edfecf9dc2892695cefd9bb703f",
    "SeedCoreV2Registry.lean": "2eb4755957b5c4fcf63ccd592feb585ca149d1c0edd324d5da405f2f5e9a035c",
    "SeedCoreV2PortalIndex.lean": "0ddc4ae39a8b85c44ab940f21e25a9329898ba96c505e75cd5f88449a76522f7",
    "lakefile.toml": "797a21595a214e5e91c08798b38491f9b492b7e81683f93d2c5f161bbdb12b7e",
    "verify_seedcore_v2.sh": "0ba7794e124db5847d40abf76dab74f168661a0957f7c6ce50678722e0339008",
    "scripts/export_seed_portal_manifest.py": "7bd228a5f3c1f93cfbec4bd62688fc8f9c241fc63e14f4aebd7a1c0be413ece4"
}
REPLACED_IN_31B = {
    "SeedCoreV2.lean": "1c46d5cbe8c2eb4c165bee0f12ce537c5ecb46c91a5e4d70b9833bc7fb2736fd",
    "SeedCoreV2Registry.lean": "863aab30ad0e594f142508a697f25a894581986a402b67e766f70cbd60b9d2f7",
    "SeedCoreV2PortalIndex.lean": "be95f47f6cb90b71ea4ac91deb26e15b2063b46f5899e5e09733fcc6a85787db",
    "lakefile.toml": "828e93def6f57289a4ca61c7d7e371ae826309629f7bddf10d92dad8149d282c",
    "verify_seedcore_v2.sh": "f69a512ec42fa77d10a797f965cb79858827b4a667ada40a33d4667c9bf774b8",
    "scripts/export_seed_portal_manifest.py": "f71be7b85aab81d97fc4be173db25668e6ad80cb3fd0db79a5a5389c59eb9b16"
}
REPLACED_IN_31A = {
    "SeedCoreV2.lean": "b95e4ab12c06ea0864bd9b617603e0ec52805badc59f21fb5280ac957e25bd79",
    "SeedCoreV2Registry.lean": "8398912508fbe51825db995493515691ef53ad3ec0e8cdffd2e4b0f127d31006",
    "SeedCoreV2PortalIndex.lean": "6fdfdcb299cb9866a1b3dc8d4ad859a09dfd43622811ac448106fe73232c7243",
    "lakefile.toml": "c8d6041b6457cd242f6bfb73c10f6507a9aba2f145741a0628212f13fc9767c9",
    "verify_seedcore_v2.sh": "4d3a3ac5d4c9176bd54c492be61ccbf89d1c090a142397d79987a1ee7a6190a6",
    "scripts/export_seed_portal_manifest.py": "273af1190daa26aae9b088cacdfea33a6e0ec7afc25af95fcaa5d4573bcd8f50"
}


class Invalid(ValueError):
    """Stop before publication when one of the export invariants fails."""


def require(ok, message):
    if not ok:
        raise Invalid(message)


def canonical(value):
    return json.dumps(value, ensure_ascii=False, allow_nan=False, sort_keys=True,
                      separators=(",", ":")).encode("utf-8")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pin(key, values, count):
    ordered = sorted(values)
    require(len(ordered) == count and sha(canonical(ordered)) == PINS[key],
            f"Wrong set of {key} for 33B (expected {count})")


def unique(rows, key="name"):
    result = {}
    for row in rows:
        name = row[key]
        require(name not in result, f"Duplicate {key}: {name}")
        result[name] = row
    return result


# This code runs through stdin. It introduces no extra project module.
# Membership and all semantic data are read from the compiled environment.
LEAN_QUERY = r"""
import SeedCoreV2PortalIndex

open Lean SeedCoreV2PortalIndex
set_option autoImplicit false
set_option pp.fullNames true
set_option pp.proofs false
set_option pp.maxSteps 200000
set_option format.width 200
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def send (tag : String) (fields : List (String × Json)) : IO Unit :=
  IO.println (Json.compress (Json.mkObj (("tag", toJson tag) :: fields)))

private def showExpr (e : Expr) : MetaM String := do
  -- Some dependent arguments (Fin bounds, edge membership) are proofs.
  -- Reprint only when the default printer actually hid a subexpression.
  let s := (← Lean.Meta.ppExpr e).pretty
  if s.contains "⋯" then
    withOptions (fun o => o.setBool `pp.proofs true) do
      return (← Lean.Meta.ppExpr e).pretty
  else
    return s

-- Keep all parameters, including implicit arguments, instances and witnesses
-- whose types are structures in Type. Looking only for Props loses GateV2.
private def statement (ty : Expr) : MetaM Json :=
  Meta.forallTelescope ty fun xs result => do
    let mut args := #[]
    for x in xs do
      let binder ← x.fvarId!.getDecl
      args := args.push (Json.mkObj [
        ("binder", toJson (reprStr binder.binderInfo)),
        ("name", toJson (← showExpr x)),
        ("type", toJson (← showExpr binder.type)),
        ("isProp", toJson (← Meta.isProp binder.type)),
        ("uses", toJson (binder.type.getUsedConstants.map toString))])
    return Json.mkObj [("parameters", toJson args), ("conclusion", toJson (← showExpr result))]

private def fileRefs (d : SeedCoreV2Registry.NumericalEvidence) : Json :=
  toJson ([d.protocol, d.frozenCodeManifest, d.runManifest, d.results, d.report].map
    fun f => (f.file, f.sha256))

private def roleFields : SeedCoreV2Registry.Role → List (String × Json)
  | .sector s => [("role", toJson "Sector"), ("name", toJson s.decl.toString), ("model", toJson s.model)]
  | .bridge b => [("role", toJson "Bridge"), ("name", toJson b.decl.toString),
      ("map", toJson b.stateMap), ("parameters", toJson b.parameters), ("boundary", toJson b.boundary)]
  | .openClaims g => [("role", toJson "OpenClaims"), ("name", toJson g.source.toString)]
  | .numericalEvidence d => [("role", toJson "NumericalEvidence"), ("name", toJson d.report.file),
      ("observable", toJson d.observable), ("tolerance", toJson d.tolerance),
      ("outcome", toJson d.outcome), ("refs", fileRefs d)]

-- A DAG over closed types. Binder names and binder kinds are retained.
-- An expression with free or metavariables would not be a closed kernel type.
abbrev Nodes := Std.HashMap ExprStructEq Nat × Array (String × Array Nat)

def typNode (e : Expr) : StateM Nodes Nat := do
  if let some k := (← get).1[ExprStructEq.mk e]? then return k
  let (s,ch) : String × Array Nat ← match e with
    | .bvar i => pure ("b " ++ toString i, #[])
    | .fvar id => pure ("f " ++ toString id.name, #[])
    | .mvar id => pure ("m " ++ toString id.name, #[])
    | .sort u => pure ("s " ++ reprStr u, #[])
    | .const n ls => pure ("c " ++ n.toString ++ " " ++ reprStr ls, #[])
    | .app a b => pure ("a", #[← typNode a, ← typNode b])
    | .lam n t v bi => pure ("l " ++ n.toString ++ " " ++ reprStr bi, #[← typNode t, ← typNode v])
    | .forallE n t v bi => pure ("p " ++ n.toString ++ " " ++ reprStr bi, #[← typNode t, ← typNode v])
    | .letE n t v b nt => pure ("d " ++ n.toString ++ " " ++ toString nt, #[← typNode t, ← typNode v, ← typNode b])
    | .lit l => pure ("#" ++ reprStr l, #[])
    | .mdata _ v => pure ("meta", #[← typNode v])
    | .proj n i v => pure ("j " ++ n.toString ++ " " ++ toString i, #[← typNode v])
  let (idx,ns) ← get
  let k := ns.size
  set (idx.insert ⟨e⟩ k,ns.push (s,ch))
  return k

def kindOfDecl : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"

-- Inspect both identifiers and their propositions. No existence assumptions.
example : SeedCoreV2Registry.Wave33B.OpenFrontierV4.nonlinear.goal =
    SeedCore.L6_NonlinearCoupledContinuumGate.NonlinearCoupledContinuumGate 1 := rfl
example : SeedCoreV2Registry.Wave33B.OpenFrontierV4.candidate.goal =
    Nonempty SeedCore.L6_LocalizationCriterion.LocalizationCandidate := rfl

run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut refs : NameSet := {}
  let mut locals : NameSet := {}
  for h : i in [:names.size] do
    let m := names[i]
    let source : System.FilePath := m.toString.replace "." "/" ++ ".lean"
    unless ← source.pathExists do continue
    let md := env.header.moduleData[i]!
    let imports := (md.imports.toList.map (·.module)).filter (· != `Init)
    send "module" [("module", toJson m.toString), ("imports", toJson (imports.map toString))]
    for ci in md.constants do
      let n := ci.name
      locals := locals.insert n
      let value := ci.value? (allowOpaque := true)
      let axioms ← collectAxioms n
      if ci.type.hasSorry || value.any Expr.hasSorry ||
          axioms.any (fun a => !([`propext, `Classical.choice, `Quot.sound].contains a)) then
        throwError "Incomplete or nonstandard declaration {n}"
      if let .axiomInfo _ := ci then throwError "Local axiom {n}"
      let loc ← findDeclarationRanges? n
      let (first, l, col, last, endCol, selLine, selCol) := match loc with
        | none => (0,0,0,0,0,0,0)
        | some x => (x.range.pos.line, x.selectionRange.pos.line, x.selectionRange.pos.column,
            x.range.endPos.line, x.range.endPos.column, x.selectionRange.endPos.line,
            x.selectionRange.endPos.column)
      let ty := ci.type.getUsedConstants
      let body := (value.map Expr.getUsedConstants).getD #[]
      let deps := ci.getUsedConstantsAsSet.toList
      for d in deps do refs := refs.insert d
      let mut details := []
      if let .thmInfo _ := ci then
        if l > 0 && !isPrivateName n then
          if ci.type.hasFVar || ci.type.hasMVar then throwError "Not closed: {n}"
          let (k, (_, ns)) := (typNode ci.type).run ({}, #[])
          let sig ← Elab.Command.liftTermElabM (showExpr ci.type)
          details := [("type", toJson sig), ("expr", toJson (k, ns)),
            ("universes", toJson (ci.levelParams.map toString))]
          if proofNames.contains n then
            let split ← Elab.Command.liftTermElabM (statement ci.type)
            details := ("statement", split) :: details
      send "constant" (details ++ [
        ("module", toJson m.toString), ("name", toJson n.toString), ("kind", toJson (kindOfDecl ci)),
        ("axioms", toJson (axioms.map toString)), ("typeUses", toJson (ty.map toString)),
        ("bodyUses", toJson (body.map toString)), ("uses", toJson (deps.map toString)),
        ("first", toJson first), ("line", toJson l), ("col", toJson col), ("last", toJson last),
        ("endCol", toJson endCol), ("selLine", toJson selLine), ("selCol", toJson selCol)])
  for d in refs.toList do
    if locals.contains d then continue
    let some info := env.find? d | throwError "Unresolved dependency {d}"
    let some idx := env.getModuleIdxFor? d | throwError "Missing module for {d}"
    send "external" [("name", toJson d.toString), ("module", toJson names[idx.toNat]!.toString),
      ("kind", toJson (kindOfDecl info))]
  for e in SeedCoreV2Registry.Wave33B.entries do
    for role in e.roles do
      send "role" (("module", toJson e.sourceModule.toString) :: roleFields role)
  for t in topics do
    send "topic" [("model", toJson t.model), ("axes", toJson (t.axes.map Assumption.label)),
      ("boundary", toJson t.boundary), ("names", toJson (t.declarations.map toString)),
      ("goals", toJson (t.relatedGoals.map (fun g => g.source.toString))),
      ("reports", toJson (t.relatedRuns.map (fun d => d.report.file)))]
  for (r, a) in notices do send "notice" (("axis", toJson a.label) :: roleFields r)
  let base := SeedCoreV2Registry.entries
  let previous := SeedCoreV2Registry.Wave30B.entries
  let frozen := SeedCoreV2Registry.Wave30C.entries
  let wave31A := SeedCoreV2Registry.Wave31A.entries
  let wave31ARoles := wave31A.flatMap fun e => e.roles.filterMap SeedCoreV2Registry.Role.proofName?
  let wave31B := SeedCoreV2Registry.Wave31B.entries
  let wave31BRoles := wave31B.flatMap fun e => e.roles.filterMap SeedCoreV2Registry.Role.proofName?
  let wave32 := SeedCoreV2Registry.Wave32.entries
  let wave32Roles := wave32.flatMap fun e => e.roles.filterMap SeedCoreV2Registry.Role.proofName?
  let wave33A := SeedCoreV2Registry.Wave33A.entries
  let wave33ARoles := wave33A.flatMap fun e => e.roles.filterMap SeedCoreV2Registry.Role.proofName?
  let frozenRoles := frozen.flatMap fun e => e.roles.filterMap SeedCoreV2Registry.Role.proofName?
  let previousRoles := previous.flatMap fun e => e.roles.filterMap SeedCoreV2Registry.Role.proofName?
  let baseRoles := base.flatMap fun e => e.roles.filterMap SeedCoreV2Registry.Role.proofName?
  send "index" [("baseModules", toJson (base.map (fun e => e.sourceModule.toString))),
    ("previousModules", toJson (previous.map (fun e => e.sourceModule.toString))),
    ("previousRegistry", toJson (previousRoles.map toString)),
    ("frozenModules", toJson (frozen.map (fun e => e.sourceModule.toString))),
    ("frozenRegistry", toJson (frozenRoles.map toString)),
    ("wave31AModules", toJson (wave31A.map (fun e => e.sourceModule.toString))),
    ("wave31ARegistry", toJson (wave31ARoles.map toString)),
    ("wave31BModules", toJson (wave31B.map (fun e => e.sourceModule.toString))),
    ("wave31BRegistry", toJson (wave31BRoles.map toString)),
    ("wave32Modules", toJson (wave32.map (fun e => e.sourceModule.toString))),
    ("wave32Registry", toJson (wave32Roles.map toString)),
    ("wave33AModules", toJson (wave33A.map (fun e => e.sourceModule.toString))),
    ("wave33ARegistry", toJson (wave33ARoles.map toString)),
    ("frontier", toJson (frontierV4.map fun (g,a) =>
      [g.source.toString, g.predecessor.source.toString, a.label])),
    ("weakWitness", toJson weakWitness.toString),
    ("currentModules", toJson (SeedCoreV2Registry.Wave33B.entries.map (fun e => e.sourceModule.toString))),
    ("baseRegistry", toJson (baseRoles.map toString)),
    ("priority", toJson (priorities.map toString)),
    ("registry", toJson (registryProofs.map toString)),
    ("moved", toJson (movedFromV24.1.toString, movedFromV24.2.toString)),
    ("leanVersion", toJson Lean.versionString)]
"""


def lake(*args, stdin=""):
    # Do not let an inherited search path shadow this project's artifacts.
    env = {k: v for k, v in os.environ.items()
           if k not in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTIONS")}
    cmd = ["lake", "--keep-toolchain", "--no-cache", *args]
    p = subprocess.run(cmd, cwd=ROOT, env=env, input=stdin, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    if p.returncode:
        raise Invalid(f"Lake/Lean failed ({p.returncode}). Check the build first.\n"
                      + (p.stderr or p.stdout)[-1400:])
    require(not re.search(r"\b(?:error|warning):", p.stderr, re.I), "Diagnostics from Lake")
    return p.stdout


def snapshot():
    script = (ROOT / "verify_seedcore_v2.sh").read_text(encoding="utf-8")
    names = script.split("modules=(\n", 1)[1].split("\n)", 1)[0].split()
    pin("modules", names, 141)
    paths = [source_name(m) for m in names]
    paths.extend(["lakefile.toml", "lake-manifest.json", "lean-toolchain",
                  "verify_seedcore_v2.sh", "scripts/export_seed_portal_manifest.py"])
    require(all((ROOT / f).is_file() and not (ROOT / f).is_symlink()
                and (ROOT / f).resolve() == ROOT / f for f in paths), "Missing or linked source")
    sums = {f: sha((ROOT / f).read_bytes()) for f in paths}
    pin("30ASources", ([source_name(m), sums[source_name(m)]]
                       for m in names if m not in ADDITIONS + ROOTS), 89)
    pin("30BSources", ([source_name(m), sums[source_name(m)]]
                       for m in names if m not in WAVE_C + WAVE_31A + WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B + ROOTS), 93)
    pin("30CUnchanged", ([source_name(m), sums[source_name(m)]]
                         for m in names if m not in WAVE_31A + WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B + ROOTS), 94)
    pin("31AUnchanged", ([source_name(m), sums[source_name(m)]]
                         for m in names if m not in WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B + ROOTS), 99)
    pin("31BUnchanged", ([source_name(m), sums[source_name(m)]]
                         for m in names if m not in WAVE_32 + WAVE_33A + WAVE_33B + ROOTS), 104)
    pin("32Unchanged", ([source_name(m), sums[source_name(m)]]
                        for m in names if m not in WAVE_33A + WAVE_33B + ROOTS), 112)
    pin("33AUnchanged", ([source_name(m), sums[source_name(m)]]
                         for m in names if m not in WAVE_33B + ROOTS), 124)
    wave33a = {f: h for f, h in sums.items() if f not in {source_name(m) for m in WAVE_33B}}
    wave33a.update(REPLACED_IN_33B)
    require(len(wave33a) == 132 and sha(canonical(wave33a)) == PINS["33AFrozenMeta"],
            "Changed 33A source inventory")
    wave32 = {f: h for f, h in wave33a.items() if f not in {source_name(m) for m in WAVE_33A}}
    wave32.update(REPLACED_IN_33A)
    require(len(wave32) == 120 and sha(canonical(wave32)) == PINS["32FrozenMeta"],
            "Changed 32 source inventory")
    wave31b = {f: h for f, h in wave32.items() if f not in {source_name(m) for m in WAVE_32}}
    wave31b.update(REPLACED_IN_32)
    require(len(wave31b) == 112 and sha(canonical(wave31b)) == PINS["31BFrozenMeta"],
            "Changed 31B source inventory")
    prior = {f: h for f, h in wave31b.items() if f not in {source_name(m) for m in WAVE_31B}}
    prior.update(REPLACED_IN_31B)
    require(len(prior) == 107 and sha(canonical(prior)) == PINS["31AFrozenMeta"],
            "Changed 31A source inventory")
    frozen = {f: h for f, h in prior.items() if f not in {source_name(m) for m in WAVE_31A}}
    frozen.update(REPLACED_IN_31A)
    require(len(frozen) == 102 and sha(canonical(frozen)) == PINS["30CFrozenMeta"],
            "Changed SEED v3.0 source inventory")
    pin("30CSources", ([f, h] for f, h in frozen.items() if f.endswith(".lean")), 97)
    pin("31ASources", ([f, h] for f, h in prior.items() if f.endswith(".lean")), 102)
    pin("31AConfig", ([f, h] for f, h in prior.items() if not f.endswith((".lean", ".py"))), 4)
    pin("31BSources", ([f, h] for f, h in wave31b.items() if f.endswith(".lean")), 107)
    pin("31BConfig", ([f, h] for f, h in wave31b.items() if not f.endswith((".lean", ".py"))), 4)
    pin("32Sources", ([f, h] for f, h in wave32.items() if f.endswith(".lean")), 115)
    pin("32Config", ([f, h] for f, h in wave32.items() if not f.endswith((".lean", ".py"))), 4)
    pin("33ASources", ([f, h] for f, h in wave33a.items() if f.endswith(".lean")), 127)
    pin("33AConfig", ([f, h] for f, h in wave33a.items() if not f.endswith((".lean", ".py"))), 4)
    pin("33BSources", ([source_name(m), sums[source_name(m)]] for m in names), 141)
    pin("33BConfig", ([f, h] for f, h in sums.items() if not f.endswith((".lean", ".py"))), 4)
    return sums


def query_lean():
    lake("--no-build", "--wfail", "build", *ROOTS)
    text = lake("env", "lean", "-DwarningAsError=true", "--stdin", stdin=LEAN_QUERY)
    result = collections.defaultdict(list)
    for line in text.splitlines():
        obj = json.loads(line)
        result[obj.pop("tag")].append(obj)
    require(set(result) == {"index", "role", "module", "notice", "topic", "constant", "external"}
            and len(result["index"]) == 1, "Missing or unexpected Lean output")
    return result


def source_name(module):
    return module.replace(".", "/") + ".lean"


def source_lines(modules):
    return {m: (ROOT / source_name(m)).read_text(encoding="utf-8").splitlines()
            for m in modules}


def module_graph(loaded, lines, sums):
    """Layer numbers are semantic. Only the ordering key ranks unnumbered files."""
    raw = unique(loaded, "module")
    pin("modules", raw, 141)
    pin("33AModules", set(raw) - set(WAVE_33B), 127)
    pin("32Modules", set(raw) - set(WAVE_33A + WAVE_33B), 115)
    pin("31BModules", set(raw) - set(WAVE_32 + WAVE_33A + WAVE_33B), 107)
    pin("31AModules", set(raw) - set(WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B), 102)
    pin("30CModules", set(raw) - set(WAVE_31A + WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B), 97)
    pin("30BModules", set(raw) - set(WAVE_C + WAVE_31A + WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B), 96)
    pin("30AModules", set(raw) - set(ADDITIONS), 92)
    require(raw[INDEX]["imports"] == [AGG, REG] and raw[REG]["imports"] == [AGG, "Lean"],
            "Unexpected top-level imports")
    deps = {}
    for m, info in raw.items():
        imports = info["imports"]
        # The 33B sources use one plain import per line. Cross-check with .olean.
        source = re.findall(r"^import\s+(\S+)", "\n".join(lines[m]), re.M)
        require(source == imports and len(set(imports)) == len(imports),
                f"Inconsistent import table: {m}")
        for d in imports:
            require(d in raw or d.split(".")[0] in ("Mathlib", "Lean", "Std", "Init"),
                    f"Forbidden import {m} -> {d}")
            if d in ROOTS:
                require(m in ROOTS and ROOTS.index(d) < ROOTS.index(m),
                        f"Reverse import {m} -> {d}")
            if d == "SeedCore.L8_LegacyCompat":
                require(m == AGG, "Unexpected legacy import")
        deps[m] = [d for d in imports if d in raw]
    require(len(deps[AGG]) == len(raw[AGG]["imports"]) == 100,
            "Expected 100 direct modules")
    try:
        order = list(graphlib.TopologicalSorter(deps).static_order())
    except graphlib.CycleError as exc:
        raise Invalid("Cycle in local import graph") from exc
    ranks = {}
    modules = {}
    reachable = {}
    for m in order:
        match = re.match(r"^SeedCore\.L([0-8])_", m)
        required = max((ranks[d][0] for d in deps[m]), default=0)
        if m in ROOTS:
            layer, level = m, 9 + ROOTS.index(m)
        elif match:
            layer, level = "L" + match[1], int(match[1])
        else:
            layer, level = "auxiliary", required
        sub = max((1 + ranks[d][1] for d in deps[m] if ranks[d][0] == level), default=0)
        ranks[m] = (level, sub)
        require(all(ranks[d] < ranks[m] for d in deps[m]), f"Upward dependency: {m}")
        reachable[m] = {m}.union(*(reachable[d] for d in deps[m]))
        modules[m] = {
            "file": source_name(m), "sha256": sums[source_name(m)],
            "layer": layer, "order": [level, sub], "subLayer": sub,
            "imports": deps[m], "externalImports": [d for d in raw[m]["imports"] if d not in raw],
        }
    require(reachable[INDEX] == set(raw) and sum(map(len, deps.values())) == 452,
            "Changed 33B closure or edge count")
    architecture = WAVE_32[-1]
    legacy = "SeedCore.L8_LegacyCompat"
    expected = [m for m in deps[AGG][:74] if m not in (legacy, architecture)]
    require(len(expected) == 72 and raw[architecture]["imports"] == expected
            and legacy not in reachable[architecture]
            and not reachable[architecture].intersection(WAVE_33A + WAVE_33B),
            "Incorrect L7 architecture coverage")
    require(all(ranks[m][0] == 5 and not reachable[m].intersection(ROOTS) for m in WAVE_33A),
            "All 33A modules belong to L5")
    v4 = WAVE_33B[-1]
    require(raw[v4]["imports"] == [architecture, *WAVE_33A, *WAVE_33B[:-1]]
            and reachable[v4].intersection(deps[AGG]) == set(deps[AGG]) - {legacy}
            and len(set(deps[AGG]) - {legacy}) == 99 and legacy not in reachable[v4],
            "Incorrect L7 v4 architecture coverage")
    require(all(ranks[m][0] == (6 if k < 8 else 7)
                and not reachable[m].intersection(ROOTS + (legacy,))
                for k, m in enumerate(WAVE_33B)), "Unexpected 33B layer or dependency")
    pin("30CGraph", ([n, row["imports"][:56] if n == AGG else row["imports"]]
                     for n, row in raw.items() if n not in WAVE_31A + WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B), 97)
    pin("31AGraph", ([n, row["imports"][:61] if n == AGG else row["imports"]]
                     for n, row in raw.items() if n not in WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B), 102)
    pin("31BGraph", ([n, row["imports"][:66] if n == AGG else row["imports"]]
                     for n, row in raw.items() if n not in WAVE_32 + WAVE_33A + WAVE_33B), 107)
    pin("32Graph", ([n, row["imports"][:74] if n == AGG else row["imports"]]
                    for n, row in raw.items() if n not in WAVE_33A + WAVE_33B), 115)
    pin("33AGraph", ([n, row["imports"][:86] if n == AGG else row["imports"]]
                     for n, row in raw.items() if n not in WAVE_33B), 127)
    pin("graph", ([n, row["imports"]] for n, row in raw.items()), 141)
    return modules


def location(row, lines):
    """Lean positions use one-based lines, zero-based Unicode columns, end exclusive."""
    m, n = row["module"], row["name"]
    line, last = row["line"], row["last"]
    require(1 <= row["first"] <= line == row["selLine"] <= last <= len(lines[m]),
            f"Bad range for {n}")
    col, end = row["col"], row["selCol"]
    text = lines[m][line - 1]
    require(0 <= col < end <= len(text) and 0 <= row["endCol"] <= len(lines[m][last - 1]),
            f"Bad columns for {n}")
    return {"file": source_name(m), "lines": [line, last], "startWithDoc": row["first"],
            "nameColumns": [col, end], "endColumn": row["endCol"]}


def selected(row, lines):
    return lines[row["module"]][row["line"] - 1][row["col"]:row["selCol"]]


def explicit_theorem(row, lines):
    if row["kind"] != "thm" or not row["line"] or row["name"].startswith("_private."):
        return None
    line = lines[row["module"]][row["line"] - 1]
    tag = re.search(r"\b(theorem|lemma)\s+$", line[:row["col"]])
    if not tag:
        return None
    n = row["name"]
    spelling = selected(row, lines)
    require(spelling and (n == spelling or n.endswith("." + spelling)),
            f"Name at selection does not match {n}")
    return tag.group(1)


def quoted_locations(owner, rows, expected, lines):
    """Pin the exact quotation inside entries/topics, ignoring later tests."""
    row = rows[owner][0]
    m = row["module"]
    result = {}
    for line in range(row["line"], row["last"] + 1):
        for name in re.findall(r"``([\w.']+)", lines[m][line - 1]):
            if name in expected:
                require(name not in result, f"Repeated quotation in {owner}: {name}")
                result[name] = {"file": source_name(m), "line": line}
    require(result.keys() == set(expected), f"Missing source quotation in {owner}")
    return result


def check_dag(expr, name):
    """The compact type uses de Bruijn indices and explicit universe levels."""
    root, nodes = expr
    require(root + 1 == len(nodes), f"Invalid type root: {name}")
    for i, (head, children) in enumerate(nodes):
        require(not head.startswith(("m ", "f ")) and all(0 <= j < i for j in children),
                f"Invalid type DAG: {name}")


def interface_digest(public, migration):
    """Check 33B, its 33A, 32, 31B, 31A, 30C, 30B and 30A subsets, then the v2.4 interface.

    A hygienic instance name embeds the module of the Gauss proof. Drop bound
    labels only in this comparison. Keep de Bruijn indices, binder kinds,
    let nondependency flags, constants, universes, node structure, printed
    statement and ordered axioms. The 30A, 30B, 30C, 31A, 31B, 32, 33A and 33B pins use unmodified
    DAGs. Dependency pins also check the constants in proof bodies. Exact
    equality of proof terms is tested separately on both sets of .olean files.
    """
    def typed_pins(version, entries, count):
        pin(version + "Types", ([n, v["typeSha256"], v["axioms"]]
                                for n, v in entries.items()), count)
        pin(version + "Owners", ([n, v["module"], v["type"], v["universeParameters"]]
                                 for n, v in entries.items()), count)

        pin(version + "Dependencies", ([n, v["direct"]["type"], v["direct"]["proof"]]
                                       for n, v in entries.items()), count)

    typed_pins("33B", public, 4593)
    wave33a = {n: v for n, v in public.items()
               if v["module"] not in WAVE_33B and n != CURRENT_COUNT}
    pin("33APublic", wave33a, 3711)
    typed_pins("33A", wave33a, 3711)
    wave32 = {n: v for n, v in wave33a.items()
              if v["module"] not in WAVE_33A and n != COUNT_33A}
    pin("32Public", wave32, 3057)
    typed_pins("32", wave32, 3057)
    wave31b = {n: v for n, v in wave32.items()
               if v["module"] not in WAVE_32 and n != COUNT_32}
    pin("31BPublic", wave31b, 2610)
    typed_pins("31B", wave31b, 2610)
    prior = {n: v for n, v in wave31b.items()
             if v["module"] not in WAVE_31B and n != COUNT_31B}
    pin("31APublic", prior, 1931)
    typed_pins("31A", prior, 1931)
    frozen = {n: v for n, v in prior.items()
              if v["module"] not in WAVE_31A and n != COUNT_31A}
    pin("30CPublic", frozen, 1623)
    typed_pins("30C", frozen, 1623)
    previous = {n: v for n, v in frozen.items()
                if v["module"] not in WAVE_C and n != FROZEN_COUNT}
    pin("30BPublic", previous, 1577)
    typed_pins("30B", previous, 1577)
    base = {n: v for n, v in previous.items()
            if v["module"] not in WAVE_B and n != PREVIOUS_COUNT}
    pin("30APublic", base, 1375)
    typed_pins("30A", base, 1375)
    old, new = migration
    rows = []
    for name, row in base.items():
        root, nodes = row["typeExpr"]
        normalized = []
        for tag, children in nodes:
            if tag.startswith(("p ", "l ", "d ")):
                tag = tag[0] + " " + tag.rsplit(" ", 1)[1]
            normalized.append([tag, children])
        rows.append([old if name == new else name, row["type"],
                     sha(canonical([root, normalized])), row["axioms"]])
    pin("v24Interface", rows, 1375)
    return PINS["v24Interface"]


def add_navigation(public, symbols, modules):
    """Separate an exact name, a compiler-supplied range and a context link.

    Lean provides no selection for some generated helpers such as foo.eq_1.
    For these, offer the nearest source-bearing prefix within the import
    closure. The link is explicitly contextual. It never gives the generated
    constant a fictitious source location or changes a proof dependency.
    """
    reachable = {}
    for m in sorted(modules, key=lambda x: modules[x]["order"]):
        reachable[m] = {m}.union(*(reachable[d] for d in modules[m]["imports"]))
    owners = collections.defaultdict(set)
    for row in public.values():
        for key in ("type", "proof"):
            for name in row["direct"][key]:
                if symbols[name]["local"]:
                    owners[name].add(row["module"])

    def exact(prefix):
        return [p for p in symbols.get(prefix, {}).get("occurrences", []) if p.get("exactName")]

    generated = re.compile(r"(?:_proof_\d+(?:_\d+)?|_(?:simp|abel)_\d+_\d+|_simp_\d+|eq_\d+|"
                           r"match_\d+(?:_\d+|\.eq_\d+)?|congr_simp|injEq|ctorIdx)")
    for n, users in owners.items():
        candidates = symbols[n]["occurrences"]
        require(all(any(entry["module"] in reachable[user] for entry in candidates) for user in users),
                f"Inaccessible dependency: {n}")
        ranges = [r for r in candidates if "source" in r]
        if ranges:
            require(len(ranges) == 1, f"Ambiguous source for {n}")
            target = n
            dest = ranges[0]
            kind = "exactSelection" if dest["exactName"] else "compilerRange"
        else:
            # First try the actual Lean prefix, including the private part.
            # If needed, strip only a verified module-specific private prefix.
            aliases = [n]
            for entry in candidates:
                prefix = "_private." + entry["module"] + ".0."
                if n.startswith(prefix):
                    aliases.append(n[len(prefix):])
            found = []
            for alias in aliases:
                prefix = alias
                while "." in prefix:
                    prefix = prefix.rsplit(".", 1)[0]
                    suffix = alias[len(prefix) + 1:]
                    if suffix == "mk.congr_simp" and exact(prefix):
                        # A structure constructor can share the structure's
                        # source selection. Check the actual constructor and
                        # compiler-generated congruence before using that range.
                        ctor = symbols.get(prefix + ".mk", {}).get("occurrences", [])
                        parent = exact(prefix)
                        if (len(ctor) == len(parent) == len(candidates) == 1
                                and parent[0]["kind"] == "inductive" and ctor[0]["kind"] == "ctor"
                                and candidates[0]["kind"] == "thm"
                                and ctor[0]["module"] == parent[0]["module"] == candidates[0]["module"]
                                and "source" in ctor[0]
                                and ctor[0]["source"]["lines"][0] == parent[0]["source"]["lines"][0]
                                and ctor[0]["source"]["nameColumns"] == parent[0]["source"]["nameColumns"]):
                            found.append((prefix, parent[0]))
                            break
                    if generated.fullmatch(suffix) and exact(prefix):
                        found.extend((prefix, entry) for entry in exact(prefix))
                        break
            require(len(found) == 1, f"No unique generated context for {n}")
            target, dest = found[0]
            kind = "generatedContext"
        require(all(dest["module"] in reachable[m] for m in users), f"Unreachable context: {n}")
        symbols[n]["navigation"] = {"kind": kind, "target": target,
                                    "file": dest["source"]["file"], "lines": dest["source"]["lines"]}



def catalogue(data, modules, lines):
    by_name = collections.defaultdict(list)
    symbols = {}
    public = {}
    for entry in data["constant"]:
        n, m = entry["name"], entry["module"]
        require(m in modules and set(entry["axioms"]) <= ALLOW and entry["kind"] != "axiom",
                f"Bad Lean declaration: {n} in {m}")
        by_name[n].append(entry)
    # A generated equation can be emitted in several modules. Do not select
    # an arbitrary occurrence as the unique owner of that name.
    for n, rows in by_name.items():
        occurrences = []
        for entry in rows:
            m = entry["module"]
            item = {"module": m, "kind": entry["kind"]}
            if entry["line"]:
                item["source"] = location(entry, lines)
                sel = selected(entry, lines)
                item["exactName"] = n == sel or n.endswith("." + sel)
            occurrences.append(item)
        symbols[n] = {"local": True, "occurrences": sorted(occurrences, key=lambda x: x["module"])}
    for n, ref in unique(data["external"]).items():
        require(n not in symbols and ref["module"] not in modules and ref["module"],
                f"Wrong external reference: {n}")
        symbols[n] = {"local": False, "module": ref["module"], "kind": ref["kind"]}
    for entry in data["constant"]:
        n, m = entry["name"], entry["module"]
        uses = set(entry["uses"])
        require(uses <= symbols.keys() and "sorryAx" not in uses, f"Unresolved reference: {n}")
        kind = explicit_theorem(entry, lines)
        if not kind:
            continue
        require(len(by_name[n]) == 1 and n not in public, f"Non-unique public name: {n}")
        require(set(entry["typeUses"]) | set(entry["bodyUses"]) == uses,
                f"Missing dependencies: {n}")
        require(entry["type"] and "⋯" not in entry["type"], f"Truncated type: {n}")
        check_dag(entry["expr"], n)
        public[n] = {
            "name": n, "kind": kind, "module": m, "source": location(entry, lines),
            "layer": modules[m]["layer"], "subLayer": modules[m]["subLayer"],
            "type": entry["type"], "universeParameters": entry["universes"],
            "typeExpr": entry["expr"], "typeSha256": sha(canonical(entry["expr"])),
            "axioms": entry["axioms"],
            "direct": {"type": sorted(entry["typeUses"]), "proof": sorted(entry["bodyUses"])},
        }
    pin("public", public, 4593)
    add_navigation(public, symbols, modules)
    return public, symbols, by_name


def check_index(data, public, modules):
    index = data["index"][0]
    pin("registry", index["registry"], 3347)
    pin("priority", index["priority"], 262)
    pin("30AOrder", ([i, m] for i, m in enumerate(index["baseModules"])), 51)
    pin("30BOrder", ([i, m] for i, m in enumerate(index["previousModules"])), 55)
    pin("30COrder", ([i, m] for i, m in enumerate(index["frozenModules"])), 56)
    pin("31AOrder", enumerate(index["wave31AModules"]), 61)
    pin("31BOrder", enumerate(index["wave31BModules"]), 66)
    pin("32Order", enumerate(index["wave32Modules"]), 74)
    pin("33AOrder", enumerate(index["wave33AModules"]), 86)
    pin("33BOrder", enumerate(index["currentModules"]), 100)
    pin("33ARegistry", index["wave33ARegistry"], 2466)
    pin("33APriority", index["priority"][:261], 261)
    require(index["frontier"] == [[NONLINEAR, GATE, "OpenGate"], [CANDIDATE, WEAK, "OpenGate"]]
            and index["weakWitness"] == LITERAL, "Wrong v4 frontier or weak witness")
    pin("32Registry", index["wave32Registry"], 1813)
    pin("32Priority", index["priority"][:260], 260)
    pin("31BRegistry", index["wave31BRegistry"], 1367)
    pin("31BPriority", index["priority"][:259], 259)
    pin("31ARegistry", index["wave31ARegistry"], 689)
    pin("31APriority", index["priority"][:258], 258)
    pin("30ARegistry", index["baseRegistry"], 136)
    pin("30BRegistry", index["previousRegistry"], 337)
    pin("30CRegistry", index["frozenRegistry"], 382)
    pin("30CPriority", index["priority"][:257], 257)
    pin("30BPriority", index["priority"][:256], 256)
    pin("30APriority", index["priority"][:255], 255)
    require(index["previousModules"] == index["baseModules"] + list(WAVE_B)
            and index["frozenModules"] == index["previousModules"] + list(WAVE_C)
            and index["wave31AModules"] == index["frozenModules"] + list(WAVE_31A)
            and index["wave31BModules"] == index["wave31AModules"] + list(WAVE_31B)
            and index["wave32Modules"] == index["wave31BModules"] + list(WAVE_32)
            and index["wave33AModules"] == index["wave32Modules"] + list(WAVE_33A)
            and index["currentModules"] == index["wave33AModules"] + list(WAVE_33B)
            == modules[AGG]["imports"] and index["registry"][:136] == index["baseRegistry"]
            and index["registry"][:337] == index["previousRegistry"]
            and index["registry"][:382] == index["frozenRegistry"]
            and index["registry"][:689] == index["wave31ARegistry"]
            and index["registry"][:1367] == index["wave31BRegistry"]
            and index["registry"][:1813] == index["wave32Registry"]
            and index["registry"][:2466] == index["wave33ARegistry"],
            "Changed 30A, 30B, 30C, 31A, 31B, 32 or 33A prefix, or incomplete 33B registry")
    require(set(index["registry"][136:337]) ==
            {n for n, v in public.items() if v["module"] in WAVE_B}
            and set(index["registry"][337:382]) ==
            {n for n, v in public.items() if v["module"] in WAVE_C}
            and set(index["registry"][382:689]) ==
            {n for n, v in public.items() if v["module"] in WAVE_31A}
            and set(index["registry"][689:1367]) ==
            {n for n, v in public.items() if v["module"] in WAVE_31B}
            and set(index["registry"][1367:1813]) ==
            {n for n, v in public.items() if v["module"] in WAVE_32}
            and set(index["registry"][1813:2466]) ==
            {n for n, v in public.items() if v["module"] in WAVE_33A}
            and set(index["registry"][2466:]) ==
            {n for n, v in public.items() if v["module"] in WAVE_33B}
            and index["priority"][-7:] ==
            [PREVIOUS_COUNT, FROZEN_COUNT, COUNT_31A, COUNT_31B, COUNT_32, COUNT_33A, CURRENT_COUNT]
            and REG + ".module_count" in index["priority"],
            "Missing proof from a new module or registry count")
    roles = unique(data["role"])
    counts = collections.Counter(r["role"] for r in roles.values())
    require(counts == {"Sector": 2524, "Bridge": 823, "OpenClaims": 2, "NumericalEvidence": 6},
            "Unexpected registry role counts")
    proofs = {n: r for n, r in roles.items() if r["role"] in ("Sector", "Bridge")}
    require(set(index["registry"]) == proofs.keys()
            and set(index["priority"]).isdisjoint(proofs), "Registry and priorities overlap")
    require({r["module"] for r in proofs.values()} == set(modules[AGG]["imports"]),
            "Not every direct module is represented")
    for n, r in proofs.items():
        require(n in public and r["module"] == public[n]["module"], f"Wrong proof owner for {n}")
    old, new = index["moved"]
    require(old == "SeedCore.L3_LatticeHodge.dirac_neutral_gauss_solvable" and old not in public
            and new == "SeedCore.L4_DiracWilsonWellPosed.dirac_neutral_gauss_solvable"
            and new in index["priority"], "Bad Gauss migration")
    notices = unique(data["notice"])
    require(notices.keys() == roles.keys() - proofs.keys(), "Missing non-proof notice")
    for n, item in notices.items():
        expected = "OpenGate" if n in HISTORY else "NumericalEvidence"
        require(item["axis"] == expected and
                {k: v for k, v in item.items() if k != "axis"} ==
                {k: v for k, v in roles[n].items() if k != "module"}, f"Wrong notice: {n}")
    goals = {n: r for n, r in roles.items() if r["role"] == "OpenClaims"}
    require(goals.keys() == HISTORY, "Wrong historical claims")
    reports = {n: r for n, r in roles.items() if r["role"] == "NumericalEvidence"}
    topics = {}
    for topic in data["topic"]:
        axes, gs, rs = (topic[key] for key in ("axes", "goals", "reports"))
        require(axes and set(axes) <= AXES - {"NumericalEvidence"} and len(set(axes)) == len(axes)
                and ("UnconditionalCore" not in axes or len(axes) == 1), "Invalid assumption axis")
        require(set(gs) <= HISTORY and set(rs) <= reports.keys() and len(set(gs)) == len(gs)
                and len(set(rs)) == len(rs), "Bad goal or protocol link")
        require(topic["model"] and topic["boundary"] and topic["names"], "Empty topic")
        for n in topic["names"]:
            require(n in public and n not in topics, f"Invalid card target: {n}")
            direct = set(public[n]["direct"]["type"])
            scope = ACTIVE_TYPES if public[n]["module"] in WAVE_33B else HISTORY
            used = scope & direct
            links = (HISTORY & direct) | {PREDECESSOR[g] for g in OPEN & direct}
            require(("OpenGate" in axes) == bool(used) and links.issubset(gs),
                    f"Misstated open hypothesis: {n}")
            topics[n] = topic
    require(topics.keys() == proofs.keys() | set(index["priority"]) and len(topics) == 3609,
            "Incomplete topic coverage")
    # Match the reviewed axes and boundaries independently of card counts.
    pin("30BRoleData", ([n, r] for n, r in roles.items()
                        if r["module"] not in WAVE_C + WAVE_31A + WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B), 345)
    pin("30CRoleData", ([n, r] for n, r in roles.items()
                        if r["module"] not in WAVE_31A + WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B), 390)
    pin("31ARoleData", ([n, r] for n, r in roles.items()
                        if r["module"] not in WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B), 697)
    pin("31BRoleData", ([n, r] for n, r in roles.items()
                        if r["module"] not in WAVE_32 + WAVE_33A + WAVE_33B), 1375)
    pin("32RoleData", ([n, r] for n, r in roles.items() if r["module"] not in WAVE_33A + WAVE_33B), 1821)
    pin("33ARoleData", ([n, r] for n, r in roles.items() if r["module"] not in WAVE_33B), 2474)
    pin("roleData", ([n, r] for n, r in roles.items()), 3355)
    frozen = set(index["frozenRegistry"]) | set(index["priority"][:257])
    prior = set(index["wave31ARegistry"]) | set(index["priority"][:258])
    wave31b = set(index["wave31BRegistry"]) | set(index["priority"][:259])
    wave32 = set(index["wave32Registry"]) | set(index["priority"][:260])
    topic_rows = [[n, t["axes"], t["model"], t["boundary"], t["goals"], t["reports"]]
                  for n, t in topics.items()]
    pin("30CTopicData", (r for r in topic_rows if r[0] in frozen), 639)
    pin("31ATopicData", (r for r in topic_rows if r[0] in prior), 947)
    pin("31BTopicData", (r for r in topic_rows if r[0] in wave31b), 1626)
    pin("32TopicData", (r for r in topic_rows if r[0] in wave32), 2073)
    wave33a = set(index["wave33ARegistry"]) | set(index["priority"][:261])
    pin("33ATopicData", (r for r in topic_rows if r[0] in wave33a), 2727)
    pin("topicData", topic_rows, 3609)
    return proofs, goals, reports, topics


def observations(stage, results, report):
    """Select public scalars from the hashed bytes. Do not copy raw reports,
    host metadata, simulation paths, or any of the private JSON documents."""
    j = json.loads(results)
    ls = report.decode("utf-8-sig").splitlines()
    if stage == "1B":
        summary = j["summary"]
        require(summary == {"01": "FAIL", "04": "PASS", "08": "FAIL", "20": "PASS",
                            "29": "PASS", "B": "FAIL"} and "10 z 306" in ls[16]
                and "3 karty PASS, 3 FAIL" in ls[20], "1B summary")
        return {
            "verdict": "FAIL", "criteria": summary, "reportLines": [[14, 21]],
            "inconsistentProbes": 10, "totalProbes": 306, "permitted": 0,
            "scope": "Wersja 1. Sondy lokalne i całkowity strumień to różne testy. "
                     "Okno anihilacji objęło powrót fali. Bilans obejmuje trzy porażki.",
        }
    if stage == "2B":
        tests = [t for t in j["criteria"]["08"] if t["id"].endswith(".no_remnant")]
        values = {t["id"]: t["value"]["emax_ratio"] for t in tests}
        require(set(values) == {"V08a.no_remnant", "V08b.no_remnant"} and len(tests) == 2
                and all(t["status"] == "PASS" and t["threshold"]["emax_ratio_max"] == 0.15
                        for t in tests) and max(values.values()) <= 0.15
                and j["summary"] == {"01": "PASS", "08": "PASS", "M": "PASS"}
                and "0,045" in ls[64] and "0,029" in ls[64], "2B thresholds")
        return {
            "verdict": "PASS", "criteria": j["summary"], "emaxRatio": values, "maximum": 0.15,
            "reportLines": [[9, 17], [21, 24], [64, 65]],
            "scope": "Osobny protokół po 1B. Zmieniono lokalizację, okno i miarę ruchu. "
                     "Progi ustalono po poznaniu v1. Wyniki 1B pozostają w mocy.",
        }
    if stage == "3B":
        raw = j["selftest"]["extended_precision_2^4"]
        error = max(abs(raw[k]["ratio_minus_1"]) for k in ("SU2", "SU3"))
        require(error < 1e-13 and "8,8e-17" in ls[40]
                and j["verdict"] == {"gate_L": True, "K22": "PASS", "K23": "PASS",
                                     "F1": True, "F2": True}, "3B normalization")
        return {
            "verdict": "PASS", "criteria": j["verdict"], "maxAbsRatioMinusOne": error,
            "strictUpperBound": 1e-13, "lattice": "2^4", "reportLines": [[1, 7], [41, 41]],
            "scope": "Kontrola S/(2N S_std) w euklidesowym Monte Carlo dla osobnych "
                     "SU(2) i SU(3). Uwięzienie w kontinuum i luka masowa pozostają otwarte.",
        }
    if stage == "4B":
        def ratios(key):
            return [j["criteria"][f"{key}_b{i}"]["ratio"] for i in (1, 2)]
        bend, delay = ratios("R1"), ratios("R2")
        require(max(abs(x - 2) for x in bend) <= 0.04 and max(abs(x - 2) for x in delay) <= 0.06
                and "R1 b1" in ls[128] and "R2 b1" in ls[163]
                and set(j["verdict"].values()) == {"PASS"}, "4B optics")
        return {
            "verdict": "PASS", "R1Deflection": bend, "R2ShapiroDelay": delay, "reference": 2,
            "tolerances": {"R1": 0.04, "R2": 0.06},
            "reportLines": [[1, 1], [129, 131], [164, 164]],
            "scope": "Zadane Φ = −GM/r i dwie wartości γ. Ugięcie R1 rozdzielamy od czasu "
                     "przelotu R2. Żaden iloraz nie wyznacza współczynnika drugiego rzędu.",
        }
    if stage == "5B":
        rounded = j["part1"]["criteria"]["P_I5_Q_RN_lam0.0"]["Q_RN"]["0.15"]
        measured = float(ls[90].split("|")[-2].strip())
        require(rounded == float(format(measured, ".6g")) and abs(measured - 1) <= 1e-4
                and "7.6e-06" in ls[109] and j["verdict_5B"] == "PASS", "5B RN check")
        return {
            "verdict": "PASS", "Q_RN_report": measured, "Q_RN_json": rounded,
            "absoluteErrorReported": 7.6e-6, "tolerance": 1e-4,
            "reportLines": [[1, 1], [91, 91], [110, 110]],
            "scope": "Wybrane rozwiązanie EYMH. Wartość w JSON jest zaokrąglona. "
                     "Błąd pochodzi z raportu. α_G, v i λ są danymi modelu.",
        }
    require(stage == "6B", "Unknown numerical protocol")
    mu = j["part2_summary"]["box_diagnostic"]["h0.5"]["mu_inf_over_mu_Lmax"]
    counts = j["verdict_by_part"]["counts"]
    require(j["verdict_6B"] == "PASS" and 0.25 < mu < 0.75 and "0,309" in ls[322]
            and j["part2_physics_classification"] == "nierozstrzygniete"
            and counts == {"gate": "34/34", "I": "33/33", "II": "69/69", "III": "42/42"},
            "6B protocol and physics must be distinguished")
    return {
        "technicalVerdict": "PASS", "technicalCounts": counts, "partIIPhysics": "INCONCLUSIVE",
        "muInfOverMu16": mu, "T": 1, "h": 0.5, "lower": 0.25, "upper": 0.75,
        "reportLines": [[25, 25], [302, 323]],
        "scope": "Fizyczny wynik części II pozostaje nierozstrzygnięty. "
                 "T = 1, h = 0,5, L do 16. Oddzielić h = 0,375 oraz późniejsze L = 20. "
                 "Twierdzenie o chiralności nie rozstrzyga ekstrapolacji momentu.",
    }


def evidence(directory, reports, registry_lines):
    pin("evidence", (pair for r in reports.values() for pair in r["refs"]), 30)
    labels = ["protocol", "frozenCodeManifest", "runManifest", "results", "report"]
    stages = {"39": "1B", "44": "2B", "56": "3B", "67": "4B", "81": "5B", "89": "6B"}
    evidence_by_stage = {}
    seen = set()
    for name, row in reports.items():
        stage = stages[name[:2]]
        require(stage not in evidence_by_stage and len(row["refs"]) == 5
                and row["refs"][-1][0] == name, f"Bad references for {stage}")
        files, content = {}, {}
        for label, (filename, expected) in zip(labels, row["refs"]):
            require(re.fullmatch(r"[a-zA-Z0-9._-]+", filename) and ".." not in filename
                    and filename not in seen, f"Invalid or duplicate file: {filename}")
            seen.add(filename)
            path = directory / filename
            require(path.is_file() and not path.is_symlink(), f"Missing or linked: {filename}")
            raw = path.read_bytes()
            require(sha(raw) == expected, f"SHA-256 mismatch: {filename}")
            content[label] = raw
            files[label] = {"file": filename, "bytes": len(raw), "sha256": expected}
        item = observations(stage, content["results"], content["report"])
        key = ".numericalEvidence evidence" + files["protocol"]["file"][:2]
        evidence_by_stage[stage] = {
            "axis": "NumericalEvidence", "sourceModule": row["module"],
            "registryLine": exact_line(registry_lines, key),
            "observable": row["observable"], "tolerance": row["tolerance"],
            "registryOutcome": row["outcome"], "files": files, "observation": item,
            "linkToProof": "thematicOnly",
        }
    require(set(evidence_by_stage) == set(stages.values()) and len(seen) == 30,
            "Expected six disjoint five-file protocols")
    return evidence_by_stage


def exact_line(lines, needle):
    hits = [n for n, line in enumerate(lines, start=1) if needle in line]
    require(len(hits) == 1, f"Ambiguous source for {needle}")
    return hits[0]


def historical_claims(goals, rows, lines):
    result = {}
    for goal, row in goals.items():
        kind = "continuum" if goal == V2 + "GateV2" else "localization"
        info = rows[goal]
        require(len(info) == 1 and info[0]["kind"] == "inductive"
                and info[0]["module"] == row["module"], f"Missing open goal type: {goal}")
        result[goal] = {
            "axis": "OpenGate", "claim": "Nonempty " + goal, "witness": None,
            "source": location(info[0], lines),
            "registryLine": exact_line(lines[REG], ".openClaims ." + kind),
            "registryGoalLine": exact_line(lines[REG], "=> Nonempty " + goal.split(".")[-1]),
        }
    result[GATE].update(status="equivalentOpenProblem", current=NONLINEAR,
                        equivalence=EQUIVALENCE, regularCriterion=REGULAR)
    result[WEAK].update(status="provedWeakDefinition", current=CANDIDATE,
                        witness=LITERAL, counterexample=INSUFFICIENCY, physicalBindingProved=False,
                        interpretation="Bezźródłowe fale stojące świadczą o słabości definicji. "
                                       "Fizyczne wiązanie pozostaje otwarte.")
    return result


def current_claims(index, rows, lines):
    result = {}
    for goal, older, axis in index["frontier"]:
        info = rows[goal]
        kind, tag = ("def", ".nonlinear") if goal == NONLINEAR else ("inductive", ".candidate")
        require(len(info) == 1 and info[0]["kind"] == kind and goal == info[0]["module"] + "."
                + goal.split(".")[-1], f"Missing or misclassified v4 goal: {goal}")
        result[goal] = {
            "axis": axis, "status": "open", "witness": None, "predecessor": older,
            "claim": goal + " 1" if goal == NONLINEAR else "Nonempty " + goal,
            "source": location(info[0], lines),
            "registryGoalLine": exact_line(lines[REG], tag + " => " +
                (goal + " 1" if goal == NONLINEAR else "Nonempty " + goal)),
        }
    result[NONLINEAR].update(equivalence=EQUIVALENCE, regularCriterion=REGULAR,
        regularOnly="MeshCauchy 1 ∧ SpatialRegular (traceAt 1)",
        boundary="Kryterium przestrzenne dotyczy istnienia regularnego świadka GateV2. "
                 "Świadek neutralny dla q=0 ma inne dane początkowe.")
    result[CANDIDATE].update(excludes=INSUFFICIENCY,
        boundary="Filtr wymaga BoundedSecondMoment i wyklucza FlatSourceFree. "
                 "Wiązanie dynamiczne, stabilność i kontrola obserwabli pozostają otwarte.")
    return result


def enrich_example(q, public, symbols):
    """The reviewed bilingual text is valid only for this exact Lean statement."""
    theorem = public[SAMPLE]
    require(theorem["typeSha256"] ==
            "aefdec05a6fe99d7549da03a9a9efb75c4812c8b4360e981fcb53fc983c731b8",
            "Review quotation after a change to one_flow_variantB")
    require(theorem["source"]["lines"] == [51, 55] and
            q["given"]["axes"] == ["ExternalParameter"] and not q["given"]["requiresOpenType"]
            and not q["numerics"]["protocols"] and set(q["open"]["relatedGoals"]) == HISTORY,
            "Review one_flow_variantB assumptions")
    one = FLOW + "OneFlow"
    components = [one + "." + f for f in ("start", "dyn", "gauss", "norm", "energy")]
    inputs = [V1 + "uniformDims", V1 + "meshH", V1 + "sampledInitPsi", V1 + "sampledInitA",
              V2 + "sampledInitEB"]
    main = [FLOW + "one_flow", V2 + "exact_start"]
    require(set(inputs + [one]) <= set(theorem["direct"]["type"])
            and set(main) <= set(theorem["direct"]["proof"]), "Changed variant B proof")
    for n in inputs + main + components + [one]:
        target = symbols[n]["occurrences"]
        require(len(target) == 1 and target[0].get("exactName"), f"Unresolved example: {n}")
    q["proved"]["quotation"] = {
        "pl": "Na każdej ustalonej siatce o boku N + 1 ≥ 3 istnieje dokładnie jedna trajektoria "
              "DWM ze startem B. Spełnia równania ruchu i prawo Gaussa oraz zachowuje normę i energię.",
        "en": "On each fixed lattice of side N + 1 ≥ 3 there is a unique DWM trajectory with "
              "initial data B. It satisfies the equations of motion and Gauss’s law and preserves "
              "norm and energy.",
    }
    q["given"]["chosenParameters"] = ["h = meshH N", "m = h", "r = 1", "q = 1", "b(x) = 2h³"]
    q["given"]["definitions"] = inputs
    q["proof"]["steps"] = main
    q["proof"]["structure"] = one
    q["proof"]["fields"] = components
    q["open"]["boundaryEn"] = (
        "The parameters are fixed for this model. The continuum limit and persistent soliton "
        "localization remain open. Neither open witness is required for this finite-lattice proof.")


def make_cards(proofs, topics, public, symbols, raw, lines, runs):
    # Resolve each quotation in the definition that introduced it.
    wave_b = {n for n, r in proofs.items() if r["module"] in WAVE_B}
    wave_c = {n for n, r in proofs.items() if r["module"] in WAVE_C}
    wave_31a = {n for n, r in proofs.items() if r["module"] in WAVE_31A}
    wave_31b = {n for n, r in proofs.items() if r["module"] in WAVE_31B}
    wave_32 = {n for n, r in proofs.items() if r["module"] in WAVE_32}
    wave_33a = {n for n, r in proofs.items() if r["module"] in WAVE_33A}
    wave_33b = {n for n, r in proofs.items() if r["module"] in WAVE_33B}
    base_names = proofs.keys() - wave_b - wave_c - wave_31a - wave_31b - wave_32 - wave_33a - wave_33b
    registry = quoted_locations(REG + ".entries", raw, base_names, lines)
    registry.update(quoted_locations(REG + ".Wave30B.entries", raw, wave_b, lines))
    registry.update(quoted_locations(REG + ".Wave30C.entries", raw, wave_c, lines))
    registry.update(quoted_locations(REG + ".Wave31A.entries", raw, wave_31a, lines))
    registry.update(quoted_locations(REG + ".Wave31B.entries", raw, wave_31b, lines))
    registry.update(quoted_locations(REG + ".Wave32.entries", raw, wave_32, lines))
    registry.update(quoted_locations(REG + ".Wave33A.entries", raw, wave_33a, lines))
    registry.update(quoted_locations(REG + ".Wave33B.entries", raw, wave_33b, lines))
    index = quoted_locations(INDEX + ".topics", raw, topics, lines)
    stages = {r["files"]["report"]["file"]: stage for stage, r in runs.items()}
    cards = []
    # Preserve the entire 33A prefix, including all historical locations and labels.
    additions = wave_33a | wave_33b | {COUNT_33A, CURRENT_COUNT}
    previous = [SAMPLE] + sorted(set(topics) - additions - {SAMPLE})
    for n in previous + [name for name in topics if name in additions]:
        row, topic = public[n], topics[n]
        statement = raw[n][0]["statement"]
        args = statement["parameters"]
        require("⋯" not in str(statement) and statement["conclusion"], f"Truncated card: {n}")
        for arg in args:
            require(set(arg["uses"]) <= set(row["direct"]["type"]), f"Unexpected argument: {n}")
        scope = ACTIVE_TYPES if n in wave_33b else HISTORY
        given = sorted({d for p in args for d in p["uses"] if d in scope})
        # Keep the actual witness-typed parameters distinct from mere mentions
        # of an open question, e.g. the equivalence in the registry's open_goals.
        local = [d for d in row["direct"]["proof"] if symbols[d]["local"]]
        questions = {
            "proved": {"leanType": row["type"], "typeSha256": row["typeSha256"],
                       "conclusion": statement["conclusion"]},
            "given": {"axes": topic["axes"], "parameters": [
                {k: v for k, v in p.items() if k != "uses"} for p in args],
                "requiresOpenType": given,
                "mentionsOpenType": sorted(scope.intersection(row["direct"]["type"]))},
            "proof": {"directLocal": local, "axioms": row["axioms"],
                      "allDependencies": f"#/declarations/{n}/direct"},
            "numerics": {"protocols": [stages[f] for f in topic["reports"]],
                         "link": "thematicOnly"},
            "open": {"boundary": topic["boundary"], "relatedGoals": topic["goals"],
                     "openClaimsProved": []},
        }
        if n in wave_33b:
            question = questions["open"]
            question["historicalReferences"] = topic["goals"]
            question["relatedGoals"] = [g for g, older in PREDECESSOR.items() if older in topic["goals"]]
            if n == LITERAL:
                question.update(historicalClaimsProved=[WEAK], physicalBindingProved=False,
                                interpretation="sourceFreeStandingWaveCounterexample")
        if n == SAMPLE:
            enrich_example(questions, public, symbols)
        role = proofs.get(n)
        cards.append({
            "declaration": n, "source": row["source"], "proofStatus": "LeanTheorem",
            "origin": "registry" if role else "priority", "role": role,
            "registrySource": registry.get(n), "indexSource": index[n],
            "model": topic["model"], "questions": questions,
        })
    return cards


QUESTIONS = {
    "proved": ["Co udowodniono?", "What was proved?"],
    "given": ["Przy jakich założeniach?", "Under which assumptions?"],
    "proof": ["Z czego korzysta dowód?", "What does the proof use?"],
    "numerics": ["Jakie wyniki numeryczne są powiązane?", "Which numerical results are related?"],
    "open": ["Co pozostaje otwarte?", "What remains open?"],
}


def build_manifest(data, sums, directory):
    version = data["index"][0]["leanVersion"]
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    require(version == "4.37.0-rc1" and toolchain == "leanprover/lean4:v" + version,
            "Wrong Lean toolchain")
    pin("modules", (r["module"] for r in data["module"]), 141)
    lines = source_lines(r["module"] for r in data["module"])
    modules = module_graph(data["module"], lines, sums)
    public, symbols, by_name = catalogue(data, modules, lines)
    proofs, goals, reports, topics = check_index(data, public, modules)
    runs = evidence(directory, reports, lines[REG])
    historical = historical_claims(goals, by_name, lines)
    index = data["index"][0]
    open_claims = current_claims(index, by_name, lines)
    cards = make_cards(proofs, topics, public, symbols, by_name, lines, runs)
    old, new = data["index"][0]["moved"]
    frozen_interface = interface_digest(public, (old, new))
    return {
        "schema": "seed.portal/33B.1", "toolchain": toolchain,
        "baseline": {"label": "SEED v2.4", "interfaceSha256": frozen_interface,
                     "archive": "SEED_v2_4_LeanCore.tar.gz",
                     "sha256": "04faab86cba9b2da4c5b2ff0b2ee3e32a77befd145d6c0bdf3993b45dde44ff9"},
        "sourceFiles": sums, "sourceSha256": sha(canonical(sums)),
        "compiledTypesSha256": PINS["33BTypes"],
        "previousInterface": {"schema": "seed.portal/33A.1", "declarations": 3711,
                              "modules": 127, "coreModules": 86, "registry": 2466, "priority": 261,
                              "compiledTypesSha256": PINS["33ATypes"],
                              "sourceSha256": PINS["33AFrozenMeta"],
                              "manifestSha256": PINS["33AManifest"]},
        "interface32": {"schema": "seed.portal/32.1", "declarations": 3057,
                              "modules": 115, "coreModules": 74, "registry": 1813, "priority": 260,
                              "compiledTypesSha256": PINS["32Types"],
                              "sourceSha256": PINS["32FrozenMeta"],
                              "manifestSha256": PINS["32Manifest"]},
        "interface31B": {"schema": "seed.portal/31B.1", "declarations": 2610,
                              "modules": 107, "coreModules": 66, "registry": 1367, "priority": 259,
                              "compiledTypesSha256": PINS["31BTypes"],
                              "sourceSha256": PINS["31BFrozenMeta"],
                              "manifestSha256": PINS["31BManifest"]},
        "interface31A": {"schema": "seed.portal/31A.1", "declarations": 1931,
                              "modules": 102, "coreModules": 61, "registry": 689, "priority": 258,
                              "compiledTypesSha256": PINS["31ATypes"],
                              "sourceSha256": PINS["31AFrozenMeta"],
                              "manifestSha256": PINS["31AManifest"]},
        "interface30C": {"schema": "seed.portal/30C.1", "declarations": 1623,
                              "modules": 97, "coreModules": 56, "registry": 382, "priority": 257,
                              "compiledTypesSha256": PINS["30CTypes"],
                              "sourceSha256": PINS["30CFrozenMeta"],
                              "manifestSha256": PINS["30CManifest"]},
        "interface30B": {"schema": "seed.portal/30B.1", "declarations": 1577,
                         "modules": 96, "coreModules": 55, "registry": 337, "priority": 256,
                         "compiledTypesSha256": PINS["30BTypes"]},
        "baseInterface": {"schema": "seed.portal/30A.1", "declarations": 1375,
                          "modules": 92, "coreModules": 51, "registry": 136, "priority": 255,
                          "compiledTypesSha256": PINS["30ATypes"]},
        "registryCount": CURRENT_COUNT,
        "movedFromV24": {old: new}, "modules": modules,
        "coreImports": modules[AGG]["imports"], "declarations": public,
        "symbols": symbols, "assumptionAxes": sorted(AXES),
        "questions": [{"id": k, "pl": v[0], "en": v[1]} for k, v in QUESTIONS.items()],
        "cards": cards, "openClaims": open_claims, "historicalClaims": historical,
        "frontierV4": {"registry": REG + ".Wave33B.openGoalsV4", "index": INDEX + ".frontierV4",
                       "goals": [g[0] for g in index["frontier"]],
                       "weakDefinitionWitness": index["weakWitness"], "physicalBindingProved": False},
        "numericalEvidence": runs,
        "semantics": {
            "source": "Relative to the 33B source tree. Lines are one-based, name columns "
                      "are zero-based Unicode code points and end columns are exclusive.",
            "order": "Strictly decreasing on imports. Auxiliary modules inherit the highest "
                     "dependency level. Aggregate, registry and index use ranks 9 to 11 only for sorting.",
            "typeExpr": "Lean 4.37 Expr DAG v1 [root,nodes]. Each node holds a tag and child indices. "
                        "Variable indices, levels and binder kinds are explicit. mdata wrapper retained "
                        "without elaborator annotations. SHA-256 over compact canonical UTF-8 JSON.",
            "direct": "Exact constant names in the type and proof. Resolve in symbols. Generated "
                      "helpers can lack a source selection. External symbols are identified by module.",
            "navigation": "Every direct local dependency links either to the exact selected name, "
                          "a Lean compiler range, or a separately labelled generatedContext. The last "
                          "points to an enclosing name, never to an invented line for a generated helper.",
            "axes": "Model assumptions independent of proof status. All binders apply even for "
                    "UnconditionalCore. OpenGate marks occurrence in the type. Only requiresOpenType "
                    "identifies witness parameters. NumericalEvidence records frozen tests only.",
            "goals": "First 2727 cards retain historical goal links, axes and wording from 33A. "
                     "Resolve those IDs in historicalClaims. Current statuses and the only two "
                     "open targets are in openClaims, indexed by frontierV4. GateV2 is equivalent "
                     "to the first target. The original localization test has a source-free witness.",
            "scope": "A finite test gives no formal bridge from the solver to the theorem. "
                     "The index supplies reviewed scope notes. Lean supplies the precise statements.",
        },
    }


def check_manifest(obj):
    """Validate all internal card links and the distinctions used by the UI."""
    cards = unique(obj["cards"], "declaration")
    defs, symbols = obj["declarations"], obj["symbols"]
    protocols = obj["numericalEvidence"]
    require(obj["schema"] == "seed.portal/33B.1" and obj["registryCount"] == CURRENT_COUNT
            and obj["compiledTypesSha256"] == PINS["33BTypes"]
            and obj["previousInterface"] == {
                "schema": "seed.portal/33A.1", "declarations": 3711, "modules": 127,
                "coreModules": 86, "registry": 2466, "priority": 261,
                "compiledTypesSha256": PINS["33ATypes"], "sourceSha256": PINS["33AFrozenMeta"],
                "manifestSha256": PINS["33AManifest"]}
            and obj["interface32"] == {
                "schema": "seed.portal/32.1", "declarations": 3057, "modules": 115,
                "coreModules": 74, "registry": 1813, "priority": 260,
                "compiledTypesSha256": PINS["32Types"], "sourceSha256": PINS["32FrozenMeta"],
                "manifestSha256": PINS["32Manifest"]}
            and obj["interface31B"] == {
                "schema": "seed.portal/31B.1", "declarations": 2610, "modules": 107,
                "coreModules": 66, "registry": 1367, "priority": 259,
                "compiledTypesSha256": PINS["31BTypes"], "sourceSha256": PINS["31BFrozenMeta"],
                "manifestSha256": PINS["31BManifest"]}
            and obj["interface31A"] == {
                "schema": "seed.portal/31A.1", "declarations": 1931, "modules": 102,
                "coreModules": 61, "registry": 689, "priority": 258,
                "compiledTypesSha256": PINS["31ATypes"], "sourceSha256": PINS["31AFrozenMeta"],
                "manifestSha256": PINS["31AManifest"]}
            and obj["interface30C"] == {
                "schema": "seed.portal/30C.1", "declarations": 1623, "modules": 97,
                "coreModules": 56, "registry": 382, "priority": 257,
                "compiledTypesSha256": PINS["30CTypes"], "sourceSha256": PINS["30CFrozenMeta"],
                "manifestSha256": PINS["30CManifest"]}
            and obj["interface30B"] == {
                "schema": "seed.portal/30B.1", "declarations": 1577, "modules": 96,
                "coreModules": 55, "registry": 337, "priority": 256,
                "compiledTypesSha256": PINS["30BTypes"]}
            and obj["baseInterface"] == {
                "schema": "seed.portal/30A.1", "declarations": 1375, "modules": 92,
                "coreModules": 51, "registry": 136, "priority": 255,
                "compiledTypesSha256": PINS["30ATypes"]},
            "Wrong interface version")
    require(len(cards) == 3609 and next(iter(cards)) == SAMPLE, "Wrong example or card count")
    require(obj["coreImports"] == obj["modules"][AGG]["imports"] and
            obj["coreImports"][-len(ADDITIONS):] == list(ADDITIONS) and len(defs) == 4593,
            "Wrong registry version or incomplete catalogue")
    pin("modules", obj["modules"], 141)
    pin("33BOrder", enumerate(obj["coreImports"]), 100)
    pin("public", defs, 4593)
    pin("registry", (n for n, c in cards.items() if c["origin"] == "registry"), 3347)
    pin("priority", (n for n, c in cards.items() if c["origin"] == "priority"), 262)
    pin("33ACards", enumerate(obj["cards"][:2727]), 2727)
    pin("32Cards", enumerate(obj["cards"][:2073]), 2073)
    previous = [c for n, c in cards.items() if defs[n]["module"] not in WAVE_32 + WAVE_33A + WAVE_33B
                and n not in (COUNT_32, COUNT_33A, CURRENT_COUNT)]
    pin("31BCards", enumerate(previous), 1626)
    # Earlier releases allowed the locations of the three edited files to move.
    positions = {"source", "indexSource", "registrySource"}
    prior = [[n, {k: v for k, v in c.items() if k not in positions}]
             for n, c in cards.items() if defs[n]["module"] not in WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B
             and n not in (COUNT_31B, COUNT_32, COUNT_33A, CURRENT_COUNT)]
    pin("31ACards", prior, 947)
    pin("30CCards", (r for r in prior if defs[r[0]]["module"] not in WAVE_31A
                     and r[0] != COUNT_31A), 639)
    require(len(obj["sourceFiles"]) == 146 and
            obj["sourceSha256"] == sha(canonical(obj["sourceFiles"])), "Bad source inventory")
    for n, row in defs.items():
        require(row["name"] == n and row["typeSha256"] == sha(canonical(row["typeExpr"])),
                f"Bad compiled type: {n}")
    require(len(obj["movedFromV24"]) == 1, "Missing or ambiguous migration")
    interface_digest(defs, next(iter(obj["movedFromV24"].items())))
    history, current = obj["historicalClaims"], obj["openClaims"]
    require(set(current) == OPEN and all(g["witness"] is None and g["status"] == "open"
            for g in current.values()) and current[NONLINEAR]["claim"] == NONLINEAR + " 1"
            and current[CANDIDATE]["claim"] == "Nonempty " + CANDIDATE,
            "Only the nonlinear gate at charge one and the candidate are open")
    require(set(history) == HISTORY and history[GATE]["witness"] is None
            and history[GATE]["equivalence"] == EQUIVALENCE and history[WEAK]["witness"] == LITERAL
            and history[WEAK]["physicalBindingProved"] is False
            and history[WEAK]["counterexample"] == INSUFFICIENCY
            and obj["frontierV4"]["goals"] == [NONLINEAR, CANDIDATE]
            and obj["frontierV4"]["physicalBindingProved"] is False
            and obj["frontierV4"]["weakDefinitionWitness"] == LITERAL,
            "The old localization definition has a source-free counterexample")
    literal = cards[LITERAL]["questions"]
    require(literal["open"]["historicalClaimsProved"] == [WEAK]
            and literal["open"]["physicalBindingProved"] is False
            and literal["open"]["relatedGoals"] == [CANDIDATE]
            and not literal["given"]["requiresOpenType"] and not literal["given"]["mentionsOpenType"]
            and "OpenGate" not in literal["given"]["axes"] and WEAK in defs[LITERAL]["direct"]["type"]
            and {LITERAL, INSUFFICIENCY, EQUIVALENCE, REGULAR} <= cards.keys(),
            "Invalid standing-wave interpretation")
    frontier = {k: obj[k] for k in ("openClaims", "historicalClaims", "frontierV4")}
    require(sha(canonical(frontier)) == PINS["33BFrontier"], "Changed historical or current status")
    require(protocols["1B"]["observation"]["verdict"] == "FAIL"
            and protocols["6B"]["observation"]["partIIPhysics"] == "INCONCLUSIVE"
            and "verdict" not in protocols["6B"]["observation"], "Misleading numerical verdict")
    for n, card in cards.items():
        q = card["questions"]
        require(q.keys() == QUESTIONS.keys() and n in defs and card["source"] == defs[n]["source"],
                f"Incomplete card: {n}")
        require(q["proved"]["leanType"] == defs[n]["type"]
                and q["proved"]["typeSha256"] == defs[n]["typeSha256"]
                and q["proof"]["axioms"] == defs[n]["axioms"]
                and not q["open"]["openClaimsProved"], f"Wrong claim: {n}")
        require(set(q["numerics"]["protocols"]) <= protocols.keys()
                and set(q["open"]["relatedGoals"]) <= (OPEN if defs[n]["module"] in WAVE_33B else HISTORY), f"Dangling card links: {n}")
        deps = defs[n]["direct"]
        require(q["proof"]["allDependencies"] == f"#/declarations/{n}/direct"
                and "/" not in n and "~" not in n
                and q["proof"]["directLocal"] == [d for d in deps["proof"] if symbols[d]["local"]],
                f"Bad dependencies: {n}")
    # Check all five answers, roles, positions and ordering after assembly,
    # including cards first introduced by this release.
    pin("33BCards", enumerate(obj["cards"]), 3609)
    required = {n for n, c in cards.items() if c["questions"]["given"]["requiresOpenType"]}
    require(required == {V2 + k for k in ("uniform_cells", "GateV2.toRefinedSubgrid",
                                        "GateV2.uniform_reconstruction")} | {
                "SeedCore.L6_NonlinearCoupledContinuumGate.gateV2_unique",
                "SeedCore.L7_CanonicalFlow.gate_grid",
                "SeedCore.L6_LocalizationCriterion.moment_separates",
                "SeedCore.L6_LocalizationCriterion.candidate_excludes_standing"},
            "Review open witnesses")


# The emitted document contains public scalars and relative source references
# only. Never serialize the raw diagnostics or the environment of the compiler.
PRIVATE = re.compile(
    r"/(?:Users|home|private/var|Volumes|tmp)/|[A-Za-z]:[\\/]+Users[\\/]|\.t3[\\/]+scratch"
    r"|@(?:[A-Za-z0-9-]+\.)+[A-Za-z]{2,}\b|(?:drive|docs)\.google\.com|googleapis\.com"
    r"|04_Nowa_Architektura|\b(?:fileId|parentId|driveId|webViewLink|access_token)\b"
    r"|(?<![\w-])(?:1|0B)[A-Za-z0-9_-]{24,50}(?![\w-])", re.I)


def serialize(obj):
    check_manifest(obj)
    payload = canonical(obj)
    require(not PRIVATE.search(payload.decode("utf-8")), "Private metadata in manifest")
    data_hash = sha(payload)
    output = canonical(dict(obj, dataSha256=data_hash)) + b"\n"
    return output, data_hash


def write_output(path, data):
    # Guard accidental overwrites of an unrelated file. Replacement of a
    # previous export is atomic and only happens after all checks succeed.
    if path.exists():
        previous = json.loads(path.read_bytes())
        require(isinstance(previous, dict) and previous.get("schema") == "seed.portal/33B.1",
                "Refusing to overwrite an unrelated file")
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as handle:
        temp = Path(handle.name)
        try:
            handle.write(data)
            handle.flush()
            os.fsync(handle.fileno())
            handle.close()
            os.replace(temp, path)
        finally:
            temp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--numerics", required=True, type=Path)
    parser.add_argument("--check", action="store_true", help="compare only, do not write")
    parser.add_argument("--output", type=Path, default=Path("portal_manifest_33B.json"))
    args = parser.parse_args()
    require(args.numerics.is_dir(), "Expected an existing directory of numerical inputs")
    path = args.output
    require(path.suffix == ".json" and not path.is_symlink() and path.parent.is_dir()
            and ".lake" not in path.resolve().parts and path.resolve() != ROOT / "lake-manifest.json"
            and path.resolve().parent != args.numerics.resolve(), "Use a separate JSON destination")
    before = snapshot()
    data = query_lean()
    manifest = build_manifest(data, before, args.numerics)
    require(snapshot() == before, "Sources changed while exporting")
    raw, data_hash = serialize(manifest)
    if args.check:
        require(path.is_file() and path.read_bytes() == raw, "Existing JSON differs or is missing")
    else:
        write_output(path, raw)
    print("Validated 141 modules, 100 direct imports, 4593 declarations, 3347 + 262 cards, "
          "2 v4 open claims, 2 historical records and 30/30 frozen files. Matched 3711 of 33A, 3057 of 32, 2610 of 31B, 1931 of 31A, "
          "1623 of 30C, 1577 of 30B and 1375 of 30A.")
    print("dataSha256", data_hash)
    print("fileSha256", sha(raw))


if __name__ == "__main__":
    try:
        main()
    except (Invalid, OSError, KeyError, IndexError, json.JSONDecodeError) as error:
        sys.exit(f"Export failed: {error}")
