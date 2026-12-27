#!/usr/bin/env python3
"""Read the compiled SEED v5.0 wave 9.6 environment and six frozen protocols, offline.

Python 3.9+ with only the standard library. Run after building the three Lake
targets. --numerics is a flat directory of the 30 unmodified registry files.
Only the requested JSON output persists. No rebuild or network is needed.
Add --check to reproduce and compare an existing JSON without rewriting it.

    python3 scripts/export_seed_portal_manifest.py --numerics DIR --output portal_manifest_9_6.json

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
# Operators can verify the 30A, 30B, 30C, 31A, 31B, 32, 33A and 33B subsets without a second tree or network access.
PINS = {
    "95Data": "6269663e7a30d4ca5d0233e3858d56384f682ba566f4c5ac10a104ea4762e2c3",
    "95FrozenMeta": "d933bcacc28457577a628ae59056fd8c0d728bf1b1befa1654aab617176f00a8",
    "95Manifest": "63ab5a4d6974f6b0aa54976f0c266d71124f15e1f9d08cd181f8a7f75063fb3d",
    "95ProofObjects": "e6c1e623403a9c7ccefa2f2502435f601993e783991e97cad8fde3b225fede1b",
    "96Added": "ad78eae70e9ca3519ac9dd3f029b16450583e7bb1457d835d95cc032c2766e46",
    "96Base": "b252e1579c96adc9817462519fc851590b95aebf237815e1165ab74e18ed98cf",
    "96Cards": "f7a6e55e3293ab1d47babacaed8493c9a4077ffd427ff86e753034cbc33a5c87",
    "96Config": "c5bba490a2629e2a8f5d35aac6047c6f365cbf2767d82d19a2cb2544f4c829d3",
    "96CoreInfo": "5c3ada5260f526980e31ad5cc7e8781bb9d35059229caf81c8e464d38aaa8401",
    "96Declarations": "1d27440b382cadb3f1dfe6f8c15cd3811e0ea9d0dc24b48e5a4ee78b6f86f07e",
    "96Dependencies": "babf4fd7d06c9403cde295724773a6683d76e86a6cc95958d22de6c0f78272ac",
    "96Edges": "90dbadb953342aa7677d8f7d0018ab294936b1911e20b483bf3a5f889bcab176",
    "96Fields": "1b451c086d08fb0b9b6283d822a107bd577e8c88da0289eb8fc125200df823df",
    "96Graph": "41f16729eb2aa37e5636accb392ad568410c0dfa18742d09966dba9ca71a4453",
    "96Modules": "c9c94e5ad83a6a86087e0e34bc55765fd7f6cf176fdddba2e75a910a78456c0c",
    "96Order": "ca1d589d707b5eb046b950071f87e49b99ccd30ae6f74961b6b8dac9f390a9fe",
    "96Owners": "d9f83339221441523deb500372a11b18f71d08a689335b457645be163459a13e",
    "96Priority": "34ab34c166ec9c6c70bc679202f4ba5c5fe190e732abf63f6077320dddf2ba6b",
    "96Public": "4d0e0966ed01f2501643edf89e7612373ca2d017e75c1a79d2e692cba629fd6b",
    "96Ranks": "55bbd0c003990c95faefc793a5815451245893e69eb8436faabaa8fdf4256d68",
    "96Registry": "431c593cb35833cfe6b5687d7d6de27b1090c291e551520ff379d379cadf6ede",
    "96RoleData": "148ac806d2338ba1864151620c56e2f8a0ce0189dbaf4b9b4272d37735610936",
    "96Sources": "8ab7b889e7f8faee8acfba41207625545991477571ea9322a41803275607145b",
    "96Symbols": "0d2b29dde481719961856fb907ef57de431b4f939051e51562c15883ef4a30c0",
    "96Tests": "8cf2b39286f3ba11adf40a3742af6dcefcbf7113215364dd28bfa3e98f94abf3",
    "96TopicData": "59352a54a0a9996a6801be0e70a8ebe19da8f159b442c5da164fdb2f298d901e",
    "96Types": "e2cbb2f6c91caaf654d2597f2937a255f2085a95a531b0d3990260b8b2842227",
    "94Data": "87cab6198e55e39fe742e824c67b91488ee559634c93e2b32767f77298614718",
    "94FrozenMeta": "9540d31880d7f17e74bb86455aee92b307e500980156f4172a36069d19fa7c83",
    "94Manifest": "e5b8abcece75b7819b52d54a51a09ea30d5ecc7faea8247e5efab8be22043ed3",
    "94ProofObjects": "96f1106a2866c5227141c81e2917a778460af76599e69363ea4dc7dfeb4e93fc",
    "95Added": "2a1735dae8706f0b9e14c9419941314528c633f72be1304715cc6e4920d3732d",
    "95Base": "e54a7bafa8ddc4a462e24182193abba011b3ef4afe44ea3ff06590ba7be130c1",
    "95Cards": "78ea65d79f9b426a1938492a814232158abb7c73d66a0c92bd7f743c3d678f39",
    "95Config": "e7115df80bf5aacb815754b5de663ed1728e74a2007a8244eeaea66ea9e00150",
    "95CoreInfo": "da0980bfcca84f7177dd01b414cadbc58c5e15e131afa214f8a0ea0cc3e693aa",
    "95Declarations": "a1245d61e2dad4528628149fcdc62244b0775a6fe3c849f4a52ccd02dd34246c",
    "95Dependencies": "e9e364a41cd4af86df10c614d8e76fc9b8f1d6bed644a559a05d5f1e1c14c440",
    "95Edges": "3e25d35b50569d99f083fd69ab3d24759f62b952f26b642d40ef435b292cd20c",
    "95Fields": "6350c669561533b5f9fb4d1ac3f38ccc6a96cd11dac7df44c137a04b8f9f99be",
    "95Graph": "901463d7704f50a25d5701d019af11d45625ec7ab6849c8a4f324e5190eae071",
    "95Modules": "fa54c8afad83eda0de838ecbe382ed664f06562655c04231819f6029e3da2e3b",
    "95Order": "b5517a482ca04a8dfce41f3406a6fbf7d6eb7bf21e2a99e1e49b1b8df9287d86",
    "95Owners": "34604c0a54fe2ac193b1136578632f180bea9d0c0b0d800c551b8a48486efd3b",
    "95Priority": "37cc834a9d839adfc3a483d1c88cce0487f8d48fedd9569436e870f338011d5e",
    "95Public": "69b4bec050b15731e4f7647b161ebcf5408b23e863020541de4ddc1e3b27210e",
    "95Ranks": "47b082348d82f2216bf00b3934854e8f4c3af1f03aebbd7e85a6890f240cf127",
    "95Registry": "6bac80fdb6357eb7dd660e1e32320ac8956cd8c990f18d361eec9ce38277cb4c",
    "95RoleData": "8d4abac44d1fb01cb0bc0cb49c8e344601357e5dd16c25950db7de60ee394bdf",
    "95Sources": "cbdda7246a9b670d57cb234f1baa27cbbbc2a43b8c9db5932087ab84154fe4f3",
    "95Symbols": "254af903c4eddb5a5f7752ff356d32163939fa6e169766d3d968ded14c12d276",
    "95Tests": "78285498d3b86de65059959ea7781f6c317c210554cca8d1cd6f0628fbc013b5",
    "95TopicData": "64a93c51b17356cd9a0de42a73100efe0d87a252fb9ae6d4fecbc15e90c31c70",
    "95Types": "11f2757755ce682cca30d4625157d3cc6f0194ffdf03819fe5d7f5e32185d46f",
    "93Data": "55cdc556e42eb794436f73b6e9d56c3137151290879c6e366dcf47d2308f88f9",
    "93FrozenMeta": "220947b183d644d144554aae75537efe569cbbc9bbfe9e16c0f1d350da513866",
    "93Manifest": "e0ae8573a746cfee1d45eab3cd12f0536f49db66bbdb834e0507e1ae8034a079",
    "93ProofObjects": "52538ac2e46ea72481e2add284abaa60be15d07261e63d48ac464847d9fde8e5",
    "94Added": "cb84ac4422ad62c7cbaf5e239e52cc20bc802c0fe226d44c0d8785aee2baaa1c",
    "94Base": "ad20498cba9e7ee010fa098faa6f3eee14e421a489c62c17ac50821f13e57230",
    "94Cards": "2c828194989b519c95432f61585666f116aa475f59c5ce004fcc85a049a858af",
    "94Config": "c35a06e60273c91212e844ae72fab3e02aa18f8cf3516d11b658e02d3eb7f391",
    "94CoreInfo": "ef9ea27d86de31eb57f24a4d4cf18d2bad0fac69820f3741b18ade5f99ec2a59",
    "94Declarations": "4d67cab28ec873092d32573d1ffdd98c15b233cbc2eba5c7613f488ab59f782e",
    "94Dependencies": "28d036ed3414fce6e8e65b4de4f9a21401b0cb86670315c04e2684ae23a0d0e9",
    "94Edges": "b1c439e16ed443cce909433e3dba6c56a1fc75e9fe1667bcde0e085ab84dd3e7",
    "94Fields": "06cdc55211b18604ccd3c55397b2db61584b61751f3c1b1f7c79d4418456259e",
    "94Graph": "055c24d8b3726f2f7a46aa2136e3b48250453c668d5ef635409b2f27efa60476",
    "94Modules": "96934cd72bc66b80f1cd3cbbd271b78605072a19d661d47184a34dc4ec2c1450",
    "94Order": "39e0cbbd3464368de59aacbeb68cd8fdb2eb20c38589bd06771295558260dfc3",
    "94Owners": "18fbd0074e5942012f592894ef083ad82bdbda5f6bfa4d5561ab87841ce21160",
    "94Priority": "2f22e63fd9765fb46d949761f4e7ab5037eb7ea659619f68f9cce9e90503b3ea",
    "94Public": "bee33ba995be82d8994e7f8826b25dd490f0530bf0ece5e5bd060d70b585a314",
    "94Ranks": "7f3c0bbc4eec17752d60c6a5a1d4f9c241006191d7463a3a207f783e65de4ecb",
    "94Registry": "4911d2fd78059abd88798707d2d5e4f642fd5e7caa5e055873ed94adcf2679f9",
    "94RoleData": "2dc683845ea6a98fdf904a2b99994f6e1e880bb2399583f1958feaa3c59a6de5",
    "94Sources": "0092c96fefa1ff88286fe1e74b258e9473da22d74ab93a26f18f31521c7ea58e",
    "94Symbols": "e926d402403d75cf2dc9097d0c024b07390f0cf5636e58498dd55b655f9d8e0d",
    "94Tests": "443f6578ce25d6dddf72a78162958a6dce48d489137479093e8c29b78a41a612",
    "94TopicData": "f4b7182683c156b08be46f842808903b85f95ca4f0d08cb3ff46e28c63edcabf",
    "94Types": "82b70ba76fe46e459a5c11247df5ceb6fb7342b261c4003e73b753dc8ed0072f",
    "92Data": "af0317afebe413573216a11c54269fb36d0c49736d891302689cb7daab0c2c92",
    "92FrozenMeta": "9551ba4ebfc4b78bb34c8c8d215cda78c57add0c02d884c20d232a8e639a1daa",
    "92Manifest": "5edf083f63cafeefc86e34f158c0ea6426edbf28ad6e8cdcd6c384b66bf9d751",
    "92ProofObjects": "8d7a0a76eff423a1f36e7a6007f500991fa14a631ce961618348a1ba8f98b579",
    "93Added": "b231eb9adf8ed5b836d9eea72831e5d112db6c6bce0da5a34aee538c00193932",
    "93Base": "97ab0335f2a67b1c8e5232b977815339ef13d7ebb59bac3fc7303539b3379c7a",
    "93Cards": "149eb7aead484fd78c6908d03aca2f65f05b90675c3bcfe9f53de7e1219d180e",
    "93Config": "d03543707af4ccd12a34335bfbc27b6d9c7d40a8499fd95c216aaba4e3091fb3",
    "93CoreInfo": "8a9b811191ad58083b011ed8baac4986097e59a6c135e3528355f9cd753e137d",
    "93Declarations": "6efa108bc7bdd3f758bce5a0cd7f6d9b4d7caa56149b2d8e2aa5aefd9b144552",
    "93Dependencies": "97af1685502783552c4a834d1e03f3b2e8857ae6a6bf7a66d903100f949928c7",
    "93Edges": "96553fb205759372710e9e567e357c1191c24869ffde26481e44961e44cbc8db",
    "93Fields": "de6f00d3e39934794490c1467dba86f6f664ffd6e146d7f2799bff82d384d218",
    "93Graph": "ada0911b107b261d5f4512ad747b1687dd332330dcd2ed64d66c76a8deac54e9",
    "93Modules": "bbee359fc7044b539ed14e398953aac37db2956ae8f954970ce70b26694dae7c",
    "93Order": "8cf0119a1afed2f5d7868152d167deb0fbdd9cb8798d615504808afc24424437",
    "93Owners": "6ef9fc933e1529c3382ba48d59a5ce7344a0968dd412d08a58091bd80afa33cc",
    "93Priority": "e58c35a1df1a58768768420bd4c7df577f42debab4fc4f8b176fd2c30ba5b42d",
    "93Public": "99d8d14c9582da8b932055329a89cd9c23670a61c089f0fb69808cbb1c1bc27c",
    "93Ranks": "6c9f8859f84e1c5a93dfac118c980772e52a07d5d344598053bd4105cd704e8e",
    "93Registry": "61a7961cf55b309ac8cdc6c342677157dd1361ea8ebe621ebd4859a46db04e29",
    "93RoleData": "20c0bb24b6f8fd3b531f115b4c49d8f1223c919b8e32ca806935aa114444dc7c",
    "93Sources": "26b0fd611b224606cbc33241d1c6892d8620ce57ae4d9df39545b21eebc51df5",
    "93Symbols": "3786eb8b8e80b03f37c01e5aa02f434b6c561b1f06bf1e3d6f79dca02719b1ae",
    "93Tests": "1220498f415d43031509f9592cf777ee35046326cfb9891aee5f401509d2c383",
    "93TopicData": "a1bf2d9094f0c390b527a40d40a1865e4df6fd46f1a8075f6a8ac3f2edf2ddd1",
    "93Types": "bf3fefaeade8420daf285bdfd7f1d764f00ec40bdd5aae156e1195a4e0654535",
    "91Data": "df42e82d30c5da31e3c3cc95be6c283e73b0de7f4a81f219be95ffb233682752",
    "91FrozenMeta": "db8209466aed9cb7741842e1a40fe0ac76b54eb8436e4635c1ac8b822cb2c62e",
    "91Manifest": "22b0c353e26256763b2fc1bd9a94a798beccacae6bddddc352af5d766142858f",
    "91ProofObjects": "7b61f56684b7a31d35584b43807583524eaa61ee2f3dcf903031742afa85c0ed",
    "92Added": "c1e1c64a1fe3c6adfbb0a008127f52c200d919e9f8669aae71fa04d50ac502f8",
    "92Base": "97ab0335f2a67b1c8e5232b977815339ef13d7ebb59bac3fc7303539b3379c7a",
    "92Cards": "bebd8f79c0eb9a8a72d16d2b5bdddbcf6edb07fac4f138e947a599b7cf8f6577",
    "92Config": "c629ea53edd7fd0fbc7014924d24d8fcaf523fc440a4bb6d2d3e01ef529b95c1",
    "92CoreInfo": "e5d0d2a77b0a06b8bc3d9099087ed07bf2210c5e606d0fbf0304d87f50a2e6b0",
    "92Declarations": "d231fa451290c0f8db8db8ca9849264d155f86365727c296456a767b06de7475",
    "92Dependencies": "f31edeaa6cc4b5786d5e99b0a6a2ee7b1907fdc4a9c7792c42b46d860c7183c9",
    "92Edges": "f037aae6f55fb5ce860a7229309345f3afb63a33bb656b997afb4326e1b92af4",
    "92Fields": "05800804de957766cb8f21719f33c6e98cb1ccd165071411a3db4a01e1568556",
    "92Graph": "321698ce80c56b9dd0d3380c8bb51b4f4e3b01d6fbd24c3271849ddb087340dd",
    "92Modules": "67aa36bc7bcd173d78139d08c8902bfe28adca90a917964a12db06861235ede7",
    "92Order": "f66ae2b61b2cb6e065b327619fa2dbe553cbdfe5aac056129f0abd658e2c6c82",
    "92Owners": "924aea52c6ad0412a464c35f075b7d8b09c7cb6e99609f658165c3360c84911b",
    "92Priority": "4e1e172b40b302a484e983ca11311c8fa488e50e2fea25790d6e8ec1917ad0c3",
    "92Public": "9cb243c45629eb510ae0d59235a93998ef06c36f322af5bb19573a98bd1e3904",
    "92Ranks": "e54a9d82d842bb5bad2687de6f4a470a2961f91e99c720623e68a48ae12c1cae",
    "92Registry": "2d00255f6416bb64b988ccb54beb6bdf98deed6241bc68c36494e09b448aa6bb",
    "92RoleData": "a7c012efdbb96c96925b6de92b7facb2a01349753e390a8ea5cdd9e1b979bcad",
    "92Sources": "fb13bd37464a5e85b6fc32f5856304e8f22b8ebd3c9a5a775971c82a2ab6780d",
    "92Symbols": "171ca8f385eea8124835320d41324f7562f8199a38accec00325bcb166fe5f56",
    "92Tests": "077931dc389be464e50291e876b1b9f45548d70838453cfa70c0981bfca81047",
    "92TopicData": "544fbfdfe3973e7aa1139f993cb5c0c2907235c225d6d84010ba48903e8c5874",
    "92Types": "6aedcae6748dd15af5cfaaaf7ea832e6703f538d7c5d9f4a39baf5a01a995729",
    "33BData": "7ea61cb131cab275e076f1dc2b8fc79776c3b26236d181f8b2d5c85eb6fd6ff5",
    "33BDeclarationRows": "d75bebd98bd27e8b9964f81af129169ca4c0f2332bde9871d6d7454e1f1bcd6d",
    "33BFrozenMeta": "9b88e2be53092f2d9165d48a58e9138e453244879198ee428b39e923d23af3b1",
    "33BManifest": "c15aff4c83b97b5a4fd2fe78ef31c4d8674a7d634154b809c111937721840853",
    "33BNumerics": "7952941984a264194f0a539c089501c5af90fc73e65111e3dec6d7aba70897b4",
    "33BProofObjects": "df8625be2f6fc72279a72cdbb417a401834e532c0f0f6e02601a3019eff9a07d",
    "91Added": "a1342d1bb280c150296a20ee657f8b00291899ebb6c1be03051ab7bd4461570a",
    "91Base": "e45e245a227b3525c47874e099e349c4914cc80181dd2ef332911e8779a0c530",
    "91Cards": "b1e4ad137a00c7cdac8b365a46d5bbb460bd08bf19c627bec132995c3b1fde19",
    "91Config": "d82b5a5d1231612b5708c21d013ba069906acd54b29bcf2737550052dc9170a6",
    "91CoreInfo": "f0475a255d03c8b036206deb818483c278db159ddd0daa63b4f4abe47fcab8c3",
    "91Declarations": "d1e5f9b2bb6dc20cbf32c5639f1fee2a4d6b54714a1752f1c185616c79256a93",
    "91Dependencies": "309390afdad8c466b80a9322cee435621c216bd72809ff11559ddf27ec63433e",
    "91Edges": "f43a6cf6b601316c9722738aeb9f76c63bb382d380d752d0606c4e855453f757",
    "91Fields": "1aca074d69a57203354bcf3c274fc9efc28146ab839b308480b290ed61d1dc06",
    "91Graph": "0be34a204359bcdd1605d641ef785e0b83024f51edb5a8f0eaa5c21ffbc516b9",
    "91Modules": "3283ef539b5e481c6b267711e60393bf83e247c14346807e54cae432df13fbf9",
    "91Order": "b6edaa0df791fb56da81e1eb3cdd21fb5e65e2118002015bba47a6668cc245c6",
    "91Owners": "308e31e46ce40dcbcb4be62f4aace2092cc479eadc42d9b5a687a22cefa0ce26",
    "91Priority": "892bbee0918bdca039ad77b106c3a77b53ddc2dc343cc78309409eb8435ef05b",
    "91Public": "a8abfdfb72faccc6f7e283bed9a55b9f855b5f6fffc099097f0a8754131e8c18",
    "91Ranks": "6afbfe8d38da12583cbe0c1a7b8dda87a0b01b01baa5f3d9a14ec5da88087ba1",
    "91Registry": "fccf5c9682b065c26af7c5abb18576f48754ee58cd1f9b2adc164e655056cf8c",
    "91RoleData": "703b68a7df53d0dc80119ee45c7a94bfec07ee755b999e60b3ef932f798d6771",
    "91Sources": "facb1d288825cfd925fd2557f26dc630aedfa17145bc8310597ae8e8e09117fe",
    "91Symbols": "c5f8381b3e0182271c5b5999ba4f389e8fedc0821401b4963d860ba2dd661ff3",
    "91Tests": "3ff42492a5df0fc6ef078974ad931fcf4dc62787aea326dce1ba1beba80d90c6",
    "91TopicData": "576730d0d1052f9191035eb0ed229052c383426cb143fe1f2147b39642dc7f96",
    "91Types": "999c8dddf49ecf4f3348cf050460b28db9e85a0e8b7ef0051fd966e0d83247eb",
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


# Production membership is read independently from the aggregate, the replay
# list and the compiled environment. Check all six ordered sets of additions.
WAVE_ALL = tuple(re.findall(r"^import (SeedCore\.V5\.\S+)$",
                           (ROOT / "SeedCoreV2.lean").read_text(encoding="utf-8"), re.M))
WAVE_91, WAVE_92 = WAVE_ALL[:384], WAVE_ALL[384:516]
WAVE_93, WAVE_94 = WAVE_ALL[516:743], WAVE_ALL[743:1616]
WAVE_95, WAVE_96 = WAVE_ALL[1616:1667], WAVE_ALL[1667:]
NEW = frozenset(WAVE_91)
EXTENSION = frozenset(WAVE_92)
GEOMETRY_OPTICS = frozenset(WAVE_93)
UNIFICATION = frozenset(WAVE_94)
LINEAR_LIMIT = frozenset(WAVE_95)
L7_INTEGRATION = frozenset(WAVE_96)
V5 = NEW | EXTENSION | GEOMETRY_OPTICS | UNIFICATION | LINEAR_LIMIT | L7_INTEGRATION
DEGREES = "SeedCore.V5.Monopole.B3FluxBase"
CONTRACT = REG + ".WaveV5_9_0."
WAVE = REG + ".WaveV5_9_1."
COUNT_91 = WAVE + "module_count"
PRIORITY_91 = [CONTRACT + "frontier_preserved", COUNT_91, WAVE + "production_count",
               WAVE + "local_count", WAVE + "test_count", WAVE + "checked_count"]
REPLACED_IN_91 = {
    "SeedCoreV2.lean": "54df574bb2cdb2b3c2832da5df307a252cb553e63a48e600bc90c379e7fa3162",
    "SeedCoreV2PortalIndex.lean": "a3a2a14ed50193d94d5ad8fa4570a7b16bc6414413157760fe8db355bf9a363a",
    "SeedCoreV2Registry.lean": "23ff4655c6aeb740ad7e999a1c91d25cc3cda1b15e998c9d86700128db9ac464",
    "lakefile.toml": "120687029a9ea24f83d13fc782a8dd5556a852658d563322479a4da5b8b5f1c0",
    "scripts/export_seed_portal_manifest.py": "219f2f45acbab1cc3deee3a3a006f6b9b15af130423eeae83880cbf9a4566355",
    "verify_seedcore_v2.sh": "11bd4d3305d249c26434ee787c484d7b25c06a60d217badc143a54f7d52d2ee7",
}
V4 = {"schema": "seed.portal/33B.1", "declarations": 4593, "modules": 141,
            "coreModules": 100, "registry": 3347, "priority": 262, "cards": 3609,
            "compiledTypesSha256": PINS["33BTypes"], "sourceSha256": PINS["33BFrozenMeta"],
            "manifestSha256": PINS["33BManifest"], "dataSha256": PINS["33BData"]}
PROGRAM = {
    "b1": {"architecture": "III · SU(2) × ℝ", "embedding": "Product.quartet", "wave": "9.4"},
    "b2": ["chiral", "scalar"], "b2ModeType": "Product.Mode",
    "b9InCore": False, "b9DetachAtB1": True, "research35AWaves": ["9.5", "9.6"],
    "openGoals": [NONLINEAR, CANDIDATE],
}
SECTORS = {"Rellich": ("B7.1", 15, 72), "Monopole": ("B3", 56, 420), "Green": ("B8.1", 313, 2287)}


STAGE92 = REG + ".WaveV5_9_2."
COUNT_92 = STAGE92 + "module_count"
THRESHOLD = ["SeedCore.V5.FockThreshold." + n for n in ("radial", "sharp_row", "sharp_kernel", "square")]
PRIORITY_92 = THRESHOLD + [STAGE92 + name for name in (
    "frontier_preserved", "module_count", "wave_production_count", "cumulative_v5_count",
    "local_count", "test_count", "checked_count")]
REPLACED_IN_92 = {
    "SeedCoreV2.lean": "5f887f8e250b9b8516a18aab6e630b16fcdd8ef3621442f0dae94a95bb32f121",
    "SeedCoreV2PortalIndex.lean": "64f0364b2e4ff7bca108cb123ac4402741a7d15b799b436c4350d08b074f70bb",
    "SeedCoreV2Registry.lean": "6091491b2763d9f2a492cdba8820b2eefd1d9a1b6266ed18e048b94c8d2ebd42",
    "lakefile.toml": "84af4d46c421198c0bd6552d46cd109064e13c403b2479ddf6b1cd93ec29f891",
    "scripts/export_seed_portal_manifest.py": "6d079af2d66593af2e1d76cdce632c1f040cb88844142e785e0b80f8670866d1",
    "verify_seedcore_v2.sh": "f74f6f3b6fffaa3056a3af0b622b8bf62c26c0a610037d77ad6d905efd836572"
}
INTERFACE91 = {"schema": "seed.portal/v5_9_1.1", "declarations": 7378, "modules": 525,
            "coreModules": 484, "registry": 6126, "priority": 268, "cards": 6394,
            "compiledTypesSha256": PINS["91Types"], "sourceSha256": PINS["91FrozenMeta"],
            "manifestSha256": PINS["91Manifest"], "dataSha256": PINS["91Data"]}
GROUPS92 = {"Hydrogen": ("B6", 34, 352), "Fock": ("B6", 49, 484), "Zeeman": ("B7", 49, 452)}
LIMIT92 = "Wyprowadzenie wodoru i ekranowania 31.b z mikrodynamiki Ziarna pozostaje otwarte."


def metadata92(tests):
    return {"registry": STAGE92 + "entries", "externalTests": tests[11:20],
            "modules": list(WAVE_92), "baseModules": 96, "localEdges": 1805,
            "totalModulesV5": 516, "localModules": 657, "totalTests": 20,
            "blocks": {gate: {"groups": [k for k, v in GROUPS92.items() if v[0] == gate],
                              "modules": sum(v[1] for v in GROUPS92.values() if v[0] == gate),
                              "theorems": sum(v[2] for v in GROUPS92.values() if v[0] == gate)}
                       for gate in ("B6", "B7")}, "hydrogenLimit": LIMIT92, "thresholdCorollaries": THRESHOLD}


def public91(public):
    public = public92(public)
    return {n: v for n, v in public.items() if v["module"] not in EXTENSION and n not in PRIORITY_92}


def graph91(modules):
    modules = graph92(modules)
    old = {m: row for m, row in modules.items() if m not in EXTENSION}
    old[AGG] = dict(old[AGG], imports=modules[AGG]["imports"][:484])
    return old


def check_wave92(data, public, modules):
    """Compare the original compiled prefix and all 9.2 additions in source order."""
    index = data["index"][0]
    names = index["currentModules"]
    require(names == modules[AGG]["imports"] and names[484:] == list(WAVE_92),
            "Wrong production imports for 9.2")
    pin("92Order", enumerate(names), 616)
    ranks = {n: [level, sub] for n, level, sub in index["ranks"]}
    require(len(index["ranks"]) == 657 and ranks == {n: v["order"] for n, v in modules.items()}
            and [r[0] for r in index["ranks"][525:]] == list(WAVE_92),
            "Incorrect cumulative ranks")
    tests = index["externalTests"]
    pin("92Tests", enumerate(tests), 20)
    require(len(set(tests)) == 20 and all(t.startswith("Wave92Tests.") and t not in modules
            for t in tests[11:]), "Unexpected external modules")
    roles = data["role"]
    old_roles = [r for r in roles if r["module"] not in EXTENSION]
    old = public91(public)
    old_topics = [r for r in data["topic"] if r["names"] and r["names"][0] in old]
    require(roles[:len(old_roles)] == old_roles and data["topic"][:len(old_topics)] == old_topics,
            "The 9.1 review must remain a prefix")
    former = dict(index, registry=index["registry"][:6126], currentModules=names[:484],
                  priority=index["priority"][:268], externalTests=tests[:11], ranks=index["ranks"][:525])
    before = dict(data, index=[former], role=old_roles, topic=old_topics)
    proofs, goals, reports, topics = check_wave(before, old, graph91(modules))
    pin("92Registry", enumerate(index["registry"]), 7414)
    pin("92Priority", enumerate(index["priority"]), 279)
    pin("92RoleData", enumerate(roles), 7422)
    additions = data["topic"][len(old_topics):]
    pin("92TopicData", enumerate(additions), 967)
    fresh = unique(roles[len(old_roles):])
    require(len(fresh) == 1288 and list(fresh) == index["registry"][6126:]
            and index["priority"][268:] == PRIORITY_92
            and set(fresh) == {n for n, r in public.items() if r["module"] in EXTENSION}
            and {r["module"] for r in fresh.values()} == EXTENSION
            and all(public[n]["module"] == REG and not public[n]["axioms"] for n in PRIORITY_92[4:]),
            "Incomplete coverage or nontrivial assumptions in a registry check")
    for n, role in fresh.items():
        require(role["module"] == public[n]["module"], f"Wrong owner of {n}")
        if role["role"] == "Bridge":
            require(all(role[s].strip() for s in ("map", "parameters", "boundary")), f"Bad bridge {n}")
        else:
            require(role["role"] == "Sector" and role["model"].strip(), f"Bad sector {n}")
    proofs.update(fresh)
    counts = collections.Counter(r["role"] for r in roles)
    require(counts == {"Bridge": 1392, "Sector": 6022, "OpenClaims": 2, "NumericalEvidence": 6},
            "Unexpected roles after 9.2")
    for topic in additions:
        axes = topic["axes"]
        require(topic["model"].strip() and topic["boundary"].strip() and topic["names"]
                and not topic["goals"] and not topic["reports"] and axes
                and len(set(axes)) == len(axes) and set(axes) <= AXES - {"NumericalEvidence", "OpenGate"}
                and ("UnconditionalCore" not in axes or len(axes) == 1), "Incorrect 9.2 assumption axis")
        for n in topic["names"]:
            require(n in public and n not in topics and (n in fresh or n in PRIORITY_92)
                    and not (OPEN | HISTORY).intersection(public[n]["direct"]["type"]),
                    f"Unexpected proof target or open assumption {n}")
            if n in THRESHOLD or public[n]["module"].startswith(("SeedCore.V5.Hydrogen.", "SeedCore.V5.Fock.")):
                require(topic["boundary"].endswith(LIMIT92), f"Missing physical limit on {n}")
            topics[n] = topic
    require(len(topics) == 7693 and list(topics)[6394:] == list(fresh) + PRIORITY_92,
            "Incomplete or reordered card suffix after 9.1")
    for group, (gate, size, statements) in GROUPS92.items():
        part = {m for m in EXTENSION if m.startswith(f"SeedCore.V5.{group}.")}
        require(len(part) == size and sum(r["module"] in part for r in fresh.values()) == statements,
                f"Wrong population for {gate} in {group}")
    return proofs, goals, reports, topics


STAGE93 = REG + ".WaveV5_9_3."
COUNT_93 = STAGE93 + "module_count"
PRIORITY_93 = [STAGE93 + name for name in (
    "frontier_preserved", "module_count", "wave_production_count", "cumulative_v5_count",
    "local_count", "test_count", "checked_count")]
REPLACED_IN_93 = {
    "SeedCoreV2.lean": "23b722326104e82f40123c4490d35d2058738fb764d09d54e6cebce46eb915b3",
    "SeedCoreV2PortalIndex.lean": "f591a07d389ea06bfa8a63d54feb4310856b628f127d815a558988ee15bb561a",
    "SeedCoreV2Registry.lean": "cdc5eab230c0195b333241a5900b3acccd1e68766586ad9f5eb4762dde2ac90a",
    "lakefile.toml": "04b7a1d05be4ed77a436f5c986a05b8b6f9eb8885ab941a213e3db5438496864",
    "scripts/export_seed_portal_manifest.py": "3dcdda14de9c19c0d90a23d3cf789d87368c3b9341c6ef6cade33498cd9f8c33",
    "verify_seedcore_v2.sh": "326729511016cb98ada67914fee2092d0f9f1634cbbf6c0a2ec53aad88cae72f"
}
INTERFACE92 = {"schema": "seed.portal/v5_9_2.1", "declarations": 8677, "modules": 657,
            "coreModules": 616, "registry": 7414, "priority": 279, "cards": 7693,
            "compiledTypesSha256": PINS["92Types"], "sourceSha256": PINS["92FrozenMeta"],
            "manifestSha256": PINS["92Manifest"], "dataSha256": PINS["92Data"]}
GROUPS93 = {"EYMH": ("B4", 90, 638), "Optics": ("B5", 137, 1331)}
LIMIT93 = "Otwarte pozostaje wyprowadzenie działania Einsteina–Hilberta i grawitacji Einsteina z mikrodynamiki Ziarna."
CFL93 = ("Dla dodatnich wag na kracie Δt²λₘₐₓ = 4 daje blok Jordana przy −1 i mod rosnący liniowo. "
         "Mod wykładniczy istnieje dokładnie dla Δt²λₘₐₓ > 4. Dla wag stałych przy 3Δt² = nₑ nₚ "
         "blok Jordana występuje dokładnie wtedy, gdy wszystkie trzy okresy są parzyste.")


def metadata93(tests):
    return {"registry": STAGE93 + "entries", "externalTests": tests[20:29],
            "modules": list(WAVE_93), "baseModules": 96, "localEdges": 2420,
            "totalModulesV5": 743, "localModules": 884, "totalTests": 29,
            "blocks": {gate: {"groups": [k for k, v in GROUPS93.items() if v[0] == gate],
                              "modules": sum(v[1] for v in GROUPS93.values() if v[0] == gate),
                              "theorems": sum(v[2] for v in GROUPS93.values() if v[0] == gate)}
                       for gate in ("B4", "B5")}, "gravityLimit": LIMIT93, "latticeCFL": CFL93}


def public92(public):
    public = public93(public)
    return {n: v for n, v in public.items() if v["module"] not in GEOMETRY_OPTICS and n not in PRIORITY_93}


def graph92(modules):
    modules = graph93(modules)
    old = {m: row for m, row in modules.items() if m not in GEOMETRY_OPTICS}
    old[AGG] = dict(old[AGG], imports=modules[AGG]["imports"][:616])
    return old


def check_wave93(data, public, modules):
    """Compare the original compiled prefix and all 9.3 additions in source order."""
    index = data["index"][0]
    names = index["currentModules"]
    require(names == modules[AGG]["imports"] and names[616:] == list(WAVE_93),
            "Wrong production imports for 9.3")
    pin("93Order", enumerate(names), 843)
    ranks = {n: [level, sub] for n, level, sub in index["ranks"]}
    require(len(index["ranks"]) == 884 and ranks == {n: v["order"] for n, v in modules.items()}
            and [r[0] for r in index["ranks"][657:]] == list(WAVE_93),
            "Incorrect cumulative ranks")
    tests = index["externalTests"]
    pin("93Tests", enumerate(tests), 29)
    require(len(set(tests)) == 29 and all(t.startswith("Wave93Tests.") and t not in modules
            for t in tests[20:]), "Unexpected external modules")
    roles = data["role"]
    old_roles = [r for r in roles if r["module"] not in GEOMETRY_OPTICS]
    old = public92(public)
    old_topics = [r for r in data["topic"] if r["names"] and r["names"][0] in old]
    require(roles[:len(old_roles)] == old_roles and data["topic"][:len(old_topics)] == old_topics,
            "The 9.2 review must remain a prefix")
    former = dict(index, registry=index["registry"][:7414], currentModules=names[:616],
                  priority=index["priority"][:279], externalTests=tests[:20], ranks=index["ranks"][:657])
    before = dict(data, index=[former], role=old_roles, topic=old_topics)
    proofs, goals, reports, topics = check_wave92(before, old, graph92(modules))
    pin("93Registry", enumerate(index["registry"]), 9383)
    pin("93Priority", enumerate(index["priority"]), 286)
    pin("93RoleData", enumerate(roles), 9391)
    additions = data["topic"][len(old_topics):]
    pin("93TopicData", enumerate(additions), 1659)
    fresh = unique(roles[len(old_roles):])
    require(len(fresh) == 1969 and list(fresh) == index["registry"][7414:]
            and index["priority"][279:] == PRIORITY_93
            and set(fresh) == {n for n, r in public.items() if r["module"] in GEOMETRY_OPTICS}
            and {r["module"] for r in fresh.values()} == GEOMETRY_OPTICS
            and all(public[n]["module"] == REG and not public[n]["axioms"] for n in PRIORITY_93),
            "Incomplete coverage or nontrivial assumptions in a registry check")
    for n, role in fresh.items():
        require(role["module"] == public[n]["module"], f"Wrong owner of {n}")
        if role["role"] == "Bridge":
            require(all(role[s].strip() for s in ("map", "parameters", "boundary")), f"Bad bridge {n}")
        else:
            require(role["role"] == "Sector" and role["model"].strip(), f"Bad sector {n}")
    proofs.update(fresh)
    counts = collections.Counter(r["role"] for r in roles)
    require(counts == {"Bridge": 1810, "Sector": 7573, "OpenClaims": 2, "NumericalEvidence": 6},
            "Unexpected roles after 9.3")
    for topic in additions:
        axes = topic["axes"]
        require(topic["model"].strip() and topic["boundary"].strip() and topic["names"]
                and not topic["goals"] and not topic["reports"] and axes
                and len(set(axes)) == len(axes) and set(axes) <= AXES - {"NumericalEvidence", "OpenGate"}
                and ("UnconditionalCore" not in axes or len(axes) == 1), "Incorrect 9.3 assumption axis")
        for n in topic["names"]:
            require(n in public and n not in topics and (n in fresh or n in PRIORITY_93)
                    and not (OPEN | HISTORY).intersection(public[n]["direct"]["type"]),
                    f"Unexpected proof target or open assumption {n}")
            if public[n]["module"].startswith("SeedCore.V5.EYMH."):
                require(topic["boundary"].endswith(LIMIT93), f"Missing physical limit on {n}")
            if public[n]["module"].startswith("SeedCore.V5.Optics.B5CFL"):
                boundary = topic["boundary"]
                require("Δt²" in boundary and "Jordan" in boundary and "> 4" in boundary, f"Missing CFL regime at {n}")
            topics[n] = topic
    require(len(topics) == 9669 and list(topics)[7693:] == list(fresh) + PRIORITY_93,
            "Incomplete or reordered card suffix after 9.2")
    for group, (gate, size, statements) in GROUPS93.items():
        part = {m for m in GEOMETRY_OPTICS if m.startswith(f"SeedCore.V5.{group}.")}
        require(len(part) == size and sum(r["module"] in part for r in fresh.values()) == statements,
                f"Wrong population for {gate} in {group}")
    return proofs, goals, reports, topics


STAGE94 = REG + ".WaveV5_9_4."
COUNT_94 = STAGE94 + "module_count"
PRIORITY_94 = [STAGE94 + name for name in (
    "frontier_preserved", "module_count", "wave_production_count", "cumulative_v5_count",
    "local_count", "test_count", "checked_count")]
REPLACED_IN_94 = {
    "SeedCoreV2.lean": "c3c3179fb078927c985a77d3f1d663f1ad8dce0bf0b79cfb3d1273ed46e418d7",
    "SeedCoreV2PortalIndex.lean": "25bf9e7a3910cc8f18329b3217f884b757a481325d9f0aac1739b9098cabec7c",
    "SeedCoreV2Registry.lean": "15010203ca4208a3e90cf64eef2eaddaa61f6fb448908d02c9988bebaa56fdca",
    "lakefile.toml": "956b9ab53e8c0f3d28e25439ad34fffa9cce77bcf95ad78692444804c256cae7",
    "scripts/export_seed_portal_manifest.py": "bb55042c0803e6a20bfcd914bd7395e2a114cffc1eb457a41c5bbbbb0b60d61d",
    "verify_seedcore_v2.sh": "06fd2569959b2e88b96a1b7259392ecaaf3a999f3f31b6cdaf7063972f406f5c"
}
INTERFACE93 = {"schema": "seed.portal/v5_9_3.1", "declarations": 10653, "modules": 884,
            "coreModules": 843, "registry": 9383, "priority": 286, "cards": 9669,
            "compiledTypesSha256": PINS["93Types"], "sourceSha256": PINS["93FrozenMeta"],
            "manifestSha256": PINS["93Manifest"], "dataSha256": PINS["93Data"]}
GROUPS94 = {"YangMills": ("B1", 149, 1203), "Yukawa": ("B2", 1, 11),
            "LiePotential": ("B1", 145, 1045), "FaceFlux": ("B1", 48, 364),
            "Unification": ("B1", 68, 435), "Architecture": ("B1", 1, 2),
            "Charge": ("B1", 171, 1042), "Sector": ("B1", 202, 1535),
            "Witness": ("B1", 88, 627)}
DATA94 = {"SeedCore.V5.Sector.JetFiniteData", "SeedCore.V5.Unification.UniFlavour",
          "SeedCore.V5.Witness.PairNData"}
LIMIT94 = "Wynik dla modelu na skończonej kracie nie ustala liczby fizycznych gatunków, lokalizacji w polu monopolu ani granicy ciągłej. Oba cele v4.0 pozostają otwarte."


def metadata94(tests):
    return {"registry": STAGE94 + "entries", "externalTests": tests[29:50],
            "modules": list(WAVE_94), "baseModules": 97, "localEdges": 4995,
            "totalModulesV5": 1616, "localModules": 1757, "totalTests": 50,
            "blocks": {gate: {"groups": [k for k, v in GROUPS94.items() if v[0] == gate],
                              "modules": sum(v[1] for v in GROUPS94.values() if v[0] == gate),
                              "theorems": sum(v[2] for v in GROUPS94.values() if v[0] == gate)}
                       for gate in ("B1", "B2")},
            "architecture": "III · SU(2) × ℝ", "embedding": "Product.quartet",
            "modes": ["chiral", "scalar"], "physicalLimit": LIMIT94, "b9InCore": False}


def public93(public):
    public = public94(public)
    return {n: v for n, v in public.items() if v["module"] not in UNIFICATION and n not in PRIORITY_94}


def graph93(modules):
    modules = graph94(modules)
    old = {m: row for m, row in modules.items() if m not in UNIFICATION}
    old[AGG] = dict(old[AGG], imports=modules[AGG]["imports"][:843])
    return old


def check_wave94(data, public, modules):
    """Compare the original compiled prefix and all 9.4 additions in source order."""
    index = data["index"][0]
    names = index["currentModules"]
    require(names == modules[AGG]["imports"] and names[843:] == list(WAVE_94),
            "Wrong production imports for 9.4")
    pin("94Order", enumerate(names), 1716)
    ranks = {n: [level, sub] for n, level, sub in index["ranks"]}
    require(len(index["ranks"]) == 1757 and ranks == {n: v["order"] for n, v in modules.items()}
            and [r[0] for r in index["ranks"][884:]] == list(WAVE_94),
            "Incorrect cumulative ranks")
    tests = index["externalTests"]
    pin("94Tests", enumerate(tests), 50)
    require(len(set(tests)) == 50 and all(t.startswith("Wave94Tests.") and t not in modules
            for t in tests[29:]), "Unexpected external modules")
    roles = data["role"]
    old_roles = [r for r in roles if r["module"] not in UNIFICATION]
    old = public93(public)
    old_topics = [r for r in data["topic"] if r["names"] and r["names"][0] in old]
    require(roles[:len(old_roles)] == old_roles and data["topic"][:len(old_topics)] == old_topics,
            "The 9.3 review must remain a prefix")
    former = dict(index, registry=index["registry"][:9383], currentModules=names[:843],
                  priority=index["priority"][:286], externalTests=tests[:29], ranks=index["ranks"][:884])
    before = dict(data, index=[former], role=old_roles, topic=old_topics)
    proofs, goals, reports, topics = check_wave93(before, old, graph93(modules))
    pin("94Registry", enumerate(index["registry"]), 15647)
    pin("94Priority", enumerate(index["priority"]), 293)
    pin("94RoleData", enumerate(roles), 15655)
    additions = data["topic"][len(old_topics):]
    pin("94TopicData", enumerate(additions), 5320)
    fresh = unique(roles[len(old_roles):])
    require(len(fresh) == 6264 and list(fresh) == index["registry"][9383:]
            and index["priority"][286:] == PRIORITY_94
            and set(fresh) == {n for n, r in public.items() if r["module"] in UNIFICATION}
            and {r["module"] for r in fresh.values()} == UNIFICATION - DATA94
            and all(public[n]["module"] == REG and not public[n]["axioms"] for n in PRIORITY_94),
            "Incomplete coverage or nontrivial assumptions in a registry check")
    for n, role in fresh.items():
        require(role["module"] == public[n]["module"], f"Wrong owner of {n}")
        if role["role"] == "Bridge":
            require(all(role[s].strip() for s in ("map", "parameters", "boundary")), f"Bad bridge {n}")
        else:
            require(role["role"] == "Sector" and role["model"].strip(), f"Bad sector {n}")
    proofs.update(fresh)
    counts = collections.Counter(r["role"] for r in roles)
    require(counts == {"Bridge": 2468, "Sector": 13179, "OpenClaims": 2, "NumericalEvidence": 6},
            "Unexpected roles after 9.4")
    for topic in additions:
        axes = topic["axes"]
        require(topic["model"].strip() and topic["boundary"].strip() and topic["names"]
                and not topic["goals"] and not topic["reports"] and axes
                and len(set(axes)) == len(axes) and set(axes) <= AXES - {"NumericalEvidence", "OpenGate"}
                and ("UnconditionalCore" not in axes or len(axes) == 1), "Incorrect 9.4 assumption axis")
        for n in topic["names"]:
            require(n in public and n not in topics and (n in fresh or n in PRIORITY_94)
                    and not (OPEN | HISTORY).intersection(public[n]["direct"]["type"]),
                    f"Unexpected proof target or open assumption {n}")
            if n in fresh:
                require(topic["boundary"].endswith(LIMIT94), f"Missing physical limit on {n}")
            topics[n] = topic
    require(len(topics) == 15940 and list(topics)[9669:] == list(fresh) + PRIORITY_94,
            "Incomplete or reordered card suffix after 9.3")
    for group, (gate, size, statements) in GROUPS94.items():
        part = {m for m in UNIFICATION if m.startswith(f"SeedCore.V5.{group}.")}
        require(len(part) == size and sum(r["module"] in part for r in fresh.values()) == statements,
                f"Wrong population for {gate} in {group}")
    return proofs, goals, reports, topics


STAGE95 = REG + ".WaveV5_9_5."
COUNT_95 = STAGE95 + "module_count"
PRIORITY_95 = [STAGE95 + name for name in (
    "frontier_preserved", "module_count", "wave_production_count", "cumulative_v5_count",
    "local_count", "test_count", "checked_count")]
REPLACED_IN_95 = {
    "SeedCoreV2.lean": "4a47a9cb9ac2c96bb8a4d723acbf7ee4c91a13a0a6ea8b6fe1d84bc59dba54db",
    "SeedCoreV2PortalIndex.lean": "706b5e5f6ecbea2c9ba4f7838a33c9af619ae8eef1efa24f2698828252c2c487",
    "SeedCoreV2Registry.lean": "696ab76c11c5998a281deccdda1018d38fd3f19ebdfe6b0528109e120abdd44e",
    "lakefile.toml": "f245be301fb96f0eecc001068936fe8fc0329336ae9972d82f420450849f575a",
    "scripts/export_seed_portal_manifest.py": "594cb1859d64f14a91e0419cca688be5bdb3bcd3a04411cbf4dd0e37e1c8e145",
    "verify_seedcore_v2.sh": "68b0217d3fdf41b7e80b8fdbc9bf15d15f281f786eeb752781fab16fb714ac0e"
}
INTERFACE94 = {"schema": "seed.portal/v5_9_4.1", "declarations": 16924, "modules": 1757,
            "coreModules": 1716, "registry": 15647, "priority": 293, "cards": 15940,
            "compiledTypesSha256": PINS["94Types"], "sourceSha256": PINS["94FrozenMeta"],
            "manifestSha256": PINS["94Manifest"], "dataSha256": PINS["94Data"]}
LIMIT95 = "Zastosowanie B8.2 dotyczy liniowego reżimu q = 0. Nieliniowa granica przy q = 1 (NonlinearCoupledContinuumGate 1) i istnienie fizycznie zlokalizowanego solitonu (Nonempty LocalizationCandidate) pozostają otwarte."


def metadata95(tests):
    return {"registry": STAGE95 + "entries", "externalTests": tests[50:55],
            "modules": list(WAVE_95), "baseModules": 106, "localEdges": 5148,
            "totalModulesV5": 1667, "localModules": 1808, "totalTests": 55,
            "blocks": {"B8.2": {"main": [48, 333], "joint": [2, 93], "probe": [1, 6],
                                "modules": 51, "theorems": 432}},
            "charge": 0, "layer": "L6", "physicalLimit": LIMIT95, "b9InCore": False}


def public94(public):
    public = public95(public)
    return {n: v for n, v in public.items() if v["module"] not in LINEAR_LIMIT and n not in PRIORITY_95}


def graph94(modules):
    modules = graph95(modules)
    old = {m: row for m, row in modules.items() if m not in LINEAR_LIMIT}
    old[AGG] = dict(old[AGG], imports=modules[AGG]["imports"][:1716])
    return old


def check_wave95(data, public, modules):
    """Compare the original compiled prefix and all 9.5 additions in source order."""
    index = data["index"][0]
    names = index["currentModules"]
    require(names == modules[AGG]["imports"] and names[1716:] == list(WAVE_95),
            "Wrong production imports for 9.5")
    pin("95Order", enumerate(names), 1767)
    ranks = {n: [level, sub] for n, level, sub in index["ranks"]}
    require(len(index["ranks"]) == 1808 and ranks == {n: v["order"] for n, v in modules.items()}
            and [r[0] for r in index["ranks"][1757:]] == list(WAVE_95),
            "Incorrect cumulative ranks")
    tests = index["externalTests"]
    pin("95Tests", enumerate(tests), 55)
    require(len(set(tests)) == 55 and all(t.startswith("Wave95Tests.") and t not in modules
            for t in tests[50:]), "Unexpected external modules")
    roles = data["role"]
    old_roles = [r for r in roles if r["module"] not in LINEAR_LIMIT]
    old = public94(public)
    old_topics = [r for r in data["topic"] if r["names"] and r["names"][0] in old]
    require(roles[:len(old_roles)] == old_roles and data["topic"][:len(old_topics)] == old_topics,
            "The 9.4 review must remain a prefix")
    former = dict(index, registry=index["registry"][:15647], currentModules=names[:1716],
                  priority=index["priority"][:293], externalTests=tests[:50], ranks=index["ranks"][:1757])
    before = dict(data, index=[former], role=old_roles, topic=old_topics)
    proofs, goals, reports, topics = check_wave94(before, old, graph94(modules))
    pin("95Registry", enumerate(index["registry"]), 16079)
    pin("95Priority", enumerate(index["priority"]), 300)
    pin("95RoleData", enumerate(roles), 16087)
    additions = data["topic"][len(old_topics):]
    pin("95TopicData", enumerate(additions), 424)
    fresh = unique(roles[len(old_roles):])
    require(len(fresh) == 432 and list(fresh) == index["registry"][15647:]
            and index["priority"][293:] == PRIORITY_95
            and set(fresh) == {n for n, r in public.items() if r["module"] in LINEAR_LIMIT}
            and {r["module"] for r in fresh.values()} == LINEAR_LIMIT
            and all(public[n]["module"] == REG and not public[n]["axioms"] for n in PRIORITY_95),
            "Incomplete coverage or nontrivial assumptions in a registry check")
    for n, role in fresh.items():
        require(role["module"] == public[n]["module"], f"Wrong owner of {n}")
        if role["role"] == "Bridge":
            require(all(role[s].strip() for s in ("map", "parameters", "boundary")), f"Bad bridge {n}")
        else:
            require(role["role"] == "Sector" and role["model"].strip(), f"Bad sector {n}")
    proofs.update(fresh)
    counts = collections.Counter(r["role"] for r in roles)
    require(counts == {"Bridge": 2597, "Sector": 13482, "OpenClaims": 2, "NumericalEvidence": 6},
            "Unexpected roles after 9.5")
    for topic in additions:
        axes = topic["axes"]
        require(topic["model"].strip() and topic["boundary"].strip() and topic["names"]
                and not topic["goals"] and not topic["reports"] and axes
                and len(set(axes)) == len(axes) and set(axes) <= AXES - {"NumericalEvidence", "OpenGate"}
                and ("UnconditionalCore" not in axes or len(axes) == 1), "Incorrect 9.5 assumption axis")
        for n in topic["names"]:
            require(n in public and n not in topics and (n in fresh or n in PRIORITY_95)
                    and not (OPEN | HISTORY).intersection(public[n]["direct"]["type"]),
                    f"Unexpected proof target or open assumption {n}")
            if n in fresh:
                require(topic["boundary"].endswith(LIMIT95), f"Missing physical limit on {n}")
            topics[n] = topic
    require(len(topics) == 16379 and list(topics)[15940:] == list(fresh) + PRIORITY_95,
            "Incomplete or reordered card suffix after 9.4")
    require(all(m.startswith("SeedCore.V5.Green.") for m in LINEAR_LIMIT)
            and all(modules[m]["order"][0] == 6 for m in LINEAR_LIMIT),
            "Wrong L6 assignment")
    return proofs, goals, reports, topics


STAGE96 = REG + ".WaveV5_9_6."
COUNT_96 = STAGE96 + "module_count"
PRIORITY_96 = [STAGE96 + name for name in (
    "frontier_preserved", "module_count", "wave_production_count", "cumulative_v5_count",
    "local_count", "test_count", "checked_count")]
REPLACED_IN_96 = {
    "SeedCoreV2.lean": "99fc4d70edf7cc026172e7ba1d690f551736fe1f54b4d22f2fd864fda9917c97",
    "SeedCoreV2PortalIndex.lean": "1af86b5ae2fc19089c9af01ab4a6a4d6a55a1f670f0826f7a96b15bc9b998a65",
    "SeedCoreV2Registry.lean": "2be131b93c20b42872ecc18224e4be94b8b97edcbc10568c3a0aaa6d9877fa28",
    "lakefile.toml": "e18abfc8a417aae5376e87bae650630940e06dbc5c59db9c0bc7a97ecf6f925c",
    "scripts/export_seed_portal_manifest.py": "741ede2b643d1a0de74f23764d8ff0a871f639f50b1b7760f479d108200e7772",
    "verify_seedcore_v2.sh": "16fef6477a63db2cf39f3ab15037fc0597cdd9397f9dbf8084de5994cc8e4db1"
}
PREVIOUS = {"schema": "seed.portal/v5_9_5.1", "declarations": 17363, "modules": 1808,
            "coreModules": 1767, "registry": 16079, "priority": 300, "cards": 16379,
            "compiledTypesSha256": PINS["95Types"], "sourceSha256": PINS["95FrozenMeta"],
            "manifestSha256": PINS["95Manifest"], "dataSha256": PINS["95Data"]}
LIMIT96 = "Otwarte pozostają NonlinearCoupledContinuumGate 1, Nonempty LocalizationCandidate oraz wyprowadzenie z mikrodynamiki Ziarna grawitacji Einsteina, wodoru i ekranowania 31.b. B9 pozostaje poza wydaniem."


def metadata96(tests):
    return {"registry": STAGE96 + "entries", "externalTests": tests[55:],
            "modules": list(WAVE_96), "baseModules": 107, "architectureBase": 137,
            "localEdges": 5344, "totalModulesV5": 1709, "localModules": 1850, "totalTests": 60,
            "blocks": {"B1": {"modules": 41, "theorems": 125},
                       "UnifiedArchitectureV5": {"modules": 1, "theorems": 1}},
            "coverage": {"module": "Wave96Tests.Coverage", "imports": 68,
                         "reachable": 1909, "graphEdges": 6080, "theorems": 6},
            "layer": "L7", "physicalLimit": LIMIT96, "b9InCore": False}


def public95(public):
    return {n: v for n, v in public.items() if v["module"] not in L7_INTEGRATION and n not in PRIORITY_96}


def graph95(modules):
    old = {m: row for m, row in modules.items() if m not in L7_INTEGRATION}
    old[AGG] = dict(old[AGG], imports=modules[AGG]["imports"][:1767])
    return old


def check_wave96(data, public, modules):
    """Compare the original compiled prefix and all 9.6 additions in source order."""
    index = data["index"][0]
    names = index["currentModules"]
    require(names == modules[AGG]["imports"] and names[1767:] == list(WAVE_96),
            "Wrong production imports for 9.6")
    pin("96Order", enumerate(names), 1809)
    ranks = {n: [level, sub] for n, level, sub in index["ranks"]}
    require(len(index["ranks"]) == 1850 and ranks == {n: v["order"] for n, v in modules.items()}
            and [r[0] for r in index["ranks"][1808:]] == list(WAVE_96),
            "Incorrect cumulative ranks")
    tests = index["externalTests"]
    pin("96Tests", enumerate(tests), 60)
    require(len(set(tests)) == 60 and all(t.startswith("Wave96Tests.") and t not in modules
            for t in tests[55:]), "Unexpected external modules")
    roles = data["role"]
    old_roles = [r for r in roles if r["module"] not in L7_INTEGRATION]
    old = public95(public)
    old_topics = [r for r in data["topic"] if r["names"] and r["names"][0] in old]
    require(roles[:len(old_roles)] == old_roles and data["topic"][:len(old_topics)] == old_topics,
            "The 9.5 review must remain a prefix")
    former = dict(index, registry=index["registry"][:16079], currentModules=names[:1767],
                  priority=index["priority"][:300], externalTests=tests[:55], ranks=index["ranks"][:1808])
    before = dict(data, index=[former], role=old_roles, topic=old_topics)
    proofs, goals, reports, topics = check_wave95(before, old, graph95(modules))
    pin("96Registry", enumerate(index["registry"]), 16205)
    pin("96Priority", enumerate(index["priority"]), 307)
    pin("96RoleData", enumerate(roles), 16213)
    additions = data["topic"][len(old_topics):]
    pin("96TopicData", enumerate(additions), 133)
    fresh = unique(roles[len(old_roles):])
    require(len(fresh) == 126 and list(fresh) == index["registry"][16079:]
            and index["priority"][300:] == PRIORITY_96
            and set(fresh) == {n for n, r in public.items() if r["module"] in L7_INTEGRATION}
            and {r["module"] for r in fresh.values()} == L7_INTEGRATION
            and all(public[n]["module"] == REG and not public[n]["axioms"] for n in PRIORITY_96),
            "Incomplete coverage or nontrivial assumptions in a registry check")
    for n, role in fresh.items():
        require(role["module"] == public[n]["module"], f"Wrong owner of {n}")
        if role["role"] == "Bridge":
            require(all(role[s].strip() for s in ("map", "parameters", "boundary")), f"Bad bridge {n}")
        else:
            require(role["role"] == "Sector" and role["model"].strip(), f"Bad sector {n}")
    proofs.update(fresh)
    counts = collections.Counter(r["role"] for r in roles)
    require(counts == {"Bridge": 2683, "Sector": 13522, "OpenClaims": 2, "NumericalEvidence": 6},
            "Unexpected roles after 9.6")
    for topic in additions:
        axes = topic["axes"]
        require(topic["model"].strip() and topic["boundary"].strip() and topic["names"]
                and not topic["goals"] and not topic["reports"] and axes
                and len(set(axes)) == len(axes) and set(axes) <= AXES - {"NumericalEvidence", "OpenGate"}
                and ("UnconditionalCore" not in axes or len(axes) == 1), "Incorrect 9.6 assumption axis")
        for n in topic["names"]:
            require(n in public and n not in topics and (n in fresh or n in PRIORITY_96)
                    and not (OPEN | HISTORY).intersection(public[n]["direct"]["type"]),
                    f"Unexpected proof target or open assumption {n}")
            if n in fresh:
                require(topic["boundary"].endswith(LIMIT96), f"Missing physical limit on {n}")
            topics[n] = topic
    require(len(topics) == 16512 and list(topics)[16379:] == list(fresh) + PRIORITY_96,
            "Incomplete or reordered card suffix after 9.5")
    require(WAVE_96[-1] == "SeedCore.V5.UnifiedArchitectureV5"
            and all(modules[m]["order"][0] == 7 for m in L7_INTEGRATION),
            "Wrong L7 assignment")
    return proofs, goals, reports, topics


def legacy_public(public):
    return {n: v for n, v in public91(public).items() if v["module"] not in NEW and n not in PRIORITY_91}


def objects():
    # A successful --no-build alone does not authenticate cached Lean objects.
    root = ROOT / ".lake/build/lib/lean"
    old, older, inherited, previous, lower, linear, local = {}, {}, {}, {}, {}, {}, {}
    for f in (ROOT / "verify_seedcore_v2.sh").read_text(encoding="utf-8").split(
            "modules=(\n", 1)[1].split("\n)", 1)[0].split():
        name = f.replace(".", "/") + ".olean"
        p = root / name
        require(p.is_file() and p.resolve() == p, f"Missing or linked object for {f}")
        local[name] = sha(p.read_bytes())
        if f not in L7_INTEGRATION and f not in ROOTS:
            linear[name] = local[name]
        if f not in L7_INTEGRATION and f not in LINEAR_LIMIT and f not in ROOTS:
            lower[name] = local[name]
        if f in NEW | EXTENSION | GEOMETRY_OPTICS or (f not in V5 and f not in ROOTS):
            previous[name] = local[name]
        if f in NEW | EXTENSION or (f not in V5 and f not in ROOTS):
            inherited[name] = local[name]
        if f in NEW or (f not in V5 and f not in ROOTS):
            older[name] = local[name]
        if f not in V5 and f not in ROOTS:
            old[name] = local[name]
    require(len(old) == 138 and sha(canonical(old)) == PINS["33BProofObjects"],
            "Unexpected v4 proof objects")
    require(len(older) == 522 and sha(canonical(older)) == PINS["91ProofObjects"],
            "Unexpected object in a proof module from 9.1")
    require(len(inherited) == 654 and sha(canonical(inherited)) == PINS["92ProofObjects"],
            "Unexpected object in a proof module from 9.2")
    require(len(previous) == 881 and sha(canonical(previous)) == PINS["93ProofObjects"],
            "Unexpected object in a proof module from 9.3")
    require(len(lower) == 1754 and sha(canonical(lower)) == PINS["94ProofObjects"],
            "Unexpected object in a proof module from 9.4")
    require(len(linear) == 1805 and sha(canonical(linear)) == PINS["95ProofObjects"],
            "Unexpected object in a proof module from 9.5")
    require(len(local) == 1850 and set(local) == {str(p.relative_to(root)) for p in root.rglob("*.olean")},
            "Expected 1850 production objects")
    return local


def check_wave(data, public, modules):
    """Run all prior audits on the exact historical prefix before extending it."""
    index = data["index"][0]
    names = index["currentModules"]
    require(names == modules[AGG]["imports"] and names[100:] == list(WAVE_91),
            "Wrong production imports")
    pin("91Order", enumerate(names), 484)
    require(index["program"] == PROGRAM, "Unexpected program decisions or open problems")
    ranks = {n: [level, sub] for n, level, sub in index["ranks"]}
    require(len(index["ranks"]) == 525 and ranks == {n: v["order"] for n, v in modules.items()},
            "Rank table differs from the computed graph")
    tests = index["externalTests"]
    pin("91Tests", enumerate(tests), 11)
    require(all(t.startswith("Wave91Tests.") and t not in modules for t in tests),
            "Tests must remain external")
    roles = data["role"]
    old_roles = [r for r in roles if r["module"] not in NEW]
    old_topics = [r for r in data["topic"] if r["names"] and r["names"][0] not in PRIORITY_91
                  and public[r["names"][0]]["module"] not in NEW]
    require(roles[:len(old_roles)] == old_roles and data["topic"][:len(old_topics)] == old_topics,
            "The review history must be a prefix")
    former = dict(index, registry=index["registry"][:3347], currentModules=names[:100],
                  priority=index["priority"][:262])
    before = dict(data, index=[former], role=old_roles, topic=old_topics)
    core = {m: row for m, row in modules.items() if m not in NEW}
    core[AGG] = dict(core[AGG], imports=names[:100])
    proofs, goals, reports, topics = check_index(before, legacy_public(public), core)
    pin("91Registry", enumerate(index["registry"]), 6126)
    pin("91Priority", enumerate(index["priority"]), 268)
    pin("91RoleData", enumerate(roles), 6134)
    pin("91TopicData", enumerate(data["topic"][len(old_topics):]), 1177)
    fresh = unique(roles[len(old_roles):])
    require(len(fresh) == 2779 and list(fresh) == index["registry"][3347:]
            and index["priority"][262:] == PRIORITY_91
            and set(fresh) == {n for n, r in public.items() if r["module"] in NEW}
            and {r["module"] for r in fresh.values()} == NEW - {DEGREES},
            "Incomplete production coverage")
    for n, role in fresh.items():
        require(role["module"] == public[n]["module"], f"Incorrect owner of {n}")
        if role["role"] == "Bridge":
            require(all(role[s].strip() for s in ("map", "parameters", "boundary")), f"Bad bridge {n}")
        else:
            require(role["role"] == "Sector" and role["model"].strip(), f"Bad sector {n}")
    proofs.update(fresh)
    counts = collections.Counter(r["role"] for r in roles)
    require(counts == {"Bridge": 1128, "Sector": 4998, "OpenClaims": 2, "NumericalEvidence": 6},
            "Bad role counts after 9.1")
    for topic in data["topic"][len(old_topics):]:
        axes = topic["axes"]
        require(topic["model"].strip() and topic["boundary"].strip() and topic["names"]
                and not topic["goals"] and not topic["reports"] and axes
                and len(set(axes)) == len(axes) and set(axes) <= AXES - {"NumericalEvidence", "OpenGate"}
                and ("UnconditionalCore" not in axes or len(axes) == 1), "Incorrect 9.1 assumption axis")
        for n in topic["names"]:
            require(n in public and n not in topics and (n in fresh or n in PRIORITY_91)
                    and not (OPEN | HISTORY).intersection(public[n]["direct"]["type"]),
                    f"Unexpected proof target or open assumption {n}")
            topics[n] = topic
    require(len(topics) == 6394 and list(topics)[3609:] == list(fresh) + PRIORITY_91,
            "Incomplete or reordered card suffix")
    for group, (gate, size, statements) in SECTORS.items():
        part = {m for m in NEW if m.startswith(f"SeedCore.V5.{group}.")}
        require(len(part) == size and sum(r["module"] in part for r in fresh.values()) == statements,
                f"Wrong population for {gate}")
    return proofs, goals, reports, topics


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
            f"Wrong set of {key} for 9.6 (expected {count})")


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
set_option pp.maxSteps 2000000
set_option format.width 200
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def sendRecord (out : IO.FS.Handle) (tag : String) (fields : List (String × Json)) : IO Unit :=
  out.putStrLn (Json.compress (Json.mkObj (("tag", toJson tag) :: fields)))

private def showExpr (e : Expr) : MetaM String := do
  -- Some dependent arguments (Fin bounds, edge membership) are proofs.
  -- Reprint only when the default printer actually hid a subexpression.
  let s := (← Lean.Meta.ppExpr e).pretty
  if s.contains "⋯" then
    let detailed ← withOptions (fun o => o.setBool `pp.proofs true) do
      pure (← Lean.Meta.ppExpr e).pretty
    if !detailed.contains "⋯" then return detailed
    withOptions (fun o => ((o.setBool `pp.proofs true).setBool `pp.deepTerms true).set `pp.maxSteps (8000000 : Nat)) do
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
  let some path ← IO.getEnv "SEED_PORTAL_QUERY_PATH" | throwError "Missing query destination"
  let out ← IO.FS.Handle.mk path .write
  let send := sendRecord out
  let env ← getEnv
  let names := env.header.moduleNames
  let selected := NameSet.ofList allProofNames96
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
          if selected.contains n then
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
  for e in SeedCoreV2Registry.WaveV5_9_6.entries do
    for role in e.roles do
      send "role" (("module", toJson e.sourceModule.toString) :: roleFields role)
  for t in allTopics96 do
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
  let program := Json.mkObj [
    ("b1", Json.mkObj [
      ("architecture", toJson SeedCoreV2Registry.WaveV5_9_0.b1Architecture),
      ("embedding", toJson SeedCoreV2Registry.WaveV5_9_0.b1Embedding),
      ("wave", toJson SeedCoreV2Registry.WaveV5_9_0.b1Wave)]),
    ("b2", toJson SeedCoreV2Registry.WaveV5_9_0.b2Modes),
    ("b2ModeType", toJson SeedCoreV2Registry.WaveV5_9_0.b2ModeType),
    ("b9DetachAtB1", toJson SeedCoreV2Registry.WaveV5_9_0.b9DetachAtB1),
    ("b9InCore", toJson SeedCoreV2Registry.WaveV5_9_0.b9InCore),
    ("research35AWaves", toJson SeedCoreV2Registry.WaveV5_9_0.research35AWaves),
    ("openGoals", toJson (SeedCoreV2Registry.WaveV5_9_0.openGoals.map fun g => g.source.toString))]
  let ranks := SeedCoreV2Registry.WaveV5_9_6.ranks.map fun (m, level, height) =>
    Json.arr #[toJson m.toString, toJson level, toJson height]
  send "index" [("program", program), ("ranks", toJson ranks),
    ("externalTests", toJson (SeedCoreV2Registry.WaveV5_9_6.externalTests.map toString)),
    ("baseModules", toJson (base.map (fun e => e.sourceModule.toString))),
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
    ("currentModules", toJson (SeedCoreV2Registry.WaveV5_9_6.entries.map (fun e => e.sourceModule.toString))),
    ("baseRegistry", toJson (baseRoles.map toString)),
    ("priority", toJson (allPriorities96.map toString)),
    ("registry", toJson (allRegistryProofs96.map toString)),
    ("moved", toJson (movedFromV24.1.toString, movedFromV24.2.toString)),
    ("leanVersion", toJson Lean.versionString)]
  out.flush
"""


def lake(*args, stdin="", query_path=None):
    # Do not let an inherited search path shadow this project's artifacts.
    env = {k: v for k, v in os.environ.items()
           if k not in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTIONS")}
    env.pop("SEED_PORTAL_QUERY_PATH", None)
    if query_path is not None:
        env["SEED_PORTAL_QUERY_PATH"] = str(query_path)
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
    pin("96Modules", names, 1850)
    pin("95Modules", names[:1808], 1808)
    pin("94Modules", names[:1757], 1757)
    pin("93Modules", names[:884], 884)
    pin("92Modules", names[:657], 657)
    pin("91Modules", names[:525], 525)
    pin("modules", names[:141], 141)
    require(names[141:] == list(WAVE_ALL) and len(NEW) == 384 and len(EXTENSION) == 132
            and len(GEOMETRY_OPTICS) == 227 and len(UNIFICATION) == 873
            and len(LINEAR_LIMIT) == 51 and len(L7_INTEGRATION) == 42 and len(V5) == 1709,
            "Different wave inventories")
    paths = [source_name(m) for m in names]
    paths.extend(["lakefile.toml", "lake-manifest.json", "lean-toolchain",
                  "verify_seedcore_v2.sh", "scripts/export_seed_portal_manifest.py"])
    require(all((ROOT / f).is_file() and not (ROOT / f).is_symlink()
                and (ROOT / f).resolve() == ROOT / f for f in paths), "Missing or linked source")
    sums = {f: sha((ROOT / f).read_bytes()) for f in paths}
    pin("96Sources", ([source_name(m), sums[source_name(m)]] for m in names), 1850)
    pin("96Config", ([f, h] for f, h in sums.items() if not f.endswith((".lean", ".py"))), 4)
    latest96 = sums
    new_files = {source_name(m) for m in L7_INTEGRATION}
    sums = {f: v for f, v in latest96.items() if f not in new_files}
    sums.update(REPLACED_IN_96)
    require(len(latest96) == 1855 and len(sums) == 1813 and sha(canonical(sums)) == PINS["95FrozenMeta"],
            "Changed 9.5 source inventory")
    names = names[:1808]
    pin("95Sources", ([source_name(m), sums[source_name(m)]] for m in names), 1808)
    pin("95Config", ([f, h] for f, h in sums.items() if not f.endswith((".lean", ".py"))), 4)
    latest95 = sums
    new_files = {source_name(m) for m in LINEAR_LIMIT}
    sums = {f: v for f, v in latest95.items() if f not in new_files}
    sums.update(REPLACED_IN_95)
    require(len(latest95) == 1813 and len(sums) == 1762 and sha(canonical(sums)) == PINS["94FrozenMeta"],
            "Changed 9.4 source inventory")
    names = names[:1757]
    pin("94Sources", ([source_name(m), sums[source_name(m)]] for m in names), 1757)
    pin("94Config", ([f, h] for f, h in sums.items() if not f.endswith((".lean", ".py"))), 4)
    present = sums
    new_files = {source_name(m) for m in UNIFICATION}
    sums = {f: v for f, v in present.items() if f not in new_files}
    sums.update(REPLACED_IN_94)
    require(len(present) == 1762 and len(sums) == 889 and sha(canonical(sums)) == PINS["93FrozenMeta"],
            "Changed 9.3 source inventory")
    names = names[:884]
    pin("93Sources", ([source_name(m), sums[source_name(m)]] for m in names), 884)
    pin("93Config", ([f, h] for f, h in sums.items() if not f.endswith((".lean", ".py"))), 4)
    latest = sums
    current = {f: v for f, v in latest.items() if f not in {source_name(m) for m in GEOMETRY_OPTICS}}
    current.update(REPLACED_IN_93)
    require(len(latest) == 889 and len(current) == 662 and sha(canonical(current)) == PINS["92FrozenMeta"],
            "Changed 9.2 source inventory")
    names = names[:657]
    pin("92Sources", ([source_name(m), current[source_name(m)]] for m in names), 657)
    pin("92Config", ([f, h] for f, h in current.items() if not f.endswith((".lean", ".py"))), 4)
    appended = {source_name(m) for m in EXTENSION}
    full = {k: v for k, v in current.items() if k not in appended}
    full.update(REPLACED_IN_92)
    require(len(current) == 662 and len(full) == 530 and sha(canonical(full)) == PINS["91FrozenMeta"],
            "Changed 9.1 source inventory")
    names = names[:525]
    pin("91Sources", ([source_name(m), full[source_name(m)]] for m in names), 525)
    pin("91Config", ([f, h] for f, h in full.items() if not f.endswith((".lean", ".py"))), 4)
    names = names[:141]
    sums = {f: v for f, v in full.items() if f not in {source_name(m) for m in NEW}}
    sums.update(REPLACED_IN_91)
    require(len(sums) == 146 and sha(canonical(sums)) == PINS["33BFrozenMeta"],
            "Changed 33B source inventory")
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
    return latest96


def query_lean():
    before = objects()
    lake("--no-build", "--wfail", "build", *ROOTS)
    result = collections.defaultdict(list)
    # Lean writes an isolated JSON Lines file. Keep the diagnostics separate.
    # The temporary directory is removed even if a record is malformed.
    with tempfile.TemporaryDirectory(prefix="seed-query-96-") as directory:
        query_path = Path(directory).resolve() / "data.jsonl"
        text = lake("env", "lean", "-j1", "-DwarningAsError=true", "--stdin",
                    stdin=LEAN_QUERY, query_path=query_path)
        require(not text.strip(), "Unexpected messages in Lean output")
        require(objects() == before, "Objects changed during export")
        require(query_path.is_file() and not query_path.is_symlink(), "Missing or linked query output")
        with query_path.open(encoding="utf-8") as stream:
            for line in stream:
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
    current = unique(loaded, "module")
    pin("96Modules", current, 1850)
    pin("96Graph", ([n, row["imports"]] for n, row in current.items()), 1850)
    linear = graph95(current)
    pin("95Modules", linear, 1808)
    pin("95Graph", ([n, row["imports"]] for n, row in linear.items()), 1808)
    lower = graph94(current)
    pin("94Modules", lower, 1757)
    pin("94Graph", ([n, row["imports"]] for n, row in lower.items()), 1757)
    previous = graph93(current)
    pin("93Modules", previous, 884)
    pin("93Graph", ([n, row["imports"]] for n, row in previous.items()), 884)
    prior = graph92(current)
    pin("92Modules", prior, 657)
    pin("92Graph", ([n, row["imports"]] for n, row in prior.items()), 657)
    raw = graph91(current)
    pin("91Modules", raw, 525)
    pin("91Graph", ([n, row["imports"]] for n, row in raw.items()), 525)
    raw = {n: row for n, row in raw.items() if n not in NEW}
    pin("modules", raw, 141)
    pin("33AModules", set(raw) - set(WAVE_33B), 127)
    pin("32Modules", set(raw) - set(WAVE_33A + WAVE_33B), 115)
    pin("31BModules", set(raw) - set(WAVE_32 + WAVE_33A + WAVE_33B), 107)
    pin("31AModules", set(raw) - set(WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B), 102)
    pin("30CModules", set(raw) - set(WAVE_31A + WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B), 97)
    pin("30BModules", set(raw) - set(WAVE_C + WAVE_31A + WAVE_31B + WAVE_32 + WAVE_33A + WAVE_33B), 96)
    pin("30AModules", set(raw) - set(ADDITIONS), 92)
    raw = current
    require(raw[INDEX]["imports"] == [AGG, REG] and raw[REG]["imports"] == [AGG, "Lean"],
            "Unexpected top-level imports")
    deps = {}
    for m, info in raw.items():
        imports = info["imports"]
        # The 9.6 sources use one plain import per line. Cross-check with .olean.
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
    require(len(deps[AGG]) == len(raw[AGG]["imports"]) == 1809
            and deps[AGG][100:] == list(WAVE_ALL), "Expected 1809 direct modules")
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
        elif m in L7_INTEGRATION:
            layer, level = "L7", 7
        elif m in LINEAR_LIMIT:
            layer, level = "L6", 6
        elif m in V5:
            layer, level = "L5", 5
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
    require(reachable[INDEX] == set(raw) and sum(map(len, deps.values())) == 5344,
            "Changed production closure or edge count")
    base = set().union(*(reachable[m] for m in NEW)) - NEW
    pin("91Base", base, 60)
    ordinary = V5 - {WAVE_96[-1]}
    common_base = set().union(*(reachable[m] for m in ordinary)) - V5
    pin("96Base", common_base, 107)
    through95 = V5 - L7_INTEGRATION
    base = set().union(*(reachable[m] for m in through95)) - through95
    pin("95Base", base, 106)
    require(common_base - base == {"SeedCore.L7_OneFlowTrajectory"}
            and all(ranks[n][0] <= 7 for m in V5 for n in reachable[m])
            and all(not L7_INTEGRATION.intersection(reachable[m]) for m in through95)
            and (len(reachable[WAVE_96[-1]]), len(reachable[WAVE_96[-1]] - V5)) == (1846, 137)
            and len(deps[WAVE_96[-1]]) == 9 and ranks[WAVE_96[-1]] == (7, 20)
            and min(ranks[m] for m in L7_INTEGRATION) == (7, 1)
            and max(ranks[m] for m in WAVE_96[:-1]) == (7, 19)
            and sum(len(deps[m]) for m in WAVE_96) == 154
            and all(WAVE_96.index(d) < WAVE_96.index(m)
                    for m in WAVE_96 for d in deps[m] if d in L7_INTEGRATION),
            "Wrong L7 ranks, compatibility access or order")
    lower_set = through95 - LINEAR_LIMIT
    old_base = set().union(*(reachable[m] for m in lower_set)) - lower_set
    pin("94Base", old_base, 97)
    require(all(ranks[d][0] <= 5 for d in old_base)
            and all(not LINEAR_LIMIT.intersection(reachable[m]) for m in lower_set),
            "An earlier proof relies on L6")
    require({(m, d) for m in LINEAR_LIMIT for d in deps[m] if d.startswith("SeedCore.L6_")} == {
                ("SeedCore.V5.Green.B8Physical", "SeedCore.L6_LinearContinuum"),
                ("SeedCore.V5.Green.B8Physical", "SeedCore.L6_LinearGauss"),
                ("SeedCore.V5.Green.B8Reference", "SeedCore.L6_LocalConsistency"),
                ("SeedCore.V5.Green.B8Reference", "SeedCore.L6_VariantB"),
                ("SeedCore.V5.Green.B8Transport", "SeedCore.L6_VariantB")}
            and sum(len(deps[m]) for m in LINEAR_LIMIT) == 102
            and min(ranks[m] for m in LINEAR_LIMIT) == (6, 5)
            and max(ranks[m] for m in LINEAR_LIMIT) == (6, 27)
            and all(WAVE_95.index(d) < WAVE_95.index(m)
                    for m in LINEAR_LIMIT for d in deps[m] if d in LINEAR_LIMIT)
            and not any(set(deps[m]) & (lower_set - NEW) for m in LINEAR_LIMIT),
            "Unexpected linear interface or rank")
    previous_set = lower_set - UNIFICATION
    pin("93Base", set().union(*(reachable[m] for m in previous_set)) - previous_set, 96)
    require(all(not UNIFICATION.intersection(reachable[m]) for m in previous_set),
            "An earlier proof relies on wave 9.4")
    cross = [(m, d) for m in UNIFICATION for d in deps[m] if d in previous_set]
    require(cross == [("SeedCore.V5.LiePotential.BchAExp", "SeedCore.V5.Hydrogen.B6CoverExp")]
            and ranks["SeedCore.V5.Charge.UniRepresentation"] == (5, 53)
            and max(ranks[m][1] for m in UNIFICATION) == 53
            and not any(".B1Haar" in m for m in raw), "Wrong dependency across waves or excluded module")
    pin("92Base", set().union(*(reachable[m] for m in NEW | EXTENSION)) - NEW - EXTENSION, 96)
    require(all(not GEOMETRY_OPTICS.intersection(reachable[m]) for m in NEW | EXTENSION),
            "An earlier proof relies on wave 9.3")
    require(all(not EXTENSION.intersection(reachable[m]) for m in NEW), "9.1 reaches 9.2")
    require(all(ranks[d][0] <= 6 for d in base) and all(ranks[m][0] == 5 for m in lower_set)
            and all(not V5.intersection(reachable[m]) for m in raw if m not in V5 and m not in ROOTS),
            "Higher-layer dependency, or change in a v4 proof module")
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
            and reachable[v4].intersection(deps[AGG]) == set(deps[AGG][:100]) - {legacy}
            and len(set(deps[AGG][:100]) - {legacy}) == 99 and legacy not in reachable[v4],
            "Incorrect L7 v4 architecture coverage")
    require(all(ranks[m][0] == (6 if k < 8 else 7)
                and not reachable[m].intersection(ROOTS + (legacy,))
                for k, m in enumerate(WAVE_33B)), "Unexpected 33B layer or dependency")
    # Compare the v4 subgraph in order, preserving all earlier imports.
    raw = {m: row for m, row in raw.items() if m not in V5}
    raw[AGG] = dict(raw[AGG], imports=raw[AGG]["imports"][:100])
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

    typed_pins("96", public, 17496)
    public = public95(public)
    typed_pins("95", public, 17363)
    require(sha(canonical(public)) == PINS["95Declarations"], "Changed 9.5 catalogue")
    public = public94(public)
    typed_pins("94", public, 16924)
    require(sha(canonical(public)) == PINS["94Declarations"], "Changed 9.4 catalogue")
    public = public93(public)
    typed_pins("93", public, 10653)
    require(sha(canonical(public)) == PINS["93Declarations"], "Changed 9.3 catalogue")
    public = public92(public)
    typed_pins("92", public, 8677)
    require(sha(canonical(public)) == PINS["92Declarations"], "Changed 9.2 catalogue")
    public = public91(public)
    typed_pins("91", public, 7378)
    require(sha(canonical(public)) == PINS["91Declarations"], "Changed 9.1 catalogue")
    public = legacy_public(public)
    require(sha(canonical(public)) == PINS["33BDeclarationRows"], "Changed v4 public declarations")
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


def add_navigation(public, symbols, modules, declarations):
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
                    if suffix in {"mk.congr_simp", "mk.injEq"} and exact(prefix):
                        # A structure constructor can share the structure's
                        # source selection. Check the actual constructor and
                        # generated congruence or injectivity theorem before using that range.
                        ctor = symbols.get(prefix + ".mk", {}).get("occurrences", [])
                        parent = exact(prefix)
                        # Every generated occurrence must refer to the same accessible constructor.
                        # Retain all emitting modules, and link only to their common structure.
                        if (len(ctor) == len(parent) == 1 and len(candidates) == len(declarations[n]) > 0
                                and parent[0]["kind"] == "inductive" and ctor[0]["kind"] == "ctor"
                                and ctor[0]["module"] == parent[0]["module"]
                                and len({r["module"] for r in candidates}) == len(candidates)
                                and all(r["kind"] == "thm" and not r["line"]
                                        and parent[0]["module"] in reachable[r["module"]]
                                        and prefix + ".mk" in r["typeUses"] for r in declarations[n])
                                and "source" in ctor[0]
                                and ctor[0]["source"]["lines"][0] == parent[0]["source"]["lines"][0]
                                and ctor[0]["source"]["nameColumns"] == parent[0]["source"]["nameColumns"]):
                            found.append((prefix, parent[0]))
                            break
                    if generated.fullmatch(suffix) and exact(prefix):
                        found.extend((prefix, entry) for entry in exact(prefix))
                        break
            # A local equation theorem can unfold a definition from Mathlib.
            # Keep all occurrences. The context lives outside this project
            # and has a verified module but no local file or line number.
            parent, _, suffix = n.rpartition(".")
            ref = symbols.get(parent, {})
            if not found and ref.get("local") is False and re.fullmatch(r"eq_[0-9]+", suffix):
                require(ref["kind"] == "def" and ref["module"].startswith("Mathlib.")
                        and all(r["kind"] == "thm" and not r["line"]
                                and parent in r["typeUses"] and parent in r["bodyUses"]
                                and "Eq.refl" in r["bodyUses"] for r in declarations[n]),
                        f"Unverified external equation context: {n}")
                symbols[n]["navigation"] = {"kind": "generatedContext", "target": parent,
                                            "module": ref["module"]}
                continue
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
    pin("public", legacy_public(public), 4593)
    pin("96Public", public, 17496)
    pin("96Added", set(public) - public95(public).keys(), 133)
    pin("95Public", public95(public), 17363)
    pin("95Added", set(public95(public)) - public94(public).keys(), 439)
    pin("94Public", public94(public), 16924)
    pin("94Added", set(public94(public)) - public93(public).keys(), 6271)
    pin("93Public", public93(public), 10653)
    pin("93Added", set(public93(public)) - public92(public).keys(), 1976)
    pin("92Public", public92(public), 8677)
    pin("92Added", set(public92(public)) - public91(public).keys(), 1299)
    pin("91Public", public91(public), 7378)
    pin("91Added", set(public91(public)) - legacy_public(public).keys(), 2785)
    add_navigation(public, symbols, modules, by_name)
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
    wave_91 = {n for n, r in proofs.items() if r["module"] in NEW}
    wave_92 = {n for n, r in proofs.items() if r["module"] in EXTENSION}
    wave_93 = {n for n, r in proofs.items() if r["module"] in GEOMETRY_OPTICS}
    wave_94 = {n for n, r in proofs.items() if r["module"] in UNIFICATION}
    wave_95 = {n for n, r in proofs.items() if r["module"] in LINEAR_LIMIT}
    wave_96 = {n for n, r in proofs.items() if r["module"] in L7_INTEGRATION}
    base_names = proofs.keys() - wave_96 - wave_95 - wave_94 - wave_93 - wave_92 - wave_91 - wave_b - wave_c - wave_31a - wave_31b - wave_32 - wave_33a - wave_33b
    registry = quoted_locations(REG + ".entries", raw, base_names, lines)
    registry.update(quoted_locations(REG + ".Wave30B.entries", raw, wave_b, lines))
    registry.update(quoted_locations(REG + ".Wave30C.entries", raw, wave_c, lines))
    registry.update(quoted_locations(REG + ".Wave31A.entries", raw, wave_31a, lines))
    registry.update(quoted_locations(REG + ".Wave31B.entries", raw, wave_31b, lines))
    registry.update(quoted_locations(REG + ".Wave32.entries", raw, wave_32, lines))
    registry.update(quoted_locations(REG + ".Wave33A.entries", raw, wave_33a, lines))
    registry.update(quoted_locations(REG + ".Wave33B.entries", raw, wave_33b, lines))
    added = wave_91 | set(PRIORITY_91) | wave_92 | set(PRIORITY_92) | wave_93 | set(PRIORITY_93) | wave_94 | set(PRIORITY_94) | wave_95 | set(PRIORITY_95) | wave_96 | set(PRIORITY_96)
    index = quoted_locations(INDEX + ".topics", raw, topics.keys() - added, lines)
    # Quotation locations are local to the 24-module group that owns the card.
    for j in range(16):
        group = set(WAVE_91[j * 24:(j + 1) * 24])
        part = {n for n in wave_91 if proofs[n]["module"] in group}
        registry.update(quoted_locations(WAVE + f"part{j + 1:02d}", raw, part, lines))
        if j == 15:
            part.update(PRIORITY_91)
        index.update(quoted_locations(INDEX + f".topics91Part{j + 1:02d}", raw, part, lines))
    for j in range(6):
        group = set(WAVE_92[j * 22:(j + 1) * 22])
        part = {n for n in wave_92 if proofs[n]["module"] in group}
        registry.update(quoted_locations(STAGE92 + f"part{j + 1:02d}", raw, part, lines))
        if j == 5:
            part.update(PRIORITY_92)
        index.update(quoted_locations(INDEX + f".topics92Part{j + 1:02d}", raw, part, lines))
    for j in range(11):
        group = set(WAVE_93[j * 22:(j + 1) * 22])
        part = {n for n in wave_93 if proofs[n]["module"] in group}
        registry.update(quoted_locations(STAGE93 + f"part{j + 1:02d}", raw, part, lines))
        if j == 10:
            part.update(PRIORITY_93)
        index.update(quoted_locations(INDEX + f".topics93Part{j + 1:02d}", raw, part, lines))
    for j in range(40):
        group = set(WAVE_94[j * 22:(j + 1) * 22])
        part = {n for n in wave_94 if proofs[n]["module"] in group}
        registry.update(quoted_locations(STAGE94 + f"part{j + 1:02d}", raw, part, lines))
        if j == 39:
            part.update(PRIORITY_94)
        index.update(quoted_locations(INDEX + f".topics94Part{j + 1:02d}", raw, part, lines))
    for j in range(3):
        group = set(WAVE_95[j * 22:(j + 1) * 22])
        part = {n for n in wave_95 if proofs[n]["module"] in group}
        registry.update(quoted_locations(STAGE95 + f"part{j + 1:02d}", raw, part, lines))
        if j == 2:
            part.update(PRIORITY_95)
        index.update(quoted_locations(INDEX + f".topics95Part{j + 1:02d}", raw, part, lines))
    for j in range(2):
        group = set(WAVE_96[j * 22:(j + 1) * 22])
        part = {n for n in wave_96 if proofs[n]["module"] in group}
        registry.update(quoted_locations(STAGE96 + f"part{j + 1:02d}", raw, part, lines))
        if j == 1:
            part.update(PRIORITY_96)
        index.update(quoted_locations(INDEX + f".topics96Part{j + 1:02d}", raw, part, lines))
    stages = {r["files"]["report"]["file"]: stage for stage, r in runs.items()}
    cards = []
    # Preserve the entire 33A prefix, including all historical locations and labels.
    additions = wave_33a | wave_33b | added | {COUNT_33A, CURRENT_COUNT}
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
    pin("96Modules", (r["module"] for r in data["module"]), 1850)
    lines = source_lines(r["module"] for r in data["module"])
    modules = module_graph(data["module"], lines, sums)
    public, symbols, by_name = catalogue(data, modules, lines)
    proofs, goals, reports, topics = check_wave96(data, public, modules)
    runs = evidence(directory, reports, lines[REG])
    historical = historical_claims(goals, by_name, lines)
    index = data["index"][0]
    open_claims = current_claims(index, by_name, lines)
    cards = make_cards(proofs, topics, public, symbols, by_name, lines, runs)
    old, new = data["index"][0]["moved"]
    frozen_interface = interface_digest(public, (old, new))
    return {
        "schema": "seed.portal/v5_9_6.1", "toolchain": toolchain,
        "baseline": {"label": "SEED v2.4", "interfaceSha256": frozen_interface,
                     "archive": "SEED_v2_4_LeanCore.tar.gz",
                     "sha256": "04faab86cba9b2da4c5b2ff0b2ee3e32a77befd145d6c0bdf3993b45dde44ff9"},
        "sourceFiles": sums, "sourceSha256": sha(canonical(sums)),
        "compiledTypesSha256": PINS["96Types"],
        "previousInterface": PREVIOUS, "interface94": INTERFACE94,
        "wave96": metadata96(index["externalTests"]), "interface93": INTERFACE93,
        "interface92": INTERFACE92, "interface91": INTERFACE91,
        "wave95": metadata95(index["externalTests"]),
        "interface33B": V4, "wave94": metadata94(index["externalTests"]),
        "wave93": metadata93(index["externalTests"]),
        "wave92": metadata92(index["externalTests"]), "programV5": index["program"],
        "wave91": {"registry": WAVE + "entries", "externalTests": index["externalTests"][:11],
                   "modules": list(WAVE_91), "baseModules": 60, "localEdges": 1448,
                   "blocks": {v[0]: {"group": k, "modules": v[1], "theorems": v[2]}
                              for k, v in SECTORS.items()}},
        "interface33A": {"schema": "seed.portal/33A.1", "declarations": 3711,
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
        "registryCount": COUNT_96,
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
            "source": "Relative to the 9.6 source tree. Lines are one-based, name columns "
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
            "goals": "The first 3609 cards match v4. Its first 2727 retain 33A goal links. "
                     "Resolve those IDs in historicalClaims. Current statuses and the only two "
                     "open targets are in openClaims, indexed by frontierV4. GateV2 is equivalent "
                     "to the first target. The original localization test has a source-free witness.",
            "scope": "A finite test gives no formal bridge from the solver to the theorem. "
                     "The index supplies reviewed scope notes. Lean supplies the precise statements.",
        },
    }


def validate_sources(obj):
    pin("96Fields", obj.keys(), 40)
    old_fields = obj.keys() - {"interface94", "wave96"}
    pin("95Fields", old_fields, 38)
    old_fields -= {"interface93", "wave95"}
    pin("94Fields", old_fields, 36)
    old_fields -= {"interface92", "wave94"}
    pin("93Fields", old_fields, 34)
    old_fields -= {"interface91", "wave93"}
    pin("92Fields", old_fields, 32)
    pin("91Fields", old_fields - {"interface33B", "wave92"}, 30)
    identity = {k: obj[k] for k in ("toolchain", "baseline", "semantics", "movedFromV24")}
    require(sha(canonical(identity)) == PINS["96CoreInfo"], "Changed 9.6 semantics")
    identity["semantics"] = dict(identity["semantics"],
                                 source=identity["semantics"]["source"].replace("9.6 source tree", "9.5 source tree"))
    require(sha(canonical(identity)) == PINS["95CoreInfo"], "Changed 9.5 semantics")
    identity["semantics"] = dict(identity["semantics"],
                                 source=identity["semantics"]["source"].replace("9.5 source tree", "9.4 source tree"))
    require(sha(canonical(identity)) == PINS["94CoreInfo"], "Changed 9.4 semantics")
    identity["semantics"] = dict(identity["semantics"],
                                 source=identity["semantics"]["source"].replace("9.4 source tree", "9.3 source tree"))
    require(sha(canonical(identity)) == PINS["93CoreInfo"], "Changed 9.3 semantics")
    identity["semantics"] = dict(identity["semantics"],
                                 source=identity["semantics"]["source"].replace("9.3 source tree", "9.2 source tree"))
    require(sha(canonical(identity)) == PINS["92CoreInfo"], "Changed 9.2 semantics")
    identity["semantics"] = dict(identity["semantics"],
                                 source=identity["semantics"]["source"].replace("9.2 source tree", "9.1 source tree"))
    require(sha(canonical(identity)) == PINS["91CoreInfo"], "Changed historical or semantic metadata")
    require(set(obj["wave91"]) == {"modules", "blocks", "baseModules", "externalTests",
                                   "localEdges", "registry"}, "Unexpected description of the wave")
    sums = obj["sourceFiles"]
    require(len(sums) == 1855 and obj["sourceSha256"] == sha(canonical(sums))
            and sums == snapshot(), "Source inventory mismatch")
    modules = obj["modules"]
    require(obj["wave91"]["blocks"] == {
                v[0]: {"group": k, "modules": v[1], "theorems": v[2]} for k, v in SECTORS.items()}
            and obj["wave91"]["baseModules"] == 60 and obj["wave91"]["localEdges"] == 1448
            and obj["wave91"]["registry"] == WAVE + "entries", "Incorrect wave metadata")
    tests = obj["wave91"]["externalTests"] + obj["wave92"]["externalTests"]
    pin("92Tests", enumerate(tests), 20)
    require(obj["wave92"] == metadata92(tests), "Wrong release description")
    tests = tests + obj["wave93"]["externalTests"]
    pin("93Tests", enumerate(tests), 29)
    require(obj["wave93"] == metadata93(tests), "Wrong 9.3 description")
    tests = tests + obj["wave94"]["externalTests"]
    pin("94Tests", enumerate(tests), 50)
    require(obj["wave94"] == metadata94(tests), "Wrong 9.4 description")
    tests = tests + obj["wave95"]["externalTests"]
    pin("95Tests", enumerate(tests), 55)
    require(obj["wave95"] == metadata95(tests), "Wrong 9.5 description")
    tests = tests + obj["wave96"]["externalTests"]
    pin("96Tests", enumerate(tests), 60)
    require(obj["wave96"] == metadata96(tests), "Wrong 9.6 description")
    for tag, graph, size in (("91", graph91(modules), 525), ("92", graph92(modules), 657),
                             ("93", graph93(modules), 884), ("94", graph94(modules), 1757),
                             ("95", graph95(modules), 1808), ("96", modules, 1850)):
        pin(tag + "Ranks", ([m, row["order"]] for m, row in graph.items()), size)
        pin(tag + "Edges", ([m, row["imports"], row["externalImports"]] for m, row in graph.items()), size)
    for m, row in modules.items():
        rank = row["order"]
        layer = re.match(r"^SeedCore\.L([0-8])_", m)
        label = ("L7" if m in L7_INTEGRATION else "L6" if m in LINEAR_LIMIT else "L5" if m in V5 else "L" + layer[1] if layer else m if m in ROOTS else "auxiliary")
        require(set(row) == {"file", "layer", "order", "subLayer", "sha256", "imports", "externalImports"}
                and row["layer"] == label and row["subLayer"] == rank[1]
                and row["file"] == source_name(m) and row["sha256"] == sums[row["file"]]
                and all(modules[d]["order"] < rank for d in row["imports"]),
                f"Stale module record for {m}")
    require(sha(canonical(obj["numericalEvidence"])) == PINS["33BNumerics"],
            "Numerical evidence differs from the frozen protocols")
    require(obj["questions"] == [{"id": k, "pl": v[0], "en": v[1]} for k, v in QUESTIONS.items()]
            and obj["assumptionAxes"] == sorted(AXES), "Incorrect card metadata")


def check_manifest(obj):
    """Validate all internal card links and the distinctions used by the UI."""
    cards = unique(obj["cards"], "declaration")
    defs, symbols = obj["declarations"], obj["symbols"]
    protocols = obj["numericalEvidence"]
    validate_sources(obj)
    require(obj["schema"] == "seed.portal/v5_9_6.1" and obj["registryCount"] == COUNT_96 and obj["interface94"] == INTERFACE94
            and obj["interface93"] == INTERFACE93
            and obj["interface91"] == INTERFACE91 and obj["interface92"] == INTERFACE92
            and obj["compiledTypesSha256"] == PINS["96Types"] and obj["interface33B"] == V4
            and obj["programV5"] == PROGRAM and obj["previousInterface"] == PREVIOUS
            and obj["interface33A"] == {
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
    require(len(cards) == 16512 and next(iter(cards)) == SAMPLE, "Wrong example or card count")
    require(obj["coreImports"] == obj["modules"][AGG]["imports"] and
            obj["coreImports"][100 - len(ADDITIONS):100] == list(ADDITIONS)
            and obj["coreImports"][100:484] == obj["wave91"]["modules"] == list(WAVE_91)
            and obj["coreImports"][484:616] == obj["wave92"]["modules"] == list(WAVE_92)
            and obj["coreImports"][616:843] == obj["wave93"]["modules"] == list(WAVE_93)
            and obj["coreImports"][843:1716] == obj["wave94"]["modules"] == list(WAVE_94)
            and obj["coreImports"][1716:1767] == obj["wave95"]["modules"] == list(WAVE_95)
            and obj["coreImports"][1767:] == obj["wave96"]["modules"] == list(WAVE_96)
            and len(defs) == 17496,
            "Wrong registry version or incomplete catalogue")
    pin("96Modules", obj["modules"], 1850)
    pin("96Order", enumerate(obj["coreImports"]), 1809)
    pin("95Modules", graph95(obj["modules"]), 1808)
    pin("95Order", enumerate(obj["coreImports"][:1767]), 1767)
    pin("94Modules", graph94(obj["modules"]), 1757)
    pin("94Order", enumerate(obj["coreImports"][:1716]), 1716)
    pin("93Modules", graph93(obj["modules"]), 884)
    pin("93Order", enumerate(obj["coreImports"][:843]), 843)
    pin("92Modules", graph92(obj["modules"]), 657)
    pin("92Order", enumerate(obj["coreImports"][:616]), 616)
    pin("91Modules", graph91(obj["modules"]), 525)
    pin("91Order", enumerate(obj["coreImports"][:484]), 484)
    pin("33BOrder", enumerate(obj["coreImports"][:100]), 100)
    pin("91Tests", enumerate(obj["wave91"]["externalTests"]), 11)
    pin("91Public", public91(defs), 7378)
    pin("92Public", public92(defs), 8677)
    pin("93Public", public93(defs), 10653)
    pin("94Public", public94(defs), 16924)
    pin("95Public", public95(defs), 17363)
    pin("96Public", defs, 17496)
    require(sha(canonical(public92(defs))) == PINS["92Declarations"]
            and sha(canonical(public93(defs))) == PINS["93Declarations"]
            and sha(canonical(public94(defs))) == PINS["94Declarations"]
            and sha(canonical(public95(defs))) == PINS["95Declarations"]
            and sha(canonical(defs)) == PINS["96Declarations"]
            and sha(canonical(symbols)) == PINS["96Symbols"], "Invalid catalogue or navigation")
    pin("public", legacy_public(defs), 4593)
    pin("33BCards", enumerate(obj["cards"][:3609]), 3609)
    all_cards = cards
    cards = unique(obj["cards"][:3609], "declaration")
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
    cards = all_cards
    require(len(obj["sourceFiles"]) == 1855 and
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
    pin("91Cards", enumerate(obj["cards"][:6394]), 6394)
    pin("92Cards", enumerate(obj["cards"][:7693]), 7693)
    pin("93Cards", enumerate(obj["cards"][:9669]), 9669)
    pin("94Cards", enumerate(obj["cards"][:15940]), 15940)
    pin("95Cards", enumerate(obj["cards"][:16379]), 16379)
    pin("96Cards", enumerate(obj["cards"]), 16512)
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


def check_private_metadata(obj, payload):
    """Distinguish Lean's explicit argument marker from an email domain.

    Only the three exact renderings of the pinned, closed aggregate type
    can use this syntax. Check the names against the compiled dependencies.
    The original detector still examines the whole unmodified byte stream.
    """
    name = "SeedCore.V5.UnifiedArchitectureV5.unifiedV5"
    decl = obj["declarations"][name]
    ty = decl["type"]
    proof = obj["cards"][16504]
    require(decl["module"] == "SeedCore.V5.UnifiedArchitectureV5"
            and sha(ty.encode("utf-8")) == "a160f635bc1f91f3711fe71ed07689b964f2bd72658470a339120e0f814211c0"
            and sha(canonical(decl["typeExpr"])) == decl["typeSha256"]
            == "be795d236fe41242c1e48655dfd52709363c54c32111d515872833d4a0f2d0ba"
            and proof["declaration"] == name
            and proof["questions"]["proved"]["leanType"] == ty
            and proof["questions"]["proved"]["conclusion"] == ty, "Wrong aggregate rendering")
    refs = re.findall(r"SeedCore\.V5\.UnifiedArchitectureV5\.StatementOf\s+@([\w.]+)", ty)
    require(ty.count("@") == len(refs) == len(set(refs)) == 36
            and set(refs) <= set(decl["direct"]["type"]) & obj["declarations"].keys(),
            "Invalid explicit theorem arguments")
    text = payload.decode("utf-8")
    field = canonical(ty).decode("utf-8")
    offsets = [m.start() for m in re.finditer("@", field)]
    allowed = set()
    pos = 0
    for _ in range(3):
        base = text.find(field, pos)
        require(base >= 0, "Missing aggregate type")
        allowed.update(base + i for i in offsets)
        pos = base + len(field)
    require(text.find(field, pos) < 0, "Unexpected copy of the aggregate type")
    require({m.start() for m in re.finditer(r"@SeedCore\.", text)} == allowed,
            "Explicit SeedCore names outside the reviewed type")
    for hit in PRIVATE.finditer(text):
        require(hit.start() in allowed and hit.group().startswith("@SeedCore."),
                "Private metadata in manifest")



def serialize(obj):
    check_manifest(obj)
    payload = canonical(obj)
    check_private_metadata(obj, payload)
    data_hash = sha(payload)
    output = canonical(dict(obj, dataSha256=data_hash)) + b"\n"
    return output, data_hash


def write_output(path, data):
    # Guard accidental overwrites of an unrelated file. Replacement of a
    # previous export is atomic and only happens after all checks succeed.
    if path.exists():
        previous = json.loads(path.read_bytes())
        require(isinstance(previous, dict) and previous.get("schema") == "seed.portal/v5_9_6.1",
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
    parser.add_argument("--output", type=Path, default=Path("portal_manifest_9_6.json"))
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
    print("Validated 1850 modules, 1809 direct imports, 17496 declarations, 16205 + 307 cards, "
          "2 v4 open claims, 2 historical records and 30/30 frozen files. Matched 17363 of 9.5, 16924 of 9.4, 10653 of 9.3, 8677 of 9.2, 7378 of 9.1, 4593 of 33B, 3711 of 33A, 3057 of 32, 2610 of 31B, 1931 of 31A, "
          "1623 of 30C, 1577 of 30B and 1375 of 30A.")
    print("dataSha256", data_hash)
    print("fileSha256", sha(raw))


if __name__ == "__main__":
    try:
        main()
    except (Invalid, OSError, KeyError, IndexError, json.JSONDecodeError) as error:
        sys.exit(f"Export failed: {error}")
