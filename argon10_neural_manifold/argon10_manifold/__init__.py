"""Standalone Argon-10 Neural Manifold Package (offline, zero crawler dependencies)."""

from .combinatorics_attention import (
    ConvolutionalCombinatoricsManifoldScanner,
    FuzzyCodebookAttentionBridge,
    QueryContextCrossAttentionTransformer,
    WindowedCrossSelfAttentionBypass,
)
from .hyperzoom import (
    AsymmetricConcatCoordinator,
    AsymmetricTelescopingConcentricZoom,
    ConcentricHyperzoomGuidanceSpace,
    GraphPolarDensityZoomNet,
    InwardConcentricLineBufferCell,
    InwardLineArrangementBank,
    sequence_to_dual_fourier_and_phase_space_2d,
)
from .hodge_operator import ThreeBlockHexeractHodgeOperatorSurrogate
from .wasm_plasticity import (
    Argon10HodgeRungRouter,
    ConeGuardedPlasticityController,
    SiegertPadeGaborActivationBank,
)
from .grassmann_flow_alu import (
    GrassmannianConditionalFlowMatcher,
    HardConcreteSelectiveBlindnessGate,
    Shake512BidirectionalWitnessLedger,
    SplicedContinuumFeatureBackbone,
    TorchFAISSWitnessIndex,
    oblique_annihilator_deflate,
)
from .moe_optimizer import (
    CL33_SIGNATURE,
    CertifiedHybridManifoldOptimizer,
    LearnableWindowConjunctiveSiegertMoE,
    build_cl33_bivector_gens_64,
    build_cl33_gamma_gens_64,
    build_cl33_split_metric_64,
    build_so64_skew_bivector_gens_64,
    cayley_retract_so64,
    cayley_retract_spin33,
    select_transfinite_horizon_K_star,
    transfinite_fp,
    transfinite_oplus_p,
)
from .network import Argon10ManifoldNetwork
from .siegert import (
    GAMMA_RIEMANN_ZETA,
    GAMMA_Z,
    ExactCertifiedSiegertLogRateFn,
    ExactCertifiedSiegertRateFn,
    certified_siegert_surrogate_spike,
    log_erfcx_neg,
)
from .soma import (
    CertifiedMultiCompartmentDendriticSiegertSoma,
    CertifiedProperSpikingDendriticSiegertSoma,
    CertifiedProperSpikingFastSynapse,
)
from .spiking_cascade import SIGNAL_ATOMICS_CATALOG, SpikingCascadeInterruptionAndDeltaCodebook
from .tokenizer import OfflineCodebookTokenizer
from .topology_pde import (
    PDE_FORMULAS_CATALOG,
    CompactifiedHypercubeResolventCoupling,
    DualPDEHexeractAutoregressiveController,
    IncidenceResolventDiscoveryModule,
    InnerCirclePDEAutoregressor,
    LearnedLineIntegralMemoryBound,
    OuterHexeractPDEDomainDeducer,
    StandaloneMultiGraphPDEZoo,
    compute_riemannian_gaussian_curvature_2d,
    fast_walsh_hadamard,
)

__version__ = "1.0.0"

__all__ = [
    "Argon10ManifoldNetwork",
    "OfflineCodebookTokenizer",
    "GAMMA_RIEMANN_ZETA",
    "GAMMA_Z",
    "log_erfcx_neg",
    "ExactCertifiedSiegertRateFn",
    "ExactCertifiedSiegertLogRateFn",
    "certified_siegert_surrogate_spike",
    "CertifiedMultiCompartmentDendriticSiegertSoma",
    "CertifiedProperSpikingDendriticSiegertSoma",
    "CertifiedProperSpikingFastSynapse",
    "ConvolutionalCombinatoricsManifoldScanner",
    "WindowedCrossSelfAttentionBypass",
    "FuzzyCodebookAttentionBridge",
    "QueryContextCrossAttentionTransformer",
    "InwardLineArrangementBank",
    "InwardConcentricLineBufferCell",
    "sequence_to_dual_fourier_and_phase_space_2d",
    "ConcentricHyperzoomGuidanceSpace",
    "AsymmetricTelescopingConcentricZoom",
    "GraphPolarDensityZoomNet",
    "AsymmetricConcatCoordinator",
    "compute_riemannian_gaussian_curvature_2d",
    "IncidenceResolventDiscoveryModule",
    "fast_walsh_hadamard",
    "CompactifiedHypercubeResolventCoupling",
    "OuterHexeractPDEDomainDeducer",
    "LearnedLineIntegralMemoryBound",
    "InnerCirclePDEAutoregressor",
    "DualPDEHexeractAutoregressiveController",
    "PDE_FORMULAS_CATALOG",
    "StandaloneMultiGraphPDEZoo",
    "SIGNAL_ATOMICS_CATALOG",
    "SpikingCascadeInterruptionAndDeltaCodebook",
    "CL33_SIGNATURE",
    "build_cl33_gamma_gens_64",
    "build_cl33_split_metric_64",
    "build_cl33_bivector_gens_64",
    "cayley_retract_spin33",
    "build_so64_skew_bivector_gens_64",
    "cayley_retract_so64",
    "ThreeBlockHexeractHodgeOperatorSurrogate",
    "SiegertPadeGaborActivationBank",
    "ConeGuardedPlasticityController",
    "Argon10HodgeRungRouter",
    "HardConcreteSelectiveBlindnessGate",
    "SplicedContinuumFeatureBackbone",
    "GrassmannianConditionalFlowMatcher",
    "oblique_annihilator_deflate",
    "TorchFAISSWitnessIndex",
    "Shake512BidirectionalWitnessLedger",
    "transfinite_fp",
    "transfinite_oplus_p",
    "select_transfinite_horizon_K_star",
    "CertifiedHybridManifoldOptimizer",
    "LearnableWindowConjunctiveSiegertMoE",
]
