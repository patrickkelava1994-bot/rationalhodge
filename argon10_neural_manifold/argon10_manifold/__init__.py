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
from .moe_optimizer import (
    CertifiedHybridManifoldOptimizer,
    LearnableWindowConjunctiveSiegertMoE,
    build_cl33_bivector_gens_64,
    cayley_retract_so64,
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
    "build_cl33_bivector_gens_64",
    "cayley_retract_so64",
    "transfinite_fp",
    "transfinite_oplus_p",
    "select_transfinite_horizon_K_star",
    "CertifiedHybridManifoldOptimizer",
    "LearnableWindowConjunctiveSiegertMoE",
]
