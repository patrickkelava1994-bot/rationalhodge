"""Concurrent-safe 4-programmer distributed orchestrator for Argon-10 Hodge experiments."""

from .client import Argon10ClusterClient, ClusterClientError, CodeUpdateRequiredError, DuplicateExperimentError
from .protocol import (
    ALLOWED_EXPERIMENT_KINDS,
    DEFAULT_TEAM_SEATS,
    CodeManifestWatcher,
    ExperimentProposal,
    ProposalValidationError,
    canonicalize_composite_weights,
    canonicalize_polynomial_str,
    canonicalize_proposal,
    derive_feature_sketch_64,
)
from .server import ClusterCoordinatorDB, ClusterHTTPServer
from .worker import Argon10ExperimentWorker

__version__ = "1.0.0"

__all__ = [
    "ALLOWED_EXPERIMENT_KINDS",
    "DEFAULT_TEAM_SEATS",
    "ExperimentProposal",
    "ProposalValidationError",
    "canonicalize_polynomial_str",
    "canonicalize_composite_weights",
    "canonicalize_proposal",
    "derive_feature_sketch_64",
    "CodeManifestWatcher",
    "ClusterCoordinatorDB",
    "ClusterHTTPServer",
    "Argon10ClusterClient",
    "ClusterClientError",
    "DuplicateExperimentError",
    "CodeUpdateRequiredError",
    "Argon10ExperimentWorker",
]
