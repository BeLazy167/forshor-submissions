"""Tree submissions: a policy's bands plus a tree that chooses a band per call of the recursion.

A tree submission is one `TableGeneration/Submission/Policy.lean` declaring
`TreePolicySubmission.policy : ShorTreeSubmission` (ForShor `Framework/Policy.lean`): Toom-Cook bands with
C1-C4 as in a policy submission, plus a `ShorLoweringTree` (`.leaf`, `.bands`, or `.node band arity children`).
A node of a band whose table has arity k has 2k - 1 children, one per phase-product checkpoint. Siblings are
independent trees: they may name bands of different arity, stop or defer to the thresholds, and well-formedness
holds each node only to its own band's 2k - 1. Nothing here restricts, searches or reports trees as if siblings
shared an arity.

Modules:
  mirror        independent Python re-derivation of C1-C4, sortedness and well-formedness from a printed document
  narrow        per-checkpoint child widths (ForShor `Tree.checkpointWidth`)
  shape         how often siblings differ in arity (`summary`), for reports and tests
  starter       a submission file from plain data (the `raw` field of a printed document)
  lean_modules  the printed document's shape, and the generated audit and qubit-count modules
  board         the board rules a tree must meet beyond validity (exact widths, one-qubit negation, dyadic points)
  verify        the stages, run against a built ForShor checkout with `lake`

The price is `export_v2.tree_overlay`, on the frozen engine's primitives.
"""

NAMESPACE = "TreePolicySubmission"
VERIFICATION_SCHEMA = "forshor.tree-policy-verification/v1"
DOCUMENT_SCHEMA = "forshor.tree-policy-submission/v1"
ALLOWED_AXIOMS = ("Classical.choice", "Quot.sound", "propext")
