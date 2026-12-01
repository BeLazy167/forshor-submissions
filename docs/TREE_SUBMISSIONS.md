# Tree submissions

A policy chooses a Toom-Cook table by operand width, so every call of the recursion at one width uses the same table. A
**tree submission** keeps a policy's bands, each with its own table and C1–C4, and adds a tree that chooses a band per
call (ForShor `ShorLoweringTree`: `.leaf`, `.bands`, or `.node band arity children`). A node of a band whose table has
arity `k` has `2k − 1` children, one per phase-product checkpoint of the table. **Siblings are independent**: each child
is a tree of its own, may name a band of a different arity, stop, or defer to the thresholds, and well-formedness holds
each node only to its own band's `2k − 1`. Nothing in this route restricts, searches or reports trees as if siblings
shared an arity.

The file is `TableGeneration/Submission/Policy.lean` declaring `namespace TreePolicySubmission` and
`def policy : ShorTreeSubmission`. The starter pack ships the template (`evaluation/starter/pack/templates/tree.Policy.lean`,
ForShor's `Submission/TreePolicyTemplate.lean`) and a writer from plain data
(`evaluation/starter/pack/harness/tree_to_template.py`, the same as `evaluation/tree_route/starter.py`).

**Tree submissions are checked but not published.** A passing check is a local result (`publishable: false`), and
`intake_v2.py --publish-from` refuses a tree's verification by name. See "Open decisions" below.

## What runs

`scripts/policy_verifier.py` hands a file that opens `namespace TreePolicySubmission` to `evaluation/tree_route/verify.py`
instead of the policy intake. Its stages, in order (the first failure ends the run):

| Stage | What | A failure is |
|---|---|---|
| `source` | `scripts/ci/policy_source.py`: the token rules of every policy file, then the tree shape (`validate_tree`): only the three template imports, one `namespace TreePolicySubmission` opened after them and closed at the end, one `def policy : ShorTreeSubmission`, no `policy.…` declaration, no `_root_`/`private`/`local`/`scoped`/`mutual`, no attributes, no `submitted…` selector | refused |
| `kernel` | in a disposable copy of the ForShor checkout, the file becomes `Submission/TreePolicyTemplate.lean`; `lake build TreePolicySubmission forshor_tree_policy_submission` builds ForShor's repo-owned `TreePolicyCheck.lean` on top: C1–C4 per band, the thresholds, `wellFormed`, `#assert_axioms`, and the correctness and order-finding certificates at the submission | refused |
| `document` | `lake exe forshor_tree_policy_submission 2048`: the submission as data (`raw`), its node count and depth, its Lean-model price | unverified |
| `audit` | a generated `TreePolicyAudit.lean` (`evaluation/tree_route/lean_modules.py`): the kernel proves the printed data equals the submitted object | unverified |
| `mirror` | `evaluation/tree_route/mirror.py` re-derives C1–C4, sortedness and well-formedness from the print in Python; it must agree with Lean | unverified |
| `board` | `evaluation/tree_route/board.py`: exact widths, the one-qubit negation, at most 256 bands, and only the points the boards admit (0, ∞, ± powers of two and their reciprocals, `TableGeneration/Spec.lean` `validPoint?`). A tree with another point is **refused here, with the point named**: ForShor's `Point` admits more, but this route does not widen the boards' point set | refused |
| `price` | `evaluation/export_v2/tree_overlay.py`, on the frozen engine's primitives (below) | tool failure |
| `qubits` | PhaseProduct board: a generated `TreePolicyQubits.lean` proves the priced Q = 2n + e by `decide +kernel` from ForShor's `Shor.Tree.signedPhaseProductQubitsF` | unverified |
| `axioms` | every audited declaration of the generated modules uses only `propext`, `Classical.choice`, `Quot.sound` | refused |

The ForShor checkout must carry the tree route: ForShor's `lean_lib TreePolicySubmission` and
`lean_exe forshor_tree_policy_submission`, so the operational pin in `evaluation/policy-trees.json` must be a ForShor
commit that has them. A checkout without them ends the route at `setup` with a tool failure, which says nothing about the
submission.

**Design selectors.** A tree chooses its phase products and nothing else; it is priced on the reference design (coherent
readout, reference multiplier with the scratch comparator, Ross-Selinger rotations, no catalytic phase-product step).
Every selector of the policy route (`submittedDesign`, `submittedFullRunDesign`, `submittedPrimitive`,
`submittedComparator`, `submittedHybridApproxCT`, `submittedScaledCatalyticRoute`, `submittedHybridStep3`) is refused by
name twice: by the source gate (any `submitted…` name in a tree file) and by ForShor's `TreePolicyCheck.lean`. The full
board's tree price is therefore of the reference run only.

## The price

`export_v2/tree_overlay.py` is an overlay like `qft_overlay.py`: nothing under `evaluation/engine` changes, so the epoch
does not move (`export_v2/pytests/test_tree_overlay.py::test_the_epoch_does_not_move`). It uses the engine's own functions
for everything that carries a number (`level_cost`, `leaf_cost`, the chain of a `bands` subtree, the currency) and only
the recursion is new:

- **PhaseProduct board** (`price_pp`): an explicit node costs its table's level at the common working width plus its
  children, each called on the bits its checkpoint holds (`tree_route/narrow.py`, ForShor `Tree.checkpointWidth`). Q is
  the live peak `2n + extra`, the number the `qubits` stage proves.
- **Full board** (`price_full`): the engine's census of the reference run, with the tree's reserve recurrence deciding
  the balanced splits, the tree applied from its root at every phase-product call. Q is the static layout, evaluated,
  not proved.
- `calibrate_pp` and `calibrate_full` reproduce the engine exactly on band policies (the tree `bands` and the policy
  written out as nodes). Three recorded tree submissions are priced to the bit (`evaluation/tree_route/fixtures/`).
- `panel_tree` is the tree as the results site's policy figure draws it: each node with its band, `k`, table digest,
  width and working width, and its children at their own checkpoint widths.

The T count is evaluated, not proved.

## Open decisions

- **Ranking.** Whether a tree row is ranked on the existing PhaseProduct board with Q = the proved live peak (as this
  route computes it), and how the full board's evaluated Q is labelled.
- **Per-call tree or width-keyed DAG.** A per-call tree can be exponentially larger than a width-keyed plan of the same
  recursion; the source limit (1,000,000 bytes) bounds what can be submitted.
- **Points.** Whether the boards should admit points beyond 0, ∞ and ± powers of two (ForShor's `Point` already does);
  until then such trees are refused at `board`.
- **Publication.** The panel field, the archive entry (`archive_policy.py` records `"route": "tree"`, absent for a policy)
  and the publisher's validators are ready to carry a tree; the publish step does not yet send one.
