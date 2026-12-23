# Erdős-Rado ω₂ → (ω₁ + 1, ω₁ + 1)² under GCH in Lean (Erdős Problem 1172 baseline)


A Lean 4 proof of `Erdos1172.erdos_rado_binary_instance` from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f7c94ead8e854bbbda427bf4d1238d3a6074a66a/FormalConjectures/ErdosProblems/1172.lean)
(commit `f7c94ead`):

```lean
theorem erdos_rado_binary_instance (hGCH : GCH) :
    OrdinalRamsey (ω_ 2) (ω_ 1 + 1) (ω_ 1 + 1)
```

Under GCH every 2-colouring of pairs from `ω₂` has a monochromatic set of order type `ω₁ + 1`.
This is the case `κ = ℵ₀` of the Erdős-Rado theorem (Erdős and Rado, *A partition calculus in
set theory*, Bull. Amer. Math. Soc. 62 (1956), 427-489), stated in formal-conjectures as the
solved baseline of [Erdős Problem 1172](https://www.erdosproblems.com/1172). The open parts of
Problem 1172 are **not** addressed. The result is classical; this repository contributes the
Lean proof. Only `2^ℵ₀ ≤ ℵ₁` is used.

Proof outline (`Erdos1172Lean/Basic.lean`): for each point `δ` a greedy sequence below `δ` whose
colour to each later point is decided by its colour to `δ`; if no sequence reaches length `ω₁`,
coding each `δ` by its short sequence and colour pattern injects `ω₂` into a set of size
`≤ 2^ℵ₀ = ℵ₁`, a contradiction; a sequence of length `ω₁` below `δ` splits by colour, and one
colour class has order type `ω₁` and together with `δ` gives type `ω₁ + 1`.

## Related formalizations (different statements)

- [EgoFakeFantasy/InfinitaryCombinatorics](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/blob/fc2c313e9355eb4aeb876129e1c1f827664c6bab/InfinitaryCombinatorics/Partitions/ErdosRado.lean) proves the **cardinal** Erdős-Rado theorem
  `(2^κ)⁺ → (κ⁺)²_κ` (`Arrow.erdosRado`): a homogeneous set of cardinality `κ⁺`, not of order
  type `ω₁ + 1`.
- [Left to Solve / open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/796f2d70177f526635e0b87ccf0b8af7cc34c73f/proofs/erdos-1172.lean) has Lean files for Problem
  1172, including the open part 1 (`GCH → OrdinalRamsey (ω_ 3) (ω_ 2) (ω_ 1 + 2)`) and other
  Erdős-Rado-type instances (`proofs/erdos-1172.R1.H1.lean`, `R2.H1.lean`). We have not checked
  them; no code is shared.

| formal-conjectures declaration | proof here |
|---|---|
| `Erdos1172.erdos_rado_binary_instance` | `ErdosRadoF.erdos_rado_binary_instance'` (`Erdos1172Lean/Basic.lean`) |

## Layout

- `Challenge.lean`: `OrdinalRamsey`, `Cardinal.GCH` and the statement, copied verbatim (with `sorry`).
- `Solution.lean`: the same statement, proved.
- `Erdos1172Lean/Defs.lean` (same definitions), `Erdos1172Lean/FCApi.lean` (`CH`, `CH_iff`,
  `GCH.toCH` copied from formal-conjectures), `Erdos1172Lean/Basic.lean` (the proof).

## Build and check

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain is pinned in
`lean-toolchain`: Lean v4.36.0, Mathlib v4.36.0), Python 3, and `bwrap` for Comparator.

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py     # module headers, <= 10,000 lines per file
./scripts/verify-comparator.sh            # Solution proves exactly the Challenge statements
ruby scripts/validate-formalization.rb    # formalization.yaml (needs Ruby)
```

Check against formal-conjectures (statement match and axioms):

```sh
git clone https://github.com/google-deepmind/formal-conjectures fc
git -C fc checkout f7c94ead8e854bbbda427bf4d1238d3a6074a66a
(cd fc && lake exe cache get && lake build FormalConjectures.ErdosProblems.«1172»)
python3 scripts/check_upstream.py fc
```

`check_upstream.py` compiles each proof module inside the formal-conjectures checkout with this
repository's statement copies replaced by the upstream file, and checks
`example : type_of% @<upstream declaration> := @<our proof>` and `#print axioms`.

## Verification output

See `VERIFICATION.md`.

## AI use

All Lean code in this repository was written by Claude Opus 5.5 agents in Claude Code. A
deterministic gate (compile, forbidden-token scan, `#print axioms`, statement match against
formal-conjectures) accepted each file; no model judged its own output. Agreement of
the statements with formal-conjectures was checked mechanically; Jingze Liu reviewed the proof
repository and the verification results but did not audit the statements line by line by hand,
and is responsible for this repository. Details are in `formalization.yaml`.

## Licence

Apache-2.0. The copied definitions, lemmas and statement are from formal-conjectures
(Apache-2.0, The Formal Conjectures Authors).

To submit to Palomar, use the [submission form](https://submit.palomar-registry.org/).
