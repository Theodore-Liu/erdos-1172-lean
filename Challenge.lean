/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib

/-!
# Erdős Problem 1172: the Erdős-Rado instance $\omega_2 \to (\omega_1 + 1, \omega_1 + 1)^2$

Definitions and the statement `Erdos1172.erdos_rado_binary_instance` are verbatim copies from
formal-conjectures (`FormalConjectures/ErdosProblems/1172.lean`, commit `f7c94ead8e854bbbda427bf4d1238d3a6074a66a`).
Reference: <https://www.erdosproblems.com/1172>; Erdős and Rado, *A partition calculus in set
theory*, Bull. Amer. Math. Soc. 62 (1956), 427-489. The open parts of Problem 1172 are not
addressed.
-/

@[expose] public section

/-! ## Definitions

Copied verbatim from google-deepmind/formal-conjectures at commit
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a` (Apache-2.0, The Formal Conjectures Authors): `OrdinalRamsey` from
`FormalConjecturesForMathlib/SetTheory/Ordinal/PartitionRelation.lean` and `Cardinal.GCH` from
`FormalConjecturesForMathlib/SetTheory/Cardinal/ContinuumHypothesis.lean`.
-/

open Cardinal Ordinal

universe u

/--
`OrdinalRamsey α β γ` asserts the ordinal Ramsey property `α → (β, γ)²`.

It states that for any 2-coloring of the complete graph on the ordinal `α`,
one of the following must hold:
* There is a red clique which is order-isomorphic to `β` (a red `K_β`).
* There is a blue clique which is order-isomorphic to `γ` (a blue `K_γ`).
-/
def OrdinalRamsey (α β γ : Ordinal.{u}) : Prop :=
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
    (∃ s, blue.IsClique s ∧ typeLT s = γ)

namespace Cardinal

/-- The **Generalized Continuum Hypothesis**: for every ordinal `o`,
$2^{\aleph_o} = \aleph_{o+1}$. -/
def GCH : Prop := ∀ o : Ordinal.{0}, (2 : Cardinal.{0}) ^ ℵ_ o = ℵ_ (Order.succ o)

end Cardinal

open Cardinal Ordinal

namespace Erdos1172

/--
**Erdős–Rado theorem** [ErRa56] specialized under GCH:
$\omega_2 \to (\omega_1 + 1, \omega_1 + 1)^2$. Under GCH, $(2^{\aleph_0})^+ = \aleph_2$,
so the Erdős–Rado theorem at $\kappa = \aleph_0$ gives a monochromatic clique of order
type $\omega_1 + 1$ in any 2-coloring of $K_{\omega_2}$.
-/
theorem erdos_rado_binary_instance (hGCH : GCH) :
    OrdinalRamsey (ω_ 2) (ω_ 1 + 1) (ω_ 1 + 1) := by
  sorry

end Erdos1172
