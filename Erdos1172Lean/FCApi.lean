/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib
public import Erdos1172Lean.Defs

/-!
# Library API from formal-conjectures

`Cardinal.CH`, `Cardinal.CH_iff` and `Cardinal.GCH.toCH`, copied verbatim from formal-conjectures
`FormalConjecturesForMathlib/SetTheory/Cardinal/ContinuumHypothesis.lean` at commit
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a` (Apache-2.0, The Formal Conjectures Authors).
-/

@[expose] public section

namespace Cardinal

/-- The **Continuum Hypothesis**: $\mathfrak{c} = \aleph_1$. -/
def CH : Prop := (𝔠 : Cardinal.{0}) = ℵ_ 1

/-- The Continuum Hypothesis, unfolded to the power form $2^{\aleph_0} = \aleph_1$. -/
theorem CH_iff : CH ↔ (2 : Cardinal.{0}) ^ ℵ₀ = ℵ_ 1 := by
  rw [two_power_aleph0]
  exact Iff.rfl

/-- GCH implies CH: apply GCH at `o = 0` and use `ℵ_ (Order.succ 0) = ℵ_ 1`. -/
theorem GCH.toCH (h : GCH) : CH := by
  unfold GCH at h
  unfold CH
  have h0 := h 0
  simpa [Cardinal.aleph_zero, zero_add, two_power_aleph0] using h0

end Cardinal
