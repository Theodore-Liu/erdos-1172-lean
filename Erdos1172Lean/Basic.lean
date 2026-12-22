/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib
public import Erdos1172Lean.Defs
public import Erdos1172Lean.FCApi

@[expose] public section

open Cardinal Set
open scoped Classical

namespace ErdosRadoF

universe u

section Seq

variable {X : Type u} [LinearOrder X] [WellFoundedLT X]
variable {W : Type u} [LinearOrder W] [WellFoundedLT W]
variable (c : X → X → Bool) (δ : X)

/-- Candidates for the `w`-th term, given the earlier terms `prev`. -/
def cand (w : W) (prev : ∀ v, v < w → X) : Set X :=
  {x | x ≤ δ ∧ ∀ v (hv : v < w), prev v hv < x ∧ c x (prev v hv) = c δ (prev v hv)}

/-- One step of the greedy construction: the least candidate, or `δ` if there is none. -/
noncomputable def step (w : W) (prev : ∀ v, v < w → X) : X :=
  if h : (cand c δ w prev).Nonempty then (wellFounded_lt (α := X)).min _ h else δ

/-- The greedy sequence attached to the top point `δ`. -/
noncomputable def seq : W → X := (wellFounded_lt (α := W)).fix (step c δ)

/-- The candidate set at stage `w` for the actual sequence. -/
def S (w : W) : Set X :=
  {x | x ≤ δ ∧ ∀ v, v < w → seq c δ v < x ∧ c x (seq c δ v) = c δ (seq c δ v)}

lemma seq_eq (w : W) :
    seq c δ w = if h : (S c δ w).Nonempty then (wellFounded_lt (α := X)).min _ h else δ := by
  rw [seq, WellFounded.fix_eq]
  rfl

lemma self_mem_S {w : W} (hw : ∀ v, v < w → seq c δ v < δ) : δ ∈ S c δ w :=
  ⟨le_rfl, fun v hv => ⟨hw v hv, rfl⟩⟩

lemma seq_mem_S {w : W} (hw : ∀ v, v < w → seq c δ v < δ) : seq c δ w ∈ S c δ w := by
  have h : (S c δ w).Nonempty := ⟨δ, self_mem_S c δ hw⟩
  rw [seq_eq, dite_eq_left_of_eq_true (eq_true h)]
  exact WellFounded.min_mem _ _ h

lemma seq_le_of_mem {w : W} {x : X} (hx : x ∈ S c δ w) : seq c δ w ≤ x := by
  have h : (S c δ w).Nonempty := ⟨x, hx⟩
  rw [seq_eq, dite_eq_left_of_eq_true (eq_true h)]
  exact WellFounded.min_le _ hx

/-- Two top points `δ ≤ δ'` whose sequences see the same colour pattern before `ζ` have the same
sequence up to `ζ`. -/
lemma seq_agree {δ δ' : X} (hδ : δ ≤ δ') {ζ : W}
    (hlt : ∀ v, v < ζ → seq c δ v < δ)
    (hpat : ∀ v, v < ζ → c δ (seq c δ v) = c δ' (seq c δ' v)) :
    ∀ w, w ≤ ζ → seq c δ w = seq c δ' w := by
  intro w
  induction w using WellFoundedLT.induction with
  | _ w IH =>
  intro hw
  have IH' : ∀ v, v < w → seq c δ v = seq c δ' v := fun v hv => IH v hv (hv.le.trans hw)
  have hlt' : ∀ v, v < w → seq c δ v < δ := fun v hv => hlt v (lt_of_lt_of_le hv hw)
  have hpat' : ∀ v, v < w → c δ (seq c δ v) = c δ' (seq c δ' v) :=
    fun v hv => hpat v (lt_of_lt_of_le hv hw)
  -- `δ` is a candidate for `δ'` at stage `w`
  have hδ' : δ ∈ S c δ' w := by
    refine ⟨hδ, fun v hv => ?_⟩
    rw [← IH' v hv]
    refine ⟨hlt' v hv, ?_⟩
    have := hpat' v hv
    rwa [← IH' v hv] at this
  have hm' : seq c δ' w ∈ S c δ' w := by
    have h : (S c δ' w).Nonempty := ⟨δ, hδ'⟩
    rw [seq_eq c δ' w, dite_eq_left_of_eq_true (eq_true h)]
    exact WellFounded.min_mem _ _ h
  have hm'le : seq c δ' w ≤ δ := seq_le_of_mem c δ' hδ'
  -- so it is a candidate for `δ`
  have hmS : seq c δ' w ∈ S c δ w := by
    refine ⟨hm'le, fun v hv => ?_⟩
    obtain ⟨h1, h2⟩ := hm'.2 v hv
    rw [IH' v hv]
    refine ⟨h1, ?_⟩
    rw [h2, ← hpat' v hv, IH' v hv]
  have hs : seq c δ w ∈ S c δ w := seq_mem_S c δ hlt'
  have hsS' : seq c δ w ∈ S c δ' w := by
    refine ⟨hs.1.trans hδ, fun v hv => ?_⟩
    obtain ⟨h1, h2⟩ := hs.2 v hv
    rw [← IH' v hv]
    refine ⟨h1, ?_⟩
    rw [h2, hpat' v hv, IH' v hv]
  exact le_antisymm (seq_le_of_mem c δ hmS) (seq_le_of_mem c δ' hsS')

/-- `δ` is long if its greedy sequence never reaches `δ`. -/
def IsLong : Prop := ∀ w : W, seq c δ w < δ

/-- The first stage at which a non-long sequence reaches its top point. -/
noncomputable def zeta (h : ¬ IsLong (W := W) c δ) : W :=
  (wellFounded_lt (α := W)).min {w | ¬ seq c δ w < δ} (by
    simpa [IsLong, Set.Nonempty] using h)

lemma lt_of_lt_zeta (h : ¬ IsLong (W := W) c δ) {v : W} (hv : v < zeta c δ h) :
    seq c δ v < δ := by
  by_contra hc
  exact WellFounded.not_lt_min (wellFounded_lt (α := W)) {w | ¬ seq c δ w < δ} hc hv

lemma seq_zeta (h : ¬ IsLong (W := W) c δ) : seq c δ (zeta c δ h) = δ := by
  have hmem := seq_mem_S c δ (fun v hv => lt_of_lt_zeta c δ h hv)
  have hnot : ¬ seq c δ (zeta c δ h) < δ := WellFounded.min_mem _ {w | ¬ seq c δ w < δ} _
  exact le_antisymm hmem.1 (not_lt.mp hnot)

/-- The code of a non-long top point: its stopping stage and the colour pattern before it. -/
noncomputable def code (h : ¬ IsLong (W := W) c δ) : Σ w : W, ({v : W // v < w} → Bool) :=
  ⟨zeta c δ h, fun v => c δ (seq c δ v.1)⟩

/-- Non-dependent evaluation of a code. -/
def evalCode (p : Σ w : W, ({v : W // v < w} → Bool)) (v : W) : Bool :=
  if hv : v < p.1 then p.2 ⟨v, hv⟩ else false

lemma code_inj_aux {δ δ' : X} (hδ : δ ≤ δ') (h : ¬ IsLong (W := W) c δ)
    (h' : ¬ IsLong (W := W) c δ') (he : code c δ h = code c δ' h') : δ = δ' := by
  have hz : zeta c δ h = zeta c δ' h' := congrArg Sigma.fst he
  have hev := congrArg evalCode he
  have hpat : ∀ v, v < zeta c δ h → c δ (seq c δ v) = c δ' (seq c δ' v) := by
    intro v hv
    have := congrFun hev v
    have hv' : v < zeta c δ' h' := hz ▸ hv
    simpa [evalCode, code, hv, hv'] using this
  have hag := seq_agree c hδ (fun v hv => lt_of_lt_zeta c δ h hv) hpat (zeta c δ h) le_rfl
  rw [seq_zeta c δ h, hz, seq_zeta c δ' h'] at hag
  exact hag

lemma code_inj {δ δ' : X} (h : ¬ IsLong (W := W) c δ)
    (h' : ¬ IsLong (W := W) c δ') (he : code c δ h = code c δ' h') : δ = δ' := by
  rcases le_total δ δ' with hδ | hδ
  · exact code_inj_aux c hδ h h' he
  · exact (code_inj_aux c hδ h' h he.symm).symm

lemma mk_code_le (hW : #W ≤ ℵ_ 1) (hseg : ∀ w : W, #{v : W // v < w} ≤ ℵ₀)
    (hCH : (2 : Cardinal.{u}) ^ ℵ₀ ≤ ℵ_ 1) :
    #(Σ w : W, ({v : W // v < w} → Bool)) ≤ ℵ_ 1 := by
  rw [mk_sigma]
  calc sum (fun w : W => #({v : W // v < w} → Bool))
      ≤ sum (fun _ : W => (ℵ_ 1 : Cardinal.{u})) := by
        refine sum_le_sum _ _ fun w => ?_
        rw [mk_arrow, mk_bool, lift_uzero, lift_ofNat]
        exact (power_le_power_left two_ne_zero (hseg w)).trans hCH
    _ = #W * ℵ_ 1 := sum_const' _ _
    _ ≤ ℵ_ 1 * ℵ_ 1 := by gcongr
    _ = ℵ_ 1 := mul_eq_self (aleph0_le_aleph 1)

theorem exists_long (hX : ℵ_ 1 < #X) (hW : #W ≤ ℵ_ 1)
    (hseg : ∀ w : W, #{v : W // v < w} ≤ ℵ₀) (hCH : (2 : Cardinal.{u}) ^ ℵ₀ ≤ ℵ_ 1) :
    ∃ δ : X, IsLong (W := W) c δ := by
  by_contra hno
  have hno' : ∀ δ : X, ¬ IsLong (W := W) c δ := fun δ hl => hno ⟨δ, hl⟩
  have hinj : Function.Injective (fun δ : X => code c δ (hno' δ)) :=
    fun δ δ' he => code_inj c (hno' δ) (hno' δ') he
  have := (mk_le_of_injective hinj).trans (mk_code_le hW hseg hCH)
  exact absurd hX (not_lt.mpr this)

end Seq

section Main

open Ordinal

lemma ch_lift (hGCH : GCH) : (2 : Cardinal.{u}) ^ ℵ₀ ≤ ℵ_ 1 := by
  have h0 : (2 : Cardinal.{0}) ^ ℵ₀ = ℵ_ 1 := Cardinal.CH_iff.mp hGCH.toCH
  have h := congrArg Cardinal.lift.{u} h0
  rw [lift_power, Cardinal.lift_ofNat, lift_aleph0, lift_aleph, Ordinal.lift_one] at h
  exact h.le

theorem main (hCH : (2 : Cardinal.{u}) ^ ℵ₀ ≤ ℵ_ 1) :
    OrdinalRamsey.{u} (ω_ 2) (ω_ 1 + 1) (ω_ 1 + 1) := by
  intro red blue hcb
  let c : (ω_ 2 : Ordinal.{u}).ToType → (ω_ 2 : Ordinal.{u}).ToType → Bool :=
    fun x y => decide (red.Adj x y)
  have hcs : ∀ x y, c x y = c y x := fun x y => by simp [c, red.adj_comm]
  have hX : ℵ_ 1 < #(ω_ 2 : Ordinal.{u}).ToType := by
    rw [mk_toType, Ordinal.card_omega]; exact aleph_lt_aleph.2 (by norm_num)
  have hW : #(ω_ 1 : Ordinal.{u}).ToType = ℵ_ 1 := by rw [mk_toType, Ordinal.card_omega]
  have hseg : ∀ w : (ω_ 1 : Ordinal.{u}).ToType,
      #{v : (ω_ 1 : Ordinal.{u}).ToType // v < w} ≤ ℵ₀ := by
    intro w
    have h1 := Ordinal.card_typein (r := (· < · : (ω_ 1 : Ordinal.{u}).ToType → _ → Prop)) w
    have h2 := typein_lt_type (· < · : (ω_ 1 : Ordinal.{u}).ToType → _ → Prop) w
    have h3 : type (· < · : (ω_ 1 : Ordinal.{u}).ToType → _ → Prop) = ω_ 1 := type_toType _
    have h4 := lt_ord.mp (lt_of_lt_of_eq (lt_of_lt_of_eq h2 h3) (ord_aleph 1).symm)
    rw [← succ_aleph0] at h4
    rw [← h1]
    exact Order.lt_succ_iff.mp h4
  obtain ⟨δ, hδ⟩ := exists_long (W := (ω_ 1 : Ordinal.{u}).ToType) c hX hW.le hseg hCH
  have hspec : ∀ w : (ω_ 1 : Ordinal.{u}).ToType, ∀ v, v < w →
      seq c δ v < seq c δ w ∧ c (seq c δ w) (seq c δ v) = c δ (seq c δ v) :=
    fun w => (seq_mem_S c δ (fun v _ => hδ v)).2
  have hmono : StrictMono (seq c δ) := fun v w h => (hspec w v h).1
  obtain ⟨b, hb⟩ : ∃ b : Bool,
      ℵ₀ < #{v : (ω_ 1 : Ordinal.{u}).ToType // c δ (seq c δ v) = b} := by
    by_contra hcon
    push_neg at hcon
    have hle : #(ω_ 1 : Ordinal.{u}).ToType ≤ ℵ₀ := by
      have hu : (Set.univ : Set (ω_ 1 : Ordinal.{u}).ToType) =
          {v | c δ (seq c δ v) = true} ∪ {v | c δ (seq c δ v) = false} := by
        ext v; cases c δ (seq c δ v) <;> simp
      rw [← mk_univ, hu]
      refine (mk_union_le _ _).trans ?_
      have := add_le_add (hcon true) (hcon false)
      rw [aleph0_add_aleph0] at this
      exact this
    rw [hW] at hle
    exact absurd aleph0_lt_aleph_one (not_lt.mpr hle)
  let T := {v : (ω_ 1 : Ordinal.{u}).ToType // c δ (seq c δ v) = b}
  have hT : type (· < · : T → T → Prop) = ω_ 1 := by
    apply le_antisymm
    · have h3 : type (· < · : (ω_ 1 : Ordinal.{u}).ToType → _ → Prop) = ω_ 1 := type_toType _
      exact (type_le_iff'.2 ⟨(OrderEmbedding.subtype _).ltEmbedding⟩).trans_eq h3
    · refine (ord_aleph 1).symm.trans_le (ord_le.2 ?_)
      exact (succ_aleph0.symm.trans_le (Order.succ_le_of_lt hb)).trans_eq (card_type _).symm
  let e : T ⊕ PUnit.{u+1} → (ω_ 2 : Ordinal.{u}).ToType :=
    fun a => Sum.elim (fun t => seq c δ t.1) (fun _ => δ) a
  have he : ∀ a a', Sum.Lex (· < ·) (· < ·) a a' → e a < e a' := by
    rintro (a|a) (a'|a') h
    · have h' : a < a' := Sum.lex_inl_inl.mp h
      exact hmono (show a.1 < a'.1 from h')
    · exact hδ a.1
    · exact absurd h Sum.lex_inr_inl
    · exact absurd (Sum.lex_inr_inr.mp h) (lt_irrefl _)
  have hiff : ∀ a a', e a < e a' ↔ Sum.Lex (· < ·) (· < ·) a a' := by
    intro a a'
    refine ⟨fun h => ?_, he a a'⟩
    rcases trichotomous_of (Sum.Lex (· < · : T → T → Prop) (· < · : PUnit.{u+1} → PUnit.{u+1} → Prop)) a a'
      with h1 | h1 | h1
    · exact h1
    · subst h1; exact absurd h (lt_irrefl _)
    · exact absurd (he _ _ h1) (not_lt.mpr h.le)
  have hinj : Function.Injective e := by
    intro a a' h
    rcases trichotomous_of (Sum.Lex (· < · : T → T → Prop) (· < · : PUnit.{u+1} → PUnit.{u+1} → Prop)) a a'
      with h1 | h1 | h1
    · exact absurd h (he _ _ h1).ne
    · exact h1
    · exact absurd h (he _ _ h1).ne'
  let iso : Sum.Lex (· < · : T → T → Prop) (· < · : PUnit.{u+1} → PUnit.{u+1} → Prop) ≃r
      (· < · : Set.range e → Set.range e → Prop) :=
    { toEquiv := Equiv.ofInjective e hinj
      map_rel_iff' := fun {a a'} => (hiff a a') }
  have htype : typeLT (Set.range e) = ω_ 1 + 1 := by
    have h := RelIso.ordinalType_congr iso
    have h2 : typeLT (Set.range e) =
        type (· < · : T → T → Prop) + type (· < · : PUnit.{u+1} → PUnit.{u+1} → Prop) :=
      h.symm.trans (type_sum_lex _ _)
    rw [h2, hT, type_eq_one_of_unique]
  have key : ∀ a a', Sum.Lex (· < · : T → T → Prop) (· < · : PUnit.{u+1} → PUnit.{u+1} → Prop) a a' →
      c (e a) (e a') = b := by
    rintro (t|u) (t'|u') h
    · have h' : t < t' := Sum.lex_inl_inl.mp h
      have htt : t.1 < t'.1 := h'
      show c (seq c δ t.1) (seq c δ t'.1) = b
      rw [hcs, (hspec t'.1 t.1 htt).2]
      exact t.2
    · show c (seq c δ t.1) δ = b
      rw [hcs]
      exact t.2
    · exact absurd h Sum.lex_inr_inl
    · exact absurd (Sum.lex_inr_inr.mp h) (lt_irrefl _)
  have hcol : ∀ a a', a ≠ a' → c (e a) (e a') = b := by
    intro a a' hne
    rcases trichotomous_of (Sum.Lex (· < · : T → T → Prop) (· < · : PUnit.{u+1} → PUnit.{u+1} → Prop)) a a'
      with h1 | h1 | h1
    · exact key a a' h1
    · exact absurd h1 hne
    · rw [hcs]; exact key a' a h1
  rcases Bool.eq_false_or_eq_true b with hbv | hbv
  · refine Or.inl ⟨Set.range e, ?_, htype⟩
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ hne
    have h1 := hcol a a' (fun h => hne (h ▸ rfl))
    rw [hbv] at h1
    simpa [c] using h1
  · refine Or.inr ⟨Set.range e, ?_, htype⟩
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ hne
    have h1 := hcol a a' (fun h => hne (h ▸ rfl))
    rw [hbv] at h1
    have hnr : ¬ red.Adj (e a) (e a') := by simpa [c] using h1
    have hsup : (red ⊔ blue).Adj (e a) (e a') := by
      rw [hcb.sup_eq_top]; simpa using hne
    exact ((SimpleGraph.sup_adj red blue _ _).mp hsup).resolve_left hnr

/-- **Erdős–Rado at `κ = ℵ₀`** under GCH: `ω₂ → (ω₁ + 1, ω₁ + 1)²`. -/
theorem erdos_rado_binary_instance' (hGCH : GCH) :
    OrdinalRamsey.{u} (ω_ 2) (ω_ 1 + 1) (ω_ 1 + 1) :=
  main (ch_lift hGCH)

end Main

end ErdosRadoF
