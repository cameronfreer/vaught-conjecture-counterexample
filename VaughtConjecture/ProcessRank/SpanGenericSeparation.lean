/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1Span

/-!
# Separation at a top rung of the ladder, for an arbitrary finite cell type

Process rank `ω₁`, toward the span of mutual forcing `StageType.MutualForcingSpanTarget`: the
rank-separation step of the four-point tests, for an arbitrary finite type of fields `ι ⊕ ι`.

* **Separation at a top rung** (`ProcessRank.separated_of_top_rung`): labels `A` of the fields
  whose designated fields are exactly those labelled `⊤`, and ranks `r` agreeing with the rank
  vector of `A` capped at an index `j` where the positive table of `A` is `⊤`, are separated.  The
  value `⊤` occurs at a rank at most `j`
  (`ProcessRank.exists_eq_top_rankVector_le_of_posTable_eq_top`).
* **From a rank cut** (`ProcessRank.isSeparated_of_rankCut`): with the cells of a scheme read as
  the fields through a bijection (rank vectors, value tables and positive tables are invariant,
  `ProcessRank.posTable_comp_equiv`), a profile equal to the rank vector of `A` and agreeing with
  another profile up to an index where the positive table of `A` is `⊤` makes the other profile
  separated.
* **On the general ladder** (`ProcessRank.isSeparated_of_render_eq_top`): over any scheme with a
  ladder base, the rendering of the positive table of `A` for a member with the rank vector of `A`
  reads, at a ladder point, the table at its ladder index (`ProcessRank.render_ladderPt`), which is
  at most the rank cut of the two members; if it is `⊤`, the member of the ladder point is
  separated.  The upper decoder of `A` reads the rendering of the code of `A` as that of `A`
  (`ProcessRank.upperDecoderAt_render_orbitCode`).
* **The two four-point tests** (`ProcessRank.k1Member_isSeparated_of_posTable_eq_top'`,
  `ProcessRank.k2RankMember_isSeparated_of_posTable_eq_top`): the separation of the test with
  `K = 1` and the corresponding statement for `K = 2`, through the bijection of the fields with the
  attachment cells (`ProcessRank.attFieldEquiv`).

The span of mutual forcing and the general span of mutual rigidity remain open.
-/

universe u v

namespace VaughtConjecture.ProcessRank

open Finset Label

/-! ### The separation at a top rung -/

/-- **A top value of a positive table occurs below its index**: if the positive table of `A` is
`⊤` at `j`, some value `⊤` of `A` has rank at most `j`. -/
theorem exists_eq_top_rankVector_le_of_posTable_eq_top {ι : Type v} [Fintype ι]
    {A : ι → Label.{u}} {j : ℕ} (h : posTable A j = ⊤) : ∃ e, A e = ⊤ ∧ rankVector A e ≤ j := by
  classical
  unfold posTable at h
  by_cases hj : j = 0
  · rw [ite_eq_left hj] at h
    exact absurd h bot_ne_top
  rw [ite_eq_right hj] at h
  have hv : valueTable A j = ⊤ := by
    rcases le_total (valueTable A j) 1 with h1 | h1
    · rw [max_eq_right h1] at h
      exact absurd h (fun h' ↦ WithTop.coe_ne_top (WithBot.coe_injective h'))
    · rwa [max_eq_left h1] at h
  by_contra hne
  push Not at hne
  have hlt : valueTable A j < ⊤ := by
    unfold valueTable
    refine (Finset.sup_lt_iff (bot_lt_top)).mpr fun e he ↦ lt_top_iff_ne_top.mpr fun h' ↦ ?_
    exact absurd (mem_filter.mp he).2 (not_le.mpr (hne e h'))
  exact absurd hv hlt.ne

/-- **Separation at a top rung**: for labels `A` of the fields `ι ⊕ ι` whose designated fields
(for `T`) are exactly those labelled `⊤`, and ranks `r` agreeing with the rank vector of `A` capped
at an index `j` at which the positive table of `A` is `⊤`, the ranks are separated: the designated
ranks are at least the rank of `⊤`, the others the ranks of their proper labels, below it. -/
theorem separated_of_top_rung {ι : Type v} [Fintype ι] {T : Set ι}
    {A : ι ⊕ ι → Label.{u}} {r : ι ⊕ ι → ℕ} {j : ℕ}
    (hT : ∀ x, IsDesignated T x ↔ A x = ⊤) (ht : posTable A j = ⊤)
    (hr : ∀ x, min (rankVector A x) j = min (r x) j) : IsSeparated T r := by
  obtain ⟨e, he, hej⟩ := exists_eq_top_rankVector_le_of_posTable_eq_top ht
  have he0 : 0 < rankVector A e := Nat.pos_of_ne_zero fun h ↦ by
    rw [rankVector_eq_zero_iff] at h
    exact bot_ne_top (h.symm.trans he)
  intro x hx
  have hxT := (hT x).mp hx
  have hxr : rankVector A x = rankVector A e := by
    change valueRank A (A x) = valueRank A (A e)
    rw [hxT, he]
  have h := hr x
  rw [hxr, min_eq_left hej] at h
  have hle : rankVector A e ≤ r x := h.trans_le (min_le_left _ _)
  refine ⟨lt_of_lt_of_le he0 hle, fun y hy ↦ ?_⟩
  have hyr : rankVector A y < rankVector A e := by
    apply valueRank_lt_valueRank (fun hb ↦ bot_ne_top (hb.symm.trans he))
    rw [he]
    exact lt_top_iff_ne_top.mpr fun h ↦ hy ((hT y).mpr h)
  have hy' := hr y
  omega

/-! ### Labels read through a bijection of the fields with the cells -/

/-- The value rank is invariant under a bijection of the cells. -/
theorem valueRank_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : κ ≃ ι)
    (A : ι → Label.{u}) (x : Label.{u}) : valueRank (A ∘ φ) x = valueRank A x := by
  classical
  unfold valueRank
  congr 2
  ext y
  simp only [mem_image, mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨φ k, hk⟩,
    fun ⟨i, hi⟩ ↦ ⟨φ.symm i, by rw [Equiv.apply_symm_apply]; exact hi⟩⟩

/-- The rank vector is carried by a bijection of the cells. -/
theorem rankVector_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : κ ≃ ι)
    (A : ι → Label.{u}) (k : κ) : rankVector (A ∘ φ) k = rankVector A (φ k) :=
  valueRank_comp_equiv φ A (A (φ k))

/-- The value table is invariant under a bijection of the cells. -/
theorem valueTable_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : κ ≃ ι)
    (A : ι → Label.{u}) (i : ℕ) : valueTable (A ∘ φ) i = valueTable A i := by
  classical
  unfold valueTable
  refine le_antisymm (Finset.sup_le fun k hk ↦ ?_) (Finset.sup_le fun e he ↦ ?_)
  · refine Finset.le_sup (f := A) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    have := (mem_filter.mp hk).2
    rwa [Function.comp_apply, valueRank_comp_equiv] at this
  · refine (le_of_eq ?_).trans (Finset.le_sup (f := A ∘ φ)
      (mem_filter.mpr ⟨mem_univ (φ.symm e), ?_⟩))
    · simp only [Function.comp_apply, Equiv.apply_symm_apply]
    · rw [Function.comp_apply, Equiv.apply_symm_apply, valueRank_comp_equiv]
      exact (mem_filter.mp he).2

/-- The positive table is invariant under a bijection of the cells. -/
theorem posTable_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : κ ≃ ι)
    (A : ι → Label.{u}) (i : ℕ) : posTable (A ∘ φ) i = posTable A i := by
  unfold posTable
  rw [valueTable_comp_equiv]

/-! ### The separation from a rank cut -/

/-- **Separation from a rank cut**: for labels `A` of the cells, read on the fields `ι ⊕ ι` through
a bijection `φ`, whose designated fields are those labelled `⊤`, a profile `pa` equal to the rank
vector of `A`, and an index `j` at which the positive table of `A` is `⊤` and up to which `pa`
agrees with a profile `pm` (`j` at most their rank cut), the profile `pm` is separated on the
fields. -/
theorem isSeparated_of_rankCut {ι κ : Type*} [Finite ι] [Fintype κ] {T : Set ι}
    (φ : ι ⊕ ι ≃ κ) {A : κ → Label.{u}} (hT : ∀ x, IsDesignated T x ↔ A (φ x) = ⊤)
    {pa pm : κ → ℕ} (ha : ∀ d, pa d = rankVector A d) {H j : ℕ} (hj : j ≤ rankCut H pa pm)
    (htop : posTable A j = ⊤) : IsSeparated T fun x ↦ pm (φ x) := by
  have := Fintype.ofFinite ι
  refine separated_of_top_rung (A := A ∘ φ) hT (by rw [posTable_comp_equiv]; exact htop)
    fun x ↦ ?_
  rw [rankVector_comp_equiv, ← ha]
  exact ((rankAgree_rankCut H pa pm).mono hj) (φ x)

/-! ### The general ladder -/

section Ladder

variable {n : ℕ} {S : Scheme.{u} n} {Q : Type} [Fintype Q] {H : ℕ} {prof : Q → Fin S.card → ℕ}

/-- **The rendering at a ladder point**: the rendering of a table for a member reads, at a ladder
point `p`, the table at the ladder index of the member at `p`. -/
theorem render_ladderPt (a : Q) (f : ℕ → Label.{u}) (p : Scheme.LadderPt S Q H) :
    Scheme.render S H prof a f (Fin.natAdd _ (Scheme.ladderEquiv S Q H p)) =
      f (ladderIndex H prof Prod.fst (Scheme.ladderCeil prof) a p) := by
  rw [Scheme.render_natAdd, Scheme.baseIndex_natAdd, Equiv.symm_apply_apply]

/-- **Decoding the rendering of the code**: at a grade `k ≥ 2`, for a state `A` with values
self-visible at `1` and some value other than `⊥`, the upper decoder of `A` reads the rendering of
the positive table of the orbit code of `A` as the rendering of the positive table of `A`
(`Label.upperDecoderAt_posTable_orbitCode`). -/
theorem upperDecoderAt_render_orbitCode {k K B : ℕ} (hk : 2 ≤ k) {A : Fin S.card → Label.{u}}
    (hv1 : ∀ d, IsSelfVisible 1 (A d)) (hpos : ∃ d, A d ≠ ⊥) (a : Q)
    (p : Scheme.LadderPt S Q H) :
    upperDecoderAt k K B A (Scheme.render S H prof a (posTable (orbitCode k A))
        (Fin.natAdd _ (Scheme.ladderEquiv S Q H p))) =
      Scheme.render S H prof a (posTable A) (Fin.natAdd _ (Scheme.ladderEquiv S Q H p)) := by
  rw [render_ladderPt, render_ladderPt]
  exact Label.upperDecoderAt_posTable_orbitCode hk hv1 hpos _

/-- **Separation at a top ladder point**: in the ladder base over a scheme `S` whose cells are the
fields `ι ⊕ ι` through a bijection `φ`, let `A` label the cells with designated fields exactly
those labelled `⊤`, and let `a` be a member with the rank vector of `A`.  If the rendering of the
positive table of `A` for `a` is `⊤` at a ladder point `p`, the member of `p` is separated on the
fields: its index is at most the rank cut of `a` and the member of `p`. -/
theorem isSeparated_of_render_eq_top {ι : Type*} [Finite ι] {T : Set ι}
    (φ : ι ⊕ ι ≃ Fin S.card) {A : Fin S.card → Label.{u}}
    (hT : ∀ x, IsDesignated T x ↔ A (φ x) = ⊤) {a : Q} (ha : ∀ d, prof a d = rankVector A d)
    (p : Scheme.LadderPt S Q H)
    (htop : Scheme.render S H prof a (posTable A) (Fin.natAdd _ (Scheme.ladderEquiv S Q H p)) = ⊤) :
    IsSeparated T fun x ↦ prof p.1 (φ x) := by
  rw [render_ladderPt] at htop
  exact isSeparated_of_rankCut φ hT ha (min_le_left _ _) htop

end Ladder

/-! ### The two four-point tests -/

/-- The fields of the attachment and its cells. -/
def attFieldEquiv : Fin 4 ⊕ Fin 4 ≃ Fin k2AttachmentBase.{u}.S.card where
  toFun := attField
  invFun := fieldOf
  left_inv := fieldOf_attField
  right_inv := attField_fieldOf

/-- **The separation of the test with `K = 1` from the generic one**: the statement of
`ProcessRank.k1Member_isSeparated_of_posTable_eq_top`, through `ProcessRank.isSeparated_of_rankCut`
with the bijection of the fields with the attachment cells. -/
theorem k1Member_isSeparated_of_posTable_eq_top' {mA m : K1Member.{u}}
    (hmA : ∀ d, k1Prof mA d = rankVector (fun e ↦ k1AttLabel.{u} e) d) {j : ℕ}
    (hj : j ≤ rankCut 8 (k1Prof mA) (k1Prof m))
    (htop : posTable (fun e ↦ k1AttLabel.{u} e) j = ⊤) :
    IsSeparated k1Tops fun x ↦ m.ranks x := by
  have h := isSeparated_of_rankCut (T := k1Tops) attFieldEquiv.{u}
    (A := fun e ↦ k1AttLabel.{u} e)
    (fun _ ↦ ⟨fun hx ↦ k1AttLabel_attField_of_isDesignated hx,
      fun hx ↦ by_contra fun hn ↦ (k1AttLabel_attField_lt_top hn).ne hx⟩) hmA hj htop
  convert h using 2
  exact (k1Prof_attField m _).symm

/-- **The corresponding separation for the test with `K = 2`**: for rank members `a` with the rank
vector of the labels `k2Left`, `k2Right` of the attachment and `m`, and an index `j` up to their
rank cut at which the positive table of these labels is `⊤`, the rank vector of `m` is separated on
the fields for the top cells `{c₀, c₀₁, a}`. -/
theorem k2RankMember_isSeparated_of_posTable_eq_top
    {a m : Scheme.RankMember k2AttachmentBase.{u}.S 8}
    (ha : ∀ d, Scheme.rankProf k2AttachmentBase.S 8 a d =
      rankVector (fun e ↦ k2AttLabel.{u} e) d) {j : ℕ}
    (hj : j ≤ rankCut 8 (Scheme.rankProf k2AttachmentBase.S 8 a)
      (Scheme.rankProf k2AttachmentBase.S 8 m))
    (htop : posTable (fun e ↦ k2AttLabel.{u} e) j = ⊤) :
    IsSeparated k2Tops fun x ↦ Scheme.rankProf k2AttachmentBase.S 8 m (attField x) :=
  isSeparated_of_rankCut (T := k2Tops) attFieldEquiv.{u} (A := fun e ↦ k2AttLabel.{u} e)
    (fun _ ↦ ⟨fun hx ↦ k2AttLabel_attField_of_isDesignated hx,
      fun hx ↦ by_contra fun hn ↦ k2AttLabel_attField_of_not_isDesignated hn hx⟩) ha hj htop

end VaughtConjecture.ProcessRank
