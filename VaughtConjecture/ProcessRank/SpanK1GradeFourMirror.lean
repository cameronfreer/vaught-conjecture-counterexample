/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1GradeFourType

/-!
# The mirror conditions of the grade-four scheme of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: the premises of the mirror theorem
`ProcessRank.MirrorAttachment.cappedLift_mirror_mixed` for the grade-four scheme
`ProcessRank.k1Grade4`, over the restricted rank members, one grade above
`ProcessRank.k1Grade3_cappedLift_mirror_mixed`.

* **The cells of full scope** are old cells at the same graded index in the grade-three scheme, or
  grade-four controllers (`ProcessRank.k1Grade4_full_cases`).
* **The three controller conditions** (`ProcessRank.k1Grade4_hreadMember`,
  `ProcessRank.k1Grade4_hshadow`, `ProcessRank.k1Grade4_htwinAbove`): at an old controller they are
  those of the grade-three scheme; at a grade-four controller they are the conditions of the section
  of its state (`ProcessRank.k1Sec4_readMember`, `ProcessRank.k1Sec4_shadow`,
  `ProcessRank.k1Sec4_twinAbove`).  For the shadow and the twin the attachment cells have grade at
  most two, so the grade of the witness is two.
* **The other premises** and **the application** (`ProcessRank.k1Grade4_cappedLift_mirror_mixed`)
  of the mirror theorem through the grade four, for any placement of the cells of full scope at the
  larger face.

The mixed-face lifts of the mirrored grade-four scheme are not assembled here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

set_option quotPrecheck false in
/-- The index of a ladder point for a member. -/
local notation "idx" => ladderIndex 8 k1Prof Prod.fst (Scheme.ladderCeil k1Prof)

/-- The ladder points of the grade-four scheme. -/
noncomputable abbrev k1Lad4 (v : Scheme.LadderPt k2AttachmentBase.{u}.S K1Member.{u} 8) :
    Fin k1Grade4.{u}.card :=
  Fin.castAdd _ (k1Lad3 v)

/-! ### Graded indices and rows of old cells -/

/-- Old cells of the grade-four scheme read old cells as in the grade-three scheme. -/
theorem k1Grade4_rowAt_castAdd_castAdd (a d : Fin k1Grade3.{u}.card) :
    k1Grade4.{u}.rowAt (Fin.castAdd _ a) (Fin.castAdd _ d) = k1Grade3.{u}.rowAt a d :=
  Scheme.rowAt_appendFullCells_castAdd _ _

/-- Old cells of the grade-four scheme keep their graded indices. -/
theorem k1Grade4_gradedIndex_castAdd (z : Fin k1Grade3.{u}.card) :
    k1Grade4.{u}.toCellScheme.gradedIndex (Fin.castAdd _ z) =
      k1Grade3.{u}.toCellScheme.gradedIndex z :=
  Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ z

/-- The grade-four controllers lie at `(univ, 4)`. -/
theorem k1Grade4_gradedIndex_natAdd (i : Fin k1Cat4.{u}.card) :
    k1Grade4.{u}.toCellScheme.gradedIndex (Fin.natAdd _ i) = ((univ : Finset (Fin 4)), 4) :=
  Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i

/-- **The cells of full scope of the grade-four scheme**: old cells, at the same graded index in
the grade-three scheme, or grade-four controllers, at the grade four. -/
theorem k1Grade4_full_cases {f : Fin k1Grade4.{u}.card} {K : ℕ}
    (hf : k1Grade4.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), K)) :
    (∃ g, f = Fin.castAdd _ g ∧
        k1Grade3.{u}.toCellScheme.gradedIndex g = ((univ : Finset (Fin 4)), K)) ∨
      K = 4 ∧ ∃ i, f = Fin.natAdd _ i := by
  induction f using Fin.addCases with
  | left g => exact .inl ⟨g, rfl, (k1Grade4_gradedIndex_castAdd g).symm.trans hf⟩
  | right i =>
    exact .inr ⟨(congrArg Prod.snd ((k1Grade4_gradedIndex_natAdd i).symm.trans hf)).symm, i, rfl⟩

/-! ### The three controller conditions -/

/-- **The one-member reading** (`hreadMember`) on the grade-four scheme. -/
theorem k1Grade4_hreadMember : ∀ (f : Fin k1Grade4.{u}.card) K,
    k1Grade4.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), K) → 2 ≤ K →
      ∃ (b : K1Member.{u}) (Φ : ℕ → Label.{u}), Monotone Φ ∧ Φ 0 = ⊥ ∧
        (∀ v, k1Grade4.{u}.rowAt f (k1Lad4 v) = Φ (idx b v)) ∧
        ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e ≤ K →
          k1Grade4.{u}.rowAt f (k1Att4 e) = Φ (k1Prof b e) := by
  intro f K hf hK
  rcases k1Grade4_full_cases hf with ⟨g, rfl, hg⟩ | ⟨rfl, i, rfl⟩
  · obtain ⟨b, Φ, hΦ, hΦ0, hl, ha⟩ := k1Grade3_hreadMember g K hg hK
    exact ⟨b, Φ, hΦ, hΦ0, fun v ↦ (k1Grade4_rowAt_castAdd_castAdd _ _).trans (hl v),
      fun e he ↦ (k1Grade4_rowAt_castAdd_castAdd _ _).trans (ha e he)⟩
  · obtain ⟨b, Φ, hΦ, hΦ0, hl, ha⟩ := k1Sec4_readMember (k1Cat4.equivFin.symm i).2
    exact ⟨b, Φ, hΦ, hΦ0, fun v ↦ (k1Grade4_rowAt_natAdd_castAdd i _).trans (hl v),
      fun e _ ↦ (k1Grade4_rowAt_natAdd_castAdd i _).trans (ha e)⟩

/-- **The common shadow** (`hshadow`) on the grade-four scheme: the attachment cells have grade at
most two, so the second cell is an old grade-two controller; the first is an old controller or a
grade-four one, read through the section of its state. -/
theorem k1Grade4_hshadow : ∀ (f u : Fin k1Grade4.{u}.card) K k,
    k1Grade4.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), K) →
    k1Grade4.{u}.toCellScheme.gradedIndex u = ((univ : Finset (Fin 4)), k) → 2 ≤ k → k ≤ K →
    ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e = k → ∃ v,
      k1Grade4.{u}.rowAt u (k1Lad4 v) = k1Grade4.{u}.rowAt u (k1Att4 e) ∧
        min (k1Grade4.{u}.rowAt f (k1Lad4 v)) (k1Grade4.{u}.rowAt f u) =
          min (k1Grade4.{u}.rowAt f (k1Att4 e)) (k1Grade4.{u}.rowAt f u) := by
  intro f u K k hf hu hk2 hkK e he
  obtain rfl : k = 2 := le_antisymm (he ▸ k2Att_grade_le e) hk2
  obtain ⟨u', rfl, hu'⟩ : ∃ u', u = Fin.castAdd _ u' ∧
      k1Grade3.{u}.toCellScheme.gradedIndex u' = ((univ : Finset (Fin 4)), 2) := by
    rcases k1Grade4_full_cases hu with h | ⟨h, -⟩
    · exact h
    · omega
  rcases k1Grade4_full_cases hf with ⟨f', rfl, hf'⟩ | ⟨-, i, rfl⟩
  · obtain ⟨v, h1, h2⟩ := k1Grade3_hshadow f' u' K 2 hf' hu' hk2 hkK e he
    refine ⟨v, ?_, ?_⟩
    · rw [k1Grade4_rowAt_castAdd_castAdd, k1Grade4_rowAt_castAdd_castAdd]
      exact h1
    · rw [k1Grade4_rowAt_castAdd_castAdd, k1Grade4_rowAt_castAdd_castAdd,
        k1Grade4_rowAt_castAdd_castAdd]
      exact h2
  · obtain ⟨v, h1, h2⟩ := k1Sec4_shadow (k1Cat4.equivFin.symm i).2 u' 2 hu' le_rfl (by omega) e he
    refine ⟨v, ?_, ?_⟩
    · rw [k1Grade4_rowAt_castAdd_castAdd, k1Grade4_rowAt_castAdd_castAdd]
      exact h1
    · rw [k1Grade4_rowAt_natAdd_castAdd, k1Grade4_rowAt_natAdd_castAdd,
        k1Grade4_rowAt_natAdd_castAdd]
      exact h2

/-- **The twin above** (`htwinAbove`) on the grade-four scheme: the attachment cells have grade at
most two, and the twin is an old grade-two controller. -/
theorem k1Grade4_htwinAbove : ∀ (f : Fin k1Grade4.{u}.card) K k,
    k1Grade4.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), K) →
    2 ≤ k → k ≤ K → ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e = k →
      ∃ et, k1Grade4.{u}.toCellScheme.gradedIndex et = ((univ : Finset (Fin 4)), k) ∧
        k1Grade4.{u}.rowAt f (k1Att4 e) ≤ k1Grade4.{u}.rowAt f et := by
  intro f K k hf hk2 hkK e he
  obtain rfl : k = 2 := le_antisymm (he ▸ k2Att_grade_le e) hk2
  rcases k1Grade4_full_cases hf with ⟨f', rfl, hf'⟩ | ⟨-, i, rfl⟩
  · obtain ⟨et, het, hle⟩ := k1Grade3_htwinAbove f' K 2 hf' hk2 hkK e he
    refine ⟨Fin.castAdd _ et, (k1Grade4_gradedIndex_castAdd et).trans het, ?_⟩
    rw [k1Grade4_rowAt_castAdd_castAdd, k1Grade4_rowAt_castAdd_castAdd]
    exact hle
  · obtain ⟨et, het, hle⟩ := k1Sec4_twinAbove (k1Cat4.equivFin.symm i).2 2 hk2 (by omega) e he
    refine ⟨Fin.castAdd _ et, (k1Grade4_gradedIndex_castAdd et).trans het, ?_⟩
    rw [k1Grade4_rowAt_natAdd_castAdd, k1Grade4_rowAt_natAdd_castAdd]
    exact hle

/-! ### The other premises of the mirror theorem -/

/-- **Positive grades** (`hpos`). -/
theorem k1Grade4_hpos : ∀ d, 1 ≤ k1Grade4.{u}.toCellScheme.grade d :=
  fun d ↦ k1Grade4Type.isWellFormed.isWellFormed.grade_pos d

/-- **The attachment cells keep their graded indices** (`hatt`). -/
theorem k1Grade4_hatt : ∀ e, k1Grade4.{u}.toCellScheme.gradedIndex (k1Att4 e) =
    k2AttachmentBase.{u}.S.toCellScheme.gradedIndex e :=
  fun e ↦ (k1Grade4_gradedIndex_castAdd _).trans (k1Grade3_hatt e)

/-- **Every cell of proper scope is an attachment cell** (`hproperScope`). -/
theorem k1Grade4_hproperScope :
    ∀ x, k1Grade4.{u}.toCellScheme.scope x ≠ univ → ∃ e, x = k1Att4 e := by
  intro x hx
  induction x using Fin.addCases with
  | right i => exact absurd (congrArg Prod.fst (k1Grade4_gradedIndex_natAdd i)) hx
  | left z =>
    obtain ⟨e, rfl⟩ := k1Grade3_hproperScope z fun h ↦
      hx ((congrArg Prod.fst (k1Grade4_gradedIndex_castAdd z)).trans h)
    exact ⟨e, rfl⟩

/-- **No mixed face lies inside the scope of a cell of proper scope** (`hmix`). -/
theorem k1Grade4_hmix : ∀ c, k1Grade4.{u}.toCellScheme.scope c ≠ univ →
    ∀ U ∈ k2MF, ¬ U ⊆ k1Grade4.{u}.toCellScheme.scope c :=
  hmix_of_attachment k1Grade4_hatt k1Grade4_hproperScope k2_hAtt

/-- **The ladder points lie at `(univ, 1)`** (`hlad`). -/
theorem k1Grade4_hlad :
    ∀ p, k1Grade4.{u}.toCellScheme.gradedIndex (k1Lad4 p) = ((univ : Finset (Fin 4)), 1) :=
  fun p ↦ (k1Grade4_gradedIndex_castAdd _).trans (k1Grade3_hlad p)

/-- **A ladder point reads another** through its ceiling and the ladder index of its member
(`hrowLL`). -/
theorem k1Grade4_hrowLL : ∀ p v, k1Grade4.{u}.rowAt (k1Lad4 p) (k1Lad4 v) =
    ladderSource (Scheme.ladderCeil k1Prof p) (idx p.1 v) :=
  fun p v ↦ (k1Grade4_rowAt_castAdd_castAdd _ _).trans (k1Grade3_hrowLL p v)

/-- **A ladder point reads an attachment cell of grade one as the ladder point of its member over
that cell** (`hrowLA`). -/
theorem k1Grade4_hrowLA : ∀ p e, k2AttachmentBase.{u}.S.toCellScheme.grade e = 1 →
    k1Grade4.{u}.rowAt (k1Lad4 p) (k1Att4 e) =
      k1Grade4.{u}.rowAt (k1Lad4 p) (k1Lad4 (p.1, Sum.inr e)) := by
  intro p e he
  rw [k1Grade4_rowAt_castAdd_castAdd, k1Grade4_rowAt_castAdd_castAdd]
  exact k1Grade3_hrowLA p e he

/-- **Every cell at `(univ, 1)` is a ladder point** (`hone`). -/
theorem k1Grade4_hone : ∀ x, k1Grade4.{u}.toCellScheme.gradedIndex x =
    ((univ : Finset (Fin 4)), 1) → ∃ p, x = k1Lad4 p := by
  intro x hx
  induction x using Fin.addCases with
  | right i =>
    exact absurd (congrArg Prod.snd (hx.symm.trans (k1Grade4_gradedIndex_natAdd i))) (by decide)
  | left z =>
    obtain ⟨p, rfl⟩ := k1Grade3_hone z ((k1Grade4_gradedIndex_castAdd z).symm.trans hx)
    exact ⟨p, rfl⟩

/-- **Controllers at the grades two to four** (`hexist`, through the grade four): the old
controllers of `ProcessRank.k1Grade3_hexist` at the grades two and three, and the controller of
the code at the grade four of the attachment labels. -/
theorem k1Grade4_hexist {j : ℕ} (hj : j ≤ 4) : ∀ k, 2 ≤ k → k ≤ j →
    ∃ f, k1Grade4.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), k) := by
  intro k hk hkj
  rcases (show k ≤ 3 ∨ k = 4 by omega) with h3 | rfl
  · obtain ⟨f, hf⟩ := k1Grade3_hexist.{u} le_rfl k hk h3
    exact ⟨Fin.castAdd _ f, (k1Grade4_gradedIndex_castAdd _).trans hf⟩
  · exact ⟨Fin.natAdd _ (k1Cat4.equivFin ⟨k1Code4, k1Code4_mem⟩), k1Grade4_gradedIndex_natAdd _⟩

/-! ### The mirror theorem -/

/-- **The three controller conditions meet the mirror theorem at the grade four**: with them and
the other premises above, `ProcessRank.MirrorAttachment.cappedLift_mirror_mixed` gives, on the
grade-four scheme mirrored at the mixed faces of the interval plan, the capped lift from a mixed
face `U` into any face `W ⊇ U` at a grade `j ≤ 4` with `j ≤ |U|`, for any placement `τ` of the
cells of full scope at `W`. -/
theorem k1Grade4_cappedLift_mirror_mixed {U W : Finset (Fin 4)} (hU : U ∈ k2MF) (hUW : U ⊆ W)
    (τ : Fin k1Grade4.{u}.card → Fin (Scheme.mirror k1Grade4_hmix.{u}).card)
    (hτo : ∀ v, k1Grade4.{u}.mirrorOrig k2MF (τ v) = v) {j : ℕ}
    (hτg : ∀ v k, k1Grade4.{u}.toCellScheme.gradedIndex v = ((univ : Finset (Fin 4)), k) →
      k ≤ j → (Scheme.mirror k1Grade4_hmix.{u}).toCellScheme.gradedIndex (τ v) = (W, k))
    (hj4 : j ≤ 4) (hj1 : 1 ≤ j) (hjU : j ≤ #U) :
    (Scheme.mirror k1Grade4_hmix.{u}).rows.CappedLift (X := (U, j)) (Y := (W, j))
      ⟨hUW, le_rfl⟩ :=
  cappedLift_mirror_mixed (H := 8) (Att := k2AttachmentBase.S) (FA := leftFace)
    (FB := rightFace) (Pf := K1Member.{u}) (prof := k1Prof) (att := k1Att4) (lad := k1Lad4)
    mixedFacesOf_spec k1Prof_le (by decide) isConsistent_k1Grade4 k1Grade4_hpos k1Grade4_hatt
    k1Grade4_hproperScope k2_hAtt (by decide) (by decide) not_subset_of_mem_mixedFacesOf
    k1Grade4_hlad k1Grade4_hrowLL k1Grade4_hrowLA k1Grade4_hone k1Grade4_hreadMember
    k1Grade4_hshadow k1Grade4_htwinAbove hU hUW τ hτo hτg (k1Grade4_hexist hj4) hj1 hjU

end VaughtConjecture.ProcessRank
