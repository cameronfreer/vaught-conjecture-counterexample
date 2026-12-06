/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1GradeThreeType

/-!
# The mirror conditions of the grade-three scheme of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: the premises of the mirror theorem
`ProcessRank.MirrorAttachment.cappedLift_mirror_mixed` for the grade-three scheme
`ProcessRank.k1Grade3`, over the restricted rank members, as at the grade two
(`ProcessRank.k1Grade2_cappedLift_mirror_mixed`) and as for `K = 2`
(`ProcessRank.k2Grade3_hshadow`).

* **The cells of full scope** are old cells at the same graded index in the grade-two scheme, or
  grade-three controllers (`ProcessRank.k1Grade3_full_cases`).
* **The three controller conditions** (`ProcessRank.k1Grade3_hreadMember`,
  `ProcessRank.k1Grade3_hshadow`, `ProcessRank.k1Grade3_htwinAbove`): at an old controller they are
  those of the grade-two scheme; at a grade-three controller they are the conditions of the section
  of its state (`ProcessRank.k1Sec3_readMember`, `ProcessRank.k1Sec3_shadow`,
  `ProcessRank.k1Sec3_twinAbove`).  For the shadow and the twin the attachment cells have grade at
  most two, so the grade of the witness is two.
* **The other premises** and **the application** (`ProcessRank.k1Grade3_cappedLift_mirror_mixed`)
  of the mirror theorem through the grade three.

The mixed-face lifts of the mirrored grade-three scheme are not assembled here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

set_option quotPrecheck false in
/-- The index of a ladder point for a member. -/
local notation "idx" => ladderIndex 8 k1Prof Prod.fst (Scheme.ladderCeil k1Prof)

/-- The ladder points of the grade-three scheme. -/
noncomputable abbrev k1Lad3 (v : Scheme.LadderPt k2AttachmentBase.{u}.S K1Member.{u} 8) :
    Fin k1Grade3.{u}.card :=
  Fin.castAdd _ (k1Lad v)

/-! ### Graded indices and rows of old cells -/

/-- Old cells of the grade-three scheme read old cells as in the grade-two scheme. -/
theorem k1Grade3_rowAt_castAdd_castAdd (a d : Fin k1Grade2.{u}.card) :
    k1Grade3.{u}.rowAt (Fin.castAdd _ a) (Fin.castAdd _ d) = k1Grade2.{u}.rowAt a d :=
  Scheme.rowAt_appendFullCells_castAdd _ _

/-- Old cells of the grade-three scheme keep their graded indices. -/
theorem k1Grade3_gradedIndex_castAdd (z : Fin k1Grade2.{u}.card) :
    k1Grade3.{u}.toCellScheme.gradedIndex (Fin.castAdd _ z) =
      k1Grade2.{u}.toCellScheme.gradedIndex z :=
  Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ z

/-- The grade-three controllers lie at `(univ, 3)`. -/
theorem k1Grade3_gradedIndex_natAdd (i : Fin k1Cat3.{u}.card) :
    k1Grade3.{u}.toCellScheme.gradedIndex (Fin.natAdd _ i) = ((univ : Finset (Fin 4)), 3) :=
  Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i

/-- **The cells of full scope of the grade-three scheme**: old cells, at the same graded index in
the grade-two scheme, or grade-three controllers, at the grade three. -/
theorem k1Grade3_full_cases {f : Fin k1Grade3.{u}.card} {K : ℕ}
    (hf : k1Grade3.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), K)) :
    (∃ g, f = Fin.castAdd _ g ∧
        k1Grade2.{u}.toCellScheme.gradedIndex g = ((univ : Finset (Fin 4)), K)) ∨
      K = 3 ∧ ∃ i, f = Fin.natAdd _ i := by
  induction f using Fin.addCases with
  | left g => exact .inl ⟨g, rfl, (k1Grade3_gradedIndex_castAdd g).symm.trans hf⟩
  | right i =>
    exact .inr ⟨(congrArg Prod.snd ((k1Grade3_gradedIndex_natAdd i).symm.trans hf)).symm, i, rfl⟩

/-! ### The three controller conditions -/

/-- **The one-member reading** (`hreadMember`) on the grade-three scheme. -/
theorem k1Grade3_hreadMember : ∀ (f : Fin k1Grade3.{u}.card) K,
    k1Grade3.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), K) → 2 ≤ K →
      ∃ (b : K1Member.{u}) (Φ : ℕ → Label.{u}), Monotone Φ ∧ Φ 0 = ⊥ ∧
        (∀ v, k1Grade3.{u}.rowAt f (k1Lad3 v) = Φ (idx b v)) ∧
        ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e ≤ K →
          k1Grade3.{u}.rowAt f (k1Att3 e) = Φ (k1Prof b e) := by
  intro f K hf hK
  rcases k1Grade3_full_cases hf with ⟨g, rfl, hg⟩ | ⟨rfl, i, rfl⟩
  · obtain ⟨b, Φ, hΦ, hΦ0, hl, ha⟩ := k1Grade2_hreadMember g K hg hK
    exact ⟨b, Φ, hΦ, hΦ0, fun v ↦ (k1Grade3_rowAt_castAdd_castAdd _ _).trans (hl v),
      fun e he ↦ (k1Grade3_rowAt_castAdd_castAdd _ _).trans (ha e he)⟩
  · obtain ⟨b, Φ, hΦ, hΦ0, hl, ha⟩ := k1Sec3_readMember (k1Cat3.equivFin.symm i).2
    exact ⟨b, Φ, hΦ, hΦ0, fun v ↦ (k1Grade3_rowAt_natAdd_castAdd i _).trans (hl v),
      fun e _ ↦ (k1Grade3_rowAt_natAdd_castAdd i _).trans (ha e)⟩

/-- **The common shadow** (`hshadow`) on the grade-three scheme: the attachment cells have grade at
most two, so the second cell is a grade-two controller; the first is a grade-two controller or a
grade-three one, read through the section of its state. -/
theorem k1Grade3_hshadow : ∀ (f u : Fin k1Grade3.{u}.card) K k,
    k1Grade3.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), K) →
    k1Grade3.{u}.toCellScheme.gradedIndex u = ((univ : Finset (Fin 4)), k) → 2 ≤ k → k ≤ K →
    ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e = k → ∃ v,
      k1Grade3.{u}.rowAt u (k1Lad3 v) = k1Grade3.{u}.rowAt u (k1Att3 e) ∧
        min (k1Grade3.{u}.rowAt f (k1Lad3 v)) (k1Grade3.{u}.rowAt f u) =
          min (k1Grade3.{u}.rowAt f (k1Att3 e)) (k1Grade3.{u}.rowAt f u) := by
  intro f u K k hf hu hk2 hkK e he
  obtain rfl : k = 2 := le_antisymm (he ▸ k2Att_grade_le e) hk2
  obtain ⟨u', rfl, hu'⟩ : ∃ u', u = Fin.castAdd _ u' ∧
      k1Grade2.{u}.toCellScheme.gradedIndex u' = ((univ : Finset (Fin 4)), 2) := by
    rcases k1Grade3_full_cases hu with h | ⟨h, -⟩
    · exact h
    · omega
  rcases k1Grade3_full_cases hf with ⟨f', rfl, hf'⟩ | ⟨-, i, rfl⟩
  · obtain ⟨v, h1, h2⟩ := k1Grade2_hshadow f' u' K 2 hf' hu' hk2 hkK e he
    refine ⟨v, ?_, ?_⟩
    · rw [k1Grade3_rowAt_castAdd_castAdd, k1Grade3_rowAt_castAdd_castAdd]
      exact h1
    · rw [k1Grade3_rowAt_castAdd_castAdd, k1Grade3_rowAt_castAdd_castAdd,
        k1Grade3_rowAt_castAdd_castAdd]
      exact h2
  · obtain ⟨v, h1, h2⟩ := k1Sec3_shadow (k1Cat3.equivFin.symm i).2 u' 2 hu' le_rfl (by omega) e he
    refine ⟨v, ?_, ?_⟩
    · rw [k1Grade3_rowAt_castAdd_castAdd, k1Grade3_rowAt_castAdd_castAdd]
      exact h1
    · rw [k1Grade3_rowAt_natAdd_castAdd, k1Grade3_rowAt_natAdd_castAdd,
        k1Grade3_rowAt_natAdd_castAdd]
      exact h2

/-- **The twin above** (`htwinAbove`) on the grade-three scheme: the attachment cells have grade at
most two, and the twin is a grade-two controller. -/
theorem k1Grade3_htwinAbove : ∀ (f : Fin k1Grade3.{u}.card) K k,
    k1Grade3.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), K) →
    2 ≤ k → k ≤ K → ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e = k →
      ∃ et, k1Grade3.{u}.toCellScheme.gradedIndex et = ((univ : Finset (Fin 4)), k) ∧
        k1Grade3.{u}.rowAt f (k1Att3 e) ≤ k1Grade3.{u}.rowAt f et := by
  intro f K k hf hk2 hkK e he
  obtain rfl : k = 2 := le_antisymm (he ▸ k2Att_grade_le e) hk2
  rcases k1Grade3_full_cases hf with ⟨f', rfl, hf'⟩ | ⟨-, i, rfl⟩
  · obtain ⟨et, het, hle⟩ := k1Grade2_htwinAbove f' K 2 hf' hk2 hkK e he
    refine ⟨Fin.castAdd _ et, (k1Grade3_gradedIndex_castAdd et).trans het, ?_⟩
    rw [k1Grade3_rowAt_castAdd_castAdd, k1Grade3_rowAt_castAdd_castAdd]
    exact hle
  · obtain ⟨et, het, hle⟩ := k1Sec3_twinAbove (k1Cat3.equivFin.symm i).2 2 hk2 (by omega) e he
    refine ⟨Fin.castAdd _ et, (k1Grade3_gradedIndex_castAdd et).trans het, ?_⟩
    rw [k1Grade3_rowAt_natAdd_castAdd, k1Grade3_rowAt_natAdd_castAdd]
    exact hle

/-! ### The other premises of the mirror theorem -/

/-- **Positive grades** (`hpos`). -/
theorem k1Grade3_hpos : ∀ d, 1 ≤ k1Grade3.{u}.toCellScheme.grade d :=
  fun d ↦ k1Grade3Type.isWellFormed.isWellFormed.grade_pos d

/-- **The attachment cells keep their graded indices** (`hatt`). -/
theorem k1Grade3_hatt : ∀ e, k1Grade3.{u}.toCellScheme.gradedIndex (k1Att3 e) =
    k2AttachmentBase.{u}.S.toCellScheme.gradedIndex e :=
  fun e ↦ (k1Grade3_gradedIndex_castAdd _).trans (k1Grade2_hatt e)

/-- **Every cell of proper scope is an attachment cell** (`hproperScope`). -/
theorem k1Grade3_hproperScope :
    ∀ x, k1Grade3.{u}.toCellScheme.scope x ≠ univ → ∃ e, x = k1Att3 e := by
  intro x hx
  induction x using Fin.addCases with
  | right i => exact absurd (congrArg Prod.fst (k1Grade3_gradedIndex_natAdd i)) hx
  | left z =>
    obtain ⟨e, rfl⟩ := k1Grade2_hproperScope z fun h ↦
      hx ((congrArg Prod.fst (k1Grade3_gradedIndex_castAdd z)).trans h)
    exact ⟨e, rfl⟩

/-- **No mixed face lies inside the scope of a cell of proper scope** (`hmix`). -/
theorem k1Grade3_hmix : ∀ c, k1Grade3.{u}.toCellScheme.scope c ≠ univ →
    ∀ U ∈ k2MF, ¬ U ⊆ k1Grade3.{u}.toCellScheme.scope c :=
  hmix_of_attachment k1Grade3_hatt k1Grade3_hproperScope k2_hAtt

/-- **The ladder points lie at `(univ, 1)`** (`hlad`). -/
theorem k1Grade3_hlad :
    ∀ p, k1Grade3.{u}.toCellScheme.gradedIndex (k1Lad3 p) = ((univ : Finset (Fin 4)), 1) :=
  fun p ↦ (k1Grade3_gradedIndex_castAdd _).trans (k1Grade2_hlad p)

/-- **A ladder point reads another** through its ceiling and the ladder index of its member
(`hrowLL`). -/
theorem k1Grade3_hrowLL : ∀ p v, k1Grade3.{u}.rowAt (k1Lad3 p) (k1Lad3 v) =
    ladderSource (Scheme.ladderCeil k1Prof p) (idx p.1 v) :=
  fun p v ↦ (k1Grade3_rowAt_castAdd_castAdd _ _).trans (k1Grade2_hrowLL p v)

/-- **A ladder point reads an attachment cell of grade one as the ladder point of its member over
that cell** (`hrowLA`). -/
theorem k1Grade3_hrowLA : ∀ p e, k2AttachmentBase.{u}.S.toCellScheme.grade e = 1 →
    k1Grade3.{u}.rowAt (k1Lad3 p) (k1Att3 e) =
      k1Grade3.{u}.rowAt (k1Lad3 p) (k1Lad3 (p.1, Sum.inr e)) := by
  intro p e he
  rw [k1Grade3_rowAt_castAdd_castAdd, k1Grade3_rowAt_castAdd_castAdd]
  exact k1Grade2_hrowLA p e he

/-- **Every cell at `(univ, 1)` is a ladder point** (`hone`). -/
theorem k1Grade3_hone : ∀ x, k1Grade3.{u}.toCellScheme.gradedIndex x =
    ((univ : Finset (Fin 4)), 1) → ∃ p, x = k1Lad3 p := by
  intro x hx
  induction x using Fin.addCases with
  | right i =>
    exact absurd (congrArg Prod.snd (hx.symm.trans (k1Grade3_gradedIndex_natAdd i))) (by decide)
  | left z =>
    obtain ⟨p, rfl⟩ := k1Grade2_hone z ((k1Grade3_gradedIndex_castAdd z).symm.trans hx)
    exact ⟨p, rfl⟩

/-- **Controllers at the grades two and three** (`hexist`, through the grade three): the
controllers of the codes at the grades two and three of the attachment labels. -/
theorem k1Grade3_hexist {j : ℕ} (hj : j ≤ 3) : ∀ k, 2 ≤ k → k ≤ j →
    ∃ f, k1Grade3.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), k) := by
  intro k hk hkj
  rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
  · obtain ⟨f, hf⟩ := k1Grade2_hexist.{u} le_rfl 2 le_rfl le_rfl
    exact ⟨Fin.castAdd _ f, (k1Grade3_gradedIndex_castAdd _).trans hf⟩
  · exact ⟨Fin.natAdd _ (k1Cat3.equivFin ⟨k1Code3, k1Code3_mem⟩), k1Grade3_gradedIndex_natAdd _⟩

/-! ### The mirror theorem -/

/-- **The three controller conditions meet the mirror theorem at the grade three**: with them and
the other premises above, `ProcessRank.MirrorAttachment.cappedLift_mirror_mixed` gives, on the
grade-three scheme mirrored at the mixed faces of the interval plan, the capped lift from a mixed
face `U` into any face `W ⊇ U` at a grade `j ≤ 3`, for any placement `τ` of the cells of full
scope at `W`. -/
theorem k1Grade3_cappedLift_mirror_mixed {U W : Finset (Fin 4)} (hU : U ∈ k2MF) (hUW : U ⊆ W)
    (τ : Fin k1Grade3.{u}.card → Fin (Scheme.mirror k1Grade3_hmix.{u}).card)
    (hτo : ∀ v, k1Grade3.{u}.mirrorOrig k2MF (τ v) = v) {j : ℕ}
    (hτg : ∀ v k, k1Grade3.{u}.toCellScheme.gradedIndex v = ((univ : Finset (Fin 4)), k) →
      k ≤ j → (Scheme.mirror k1Grade3_hmix.{u}).toCellScheme.gradedIndex (τ v) = (W, k))
    (hj3 : j ≤ 3) (hj1 : 1 ≤ j) (hjU : j ≤ #U) :
    (Scheme.mirror k1Grade3_hmix.{u}).rows.CappedLift (X := (U, j)) (Y := (W, j))
      ⟨hUW, le_rfl⟩ :=
  cappedLift_mirror_mixed (H := 8) (Att := k2AttachmentBase.S) (FA := leftFace)
    (FB := rightFace) (Pf := K1Member.{u}) (prof := k1Prof) (att := k1Att3) (lad := k1Lad3)
    mixedFacesOf_spec k1Prof_le (by decide) isConsistent_k1Grade3 k1Grade3_hpos k1Grade3_hatt
    k1Grade3_hproperScope k2_hAtt (by decide) (by decide) not_subset_of_mem_mixedFacesOf
    k1Grade3_hlad k1Grade3_hrowLL k1Grade3_hrowLA k1Grade3_hone k1Grade3_hreadMember
    k1Grade3_hshadow k1Grade3_htwinAbove hU hUW τ hτo hτg (k1Grade3_hexist hj3) hj1 hjU

end VaughtConjecture.ProcessRank
