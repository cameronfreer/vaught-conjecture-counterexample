/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK2GradeFourRows

/-!
# The mixed-face lifts of the mirrored grade-four scheme of the test with `K = 2`

Process rank `ω₁`, the finite span of mutual rigidity: the capped lifts out of the mixed faces of
the interval plan of `Fin 4` (`{1, 2}`, `{0, 1, 2}`, `{1, 2, 3}`) on the grade-four scheme
`ProcessRank.k2Grade4` mirrored at those faces (`ProcessRank.k2Mirror4`).

**The premises of the mirror theorem** (`ProcessRank.MirrorAttachment.cappedLift_mirror_mixed`) for
`k2Grade4`, with the attachment cells `ProcessRank.k2Att4`, the ladder points `ProcessRank.k2Lad4`,
the rank members at the height `8` and their rank profiles.  The old cells keep their graded
indices and read each other as in `k2Grade3`, and the grade-four controllers have full scope at
the grade four, so the premises at the grade three carry over; compiled here (theorem named):
* positive grades (`ProcessRank.k2Grade4_hpos`), the attachment cells keep their graded indices
  (`ProcessRank.k2Grade4_hatt`), every cell of proper scope is an attachment cell
  (`ProcessRank.k2Grade4_hproperScope`), so no mixed face lies inside the scope of a cell of proper
  scope (`ProcessRank.k2Grade4_hmix`);
* the ladder: the ladder points at `(univ, 1)` (`ProcessRank.k2Grade4_hlad`), their rows
  (`ProcessRank.k2Grade4_hrowLL`, `ProcessRank.k2Grade4_hrowLA`), and every cell at `(univ, 1)` a
  ladder point (`ProcessRank.k2Grade4_hone`);
* controllers at the grades two to four (`ProcessRank.k2Grade4_hexist`: the old controllers of the
  separated admitted state and of `ProcessRank.k2Code3`, and the controller of
  `ProcessRank.k2Code4`);
* the controller rows (`ProcessRank.k2Grade4_hreadMember`, `ProcessRank.k2Grade4_hshadow`,
  `ProcessRank.k2Grade4_htwinAbove`).

**The lifts** (`ProcessRank.k2Mirror4_cappedLift`): from `(U, j)` to `(W, k)` for a mixed face
`U`, a face `W ⊇ U` of the interval plan, `1 ≤ j ≤ k ≤ 4` and `j ≤ |U|` (a hypothesis).  The
concrete instance: from `({0, 1, 2}, 3)` to `(univ, 4)`
(`ProcessRank.k2Mirror4_cappedLift_three_four`).

Open: legality of the completed scheme, the four-point span of mutual rigidity of the test pair,
and the countable upper bound on the Scott classes.  None of these is claimed here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

set_option quotPrecheck false in
/-- The index of a ladder point for a member. -/
local notation "idx" => ladderIndex 8 (Scheme.rankProf k2AttachmentBase.S 8) Prod.fst
  (Scheme.ladderCeil (Scheme.rankProf k2AttachmentBase.S 8))

/-! ### The premises of the mirror theorem -/

/-- **Positive grades** (`hpos`). -/
theorem k2Grade4_hpos : ∀ d, 1 ≤ k2Grade4.{u}.toCellScheme.grade d :=
  fun d ↦ k2Grade4Type.isWellFormed.isWellFormed.grade_pos d

/-- **The attachment cells keep their graded indices** (`hatt`). -/
theorem k2Grade4_hatt : ∀ e, k2Grade4.{u}.toCellScheme.gradedIndex (k2Att4 e) =
    k2AttachmentBase.{u}.S.toCellScheme.gradedIndex e :=
  fun e ↦ (k2Grade4_gradedIndex_castAdd _).trans (k2Grade3_hatt e)

/-- **Every cell of proper scope is an attachment cell** (`hproperScope`). -/
theorem k2Grade4_hproperScope :
    ∀ x, k2Grade4.{u}.toCellScheme.scope x ≠ univ → ∃ e, x = k2Att4 e := by
  intro x hx
  induction x using Fin.addCases with
  | right i => exact absurd (congrArg Prod.fst (k2Grade4_gradedIndex_natAdd i)) hx
  | left z =>
    obtain ⟨e, rfl⟩ := k2Grade3_hproperScope z fun h ↦
      hx ((congrArg Prod.fst (k2Grade4_gradedIndex_castAdd z)).trans h)
    exact ⟨e, rfl⟩

/-- **No mixed face lies inside the scope of a cell of proper scope** (`hmix`). -/
theorem k2Grade4_hmix : ∀ c, k2Grade4.{u}.toCellScheme.scope c ≠ univ →
    ∀ U ∈ k2MF, ¬ U ⊆ k2Grade4.{u}.toCellScheme.scope c :=
  hmix_of_attachment k2Grade4_hatt k2Grade4_hproperScope k2_hAtt

/-- **The ladder points lie at `(univ, 1)`** (`hlad`). -/
theorem k2Grade4_hlad :
    ∀ p, k2Grade4.{u}.toCellScheme.gradedIndex (k2Lad4 p) = ((univ : Finset (Fin 4)), 1) :=
  fun p ↦ (k2Grade4_gradedIndex_castAdd _).trans (k2Grade3_hlad p)

/-- **A ladder point reads another** through its ceiling and the ladder index of its member
(`hrowLL`). -/
theorem k2Grade4_hrowLL : ∀ p v, k2Grade4.{u}.rowAt (k2Lad4 p) (k2Lad4 v) =
    ladderSource (Scheme.ladderCeil (Scheme.rankProf k2AttachmentBase.S 8) p) (idx p.1 v) :=
  fun p v ↦ (k2Grade4_rowAt_castAdd_castAdd _ _).trans (k2Grade3_hrowLL p v)

/-- **A ladder point reads an attachment cell of grade one as the ladder point of its member over
that cell** (`hrowLA`). -/
theorem k2Grade4_hrowLA : ∀ p e, k2AttachmentBase.{u}.S.toCellScheme.grade e = 1 →
    k2Grade4.{u}.rowAt (k2Lad4 p) (k2Att4 e) =
      k2Grade4.{u}.rowAt (k2Lad4 p) (k2Lad4 (p.1, Sum.inr e)) := by
  intro p e he
  rw [k2Grade4_rowAt_castAdd_castAdd, k2Grade4_rowAt_castAdd_castAdd]
  exact k2Grade3_hrowLA p e he

/-- **Every cell at `(univ, 1)` is a ladder point** (`hone`). -/
theorem k2Grade4_hone : ∀ x, k2Grade4.{u}.toCellScheme.gradedIndex x =
    ((univ : Finset (Fin 4)), 1) → ∃ p, x = k2Lad4 p := by
  intro x hx
  induction x using Fin.addCases with
  | right i =>
    exact absurd (congrArg Prod.snd (hx.symm.trans (k2Grade4_gradedIndex_natAdd i))) (by decide)
  | left z =>
    obtain ⟨p, rfl⟩ := k2Grade3_hone z ((k2Grade4_gradedIndex_castAdd z).symm.trans hx)
    exact ⟨p, rfl⟩

/-- **Controllers at the grades two to four** (`hexist`, through the grade four): the old
controllers of the grades two and three, and the grade-four controller of the code at the grade four
of the attachment labels. -/
theorem k2Grade4_hexist {j : ℕ} (hj : j ≤ 4) : ∀ k, 2 ≤ k → k ≤ j →
    ∃ f, k2Grade4.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), k) := by
  intro k hk hkj
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl
  · exact ⟨Fin.castAdd _ (Fin.castAdd _ k2SepCell), (k2Grade4_gradedIndex_castAdd _).trans
      ((k2Grade3_gradedIndex_castAdd _).trans k2SepCell_spec.1)⟩
  · exact ⟨Fin.castAdd _ (Fin.natAdd _ (k2Cat3.equivFin ⟨k2Code3, k2Code3_mem⟩)),
      (k2Grade4_gradedIndex_castAdd _).trans (k2Grade3_gradedIndex_natAdd _)⟩
  · exact ⟨Fin.natAdd _ (k2Cat4.equivFin ⟨k2Code4, k2Code4_mem⟩), k2Grade4_gradedIndex_natAdd _⟩

/-! ### The lifts -/

/-- **The mirrored grade-four scheme**: `k2Grade4` mirrored at the mixed faces of the interval
plan. -/
noncomputable abbrev k2Mirror4 : Scheme.{u} 4 := Scheme.mirror k2Grade4_hmix

/-- **The mixed-face lifts through the grade four**: on the mirrored grade-four scheme the rows
lift capped from `(U, j)` to `(W, k)` for a mixed face `U` of the interval plan, a face `W ⊇ U` of
the plan, `1 ≤ j ≤ k ≤ 4` and `j ≤ |U|`.  Legality of the completed scheme, the
four-point span of mutual rigidity and the countable upper bound on the Scott classes stay open. -/
theorem k2Mirror4_cappedLift {U W : Finset (Fin 4)} (hU : U ∈ k2MF)
    (hW : W ∈ Geometry.intervalPlan univ) (hUW : U ⊆ W) {j k : ℕ} (hj1 : 1 ≤ j) (hjU : j ≤ #U)
    (hjk : j ≤ k) (hk4 : k ≤ 4) :
    k2Mirror4.{u}.rows.CappedLift (X := (U, j)) (Y := (W, k)) ⟨hUW, hjk⟩ := by
  have : Fact (∀ U ∈ k2MF, 1 ≤ #U ∧ U ≠ univ) := ⟨mixedFacesOf_spec⟩
  have : Fact (∀ q d, Scheme.rankProf k2AttachmentBase.{u}.S 8 q d ≤ 8) :=
    ⟨fun _ _ ↦ Scheme.rankProf_le _ 8 _ _⟩
  have hj4 := hjk.trans hk4
  have hlift : k2Mirror4.{u}.rows.CappedLift (X := (U, j)) (Y := (W, j)) ⟨hUW, le_rfl⟩ := by
    rcases mem_k2MF_or_eq_univ hU hW hUW with hWm | rfl
    · exact cappedLift_mirror_mixed_mixed (H := 8) (Att := k2AttachmentBase.S)
        (FA := leftFace) (FB := rightFace) (Pf := Scheme.RankMember k2AttachmentBase.S 8)
        (prof := Scheme.rankProf k2AttachmentBase.S 8) (att := k2Att4) (lad := k2Lad4)
        (by decide) isConsistent_k2Grade4 k2Grade4_hpos k2Grade4_hatt k2Grade4_hproperScope
        k2_hAtt (by decide) (by decide) not_subset_of_mem_mixedFacesOf k2Grade4_hlad
        k2Grade4_hrowLL k2Grade4_hrowLA k2Grade4_hone k2Grade4_hreadMember k2Grade4_hshadow
        k2Grade4_htwinAbove hU hWm hUW (k2Grade4_hexist hj4) hj1 hjU
    · exact cappedLift_mirror_mixed_univ (H := 8) (Att := k2AttachmentBase.S)
        (FA := leftFace) (FB := rightFace) (Pf := Scheme.RankMember k2AttachmentBase.S 8)
        (prof := Scheme.rankProf k2AttachmentBase.S 8) (att := k2Att4) (lad := k2Lad4)
        (by decide) isConsistent_k2Grade4 k2Grade4_hpos k2Grade4_hatt k2Grade4_hproperScope
        k2_hAtt (by decide) (by decide) not_subset_of_mem_mixedFacesOf k2Grade4_hlad
        k2Grade4_hrowLL k2Grade4_hrowLA k2Grade4_hone k2Grade4_hreadMember k2Grade4_hshadow
        k2Grade4_htwinAbove hU (k2Grade4_hexist hj4) hj1 hjU
  exact hlift.trans (CellScheme.Rows.cappedLift_of_fst_eq (X := (W, j)) (Y := (W, k))
    ⟨subset_refl _, hjk⟩ rfl)

/-- **The lift from `({0, 1, 2}, 3)` to `(univ, 4)`** on the mirrored grade-four scheme: the largest
grade at a mixed source, and the grade four at the target. -/
theorem k2Mirror4_cappedLift_three_four :
    k2Mirror4.{u}.rows.CappedLift (X := (({0, 1, 2} : Finset (Fin 4)), 3))
      (Y := ((univ : Finset (Fin 4)), 4)) ⟨subset_univ _, by decide⟩ :=
  k2Mirror4_cappedLift (by rw [k2MF, mixedFacesOf_intervalPlan]; decide) (by decide)
    (subset_univ _) (by decide) (by decide) (by decide) le_rfl

end VaughtConjecture.ProcessRank
