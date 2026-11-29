/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.Extension.Gluing
import VaughtConjecture.Extension.LadderGlue
import VaughtConjecture.Extension.LadderLift
import VaughtConjecture.Extension.ReplicatedAttachedLift
import VaughtConjecture.Extension.SourcePrefix
import VaughtConjecture.MainTheorem.ReplicatedLevelMirror
import VaughtConjecture.ProcessRank.SpanK2GradeFourLifts

/-!
# Towards legality of the mirrored grade-four scheme of the test with `K = 2`

Process rank `ω₁`, the finite span of mutual rigidity: the fields of `Scheme.IsLegal` for the
mirrored grade-four scheme `ProcessRank.k2Mirror4`.  Compiled here (theorem named):
* **well-formedness, coding, consistency** (`ProcessRank.k2Mirror4_isWellFormed`,
  `ProcessRank.k2Mirror4_isCoded`, `ProcessRank.k2Mirror4_isConsistent`), through the mirror
  lemmas `Scheme.isWellFormed_mirror`, `Scheme.isCoded_mirror`, `Scheme.isConsistent_mirror`;
* **completeness** (`ProcessRank.k2Mirror4_isComplete`): every graded face of the interval plan is
  the graded index of an attachment cell (faces inside `{0, 1}` or `{2, 3}`), of a cell of full
  scope (the ground set), or of a copy (the mixed faces, `Scheme.exists_gradedIndex_mirror`);
* **bountifulness, the closed cases**:
  - from a mixed source (`ProcessRank.k2Mirror4_cappedLift_of_mixed`, the mirror lifts);
  - within one face (`ProcessRank.k2Mirror4_cappedLift_of_fst_eq`), in particular from the
    ground set;
  - inside `{0, 1}` and inside `{2, 3}` (`ProcessRank.k2Mirror4_cappedLift_of_subset_leftFace`,
    `ProcessRank.k2Mirror4_cappedLift_of_subset_rightFace`): the restrictions of the mirrored
    scheme to these faces are the test scheme (`ProcessRank.k2Mirror4_comap_leftEmb`,
    `ProcessRank.k2Mirror4_comap_rightEmb`), which is bountiful;
  - from `({0, 1}, 1)` and `({2, 3}, 1)` into `(univ, 1)`
    (`ProcessRank.k2Mirror4_cappedLift_left_one`, `ProcessRank.k2Mirror4_cappedLift_right_one`):
    the boundary lift on the attachment, the grade-one lift of the ladder base with the rank glue
    of the rank members, the source prefix of the ladder at the grade one, and the passage to the
    mirroring (`Scheme.cappedLift_mirror_of`);
  - every crossing inclusion `X ≤ Y` with `X` inside `{0, 1}` or `{2, 3}` and `Y` inside neither,
    from the side lifts at the grade of `X` (`ProcessRank.k2Mirror4_cappedLift_crossing`, through
    `CellScheme.Rows.cappedLift_of_extend` and the mirror lift of the mixed face into the full
    face).
  No graded face has grade zero (`CellScheme.gradedFaces` asks for a positive grade), so there is
  no case at the grade zero.
* **legality from the side lifts at the grade two**
  (`ProcessRank.k2Mirror4_isLegal_of_gradeTwoSideLifts`): the only premise is
  `ProcessRank.K2GradeTwoSideLifts`, the capped lifts of the grade-two scheme `ProcessRank.k2Grade2`
  from `({0, 1}, 2)` and from `({2, 3}, 2)` into `(univ, 2)`.

**Where the proof stops.**  The first inclusion of graded faces whose lift is not reached is
`({0, 1}, 2) ≤ ({0, 1, 2}, 2)` (and, on the other side, `({2, 3}, 2) ≤ ({1, 2, 3}, 2)`): a source of
grade two inside a pure face, into a mixed face or the ground set.  It reduces to the lift of the
grade-two scheme from `({0, 1}, 2)` into `(univ, 2)`, the lift of a pure face into the full face
through the grade-two controllers.  No compiled lemma gives it here: the mirror lifts need a mixed
source, the ladder lift is at the grade one, and the context lift of the replicated levels is
stated for the levels of a seed.

Open: the side lifts at the grade two, hence the legality of the mirrored scheme, the four-point
span of mutual rigidity of the test pair, and the countable upper bound on the Scott classes.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

/-! ### Well-formedness, coding and consistency -/

/-- The faces of the grade-four scheme are the faces of the interval plan. -/
theorem k2Grade4_faces : k2Grade4.{u}.toCellScheme.faces = Geometry.intervalPlan univ := rfl

/-- **The mirrored grade-four scheme is well formed** (`Scheme.isWellFormed_mirror`). -/
theorem k2Mirror4_isWellFormed : k2Mirror4.{u}.IsWellFormed :=
  Scheme.isWellFormed_mirror (hmix := k2Grade4_hmix) (hT := k2Grade4Type.isWellFormed)
    (h𝒰 := fun _ hU ↦ (mem_filter.mp hU).1)

/-- **The mirrored grade-four scheme is coded** (`Scheme.isCoded_mirror`). -/
theorem k2Mirror4_isCoded : k2Mirror4.{u}.IsCoded :=
  Scheme.isCoded_mirror (hmix := k2Grade4_hmix) (hT := k2Grade4Type.isCoded)

/-- **The mirrored grade-four scheme has consistent rows** (`Scheme.isConsistent_mirror`). -/
theorem k2Mirror4_isConsistent : k2Mirror4.{u}.rows.IsConsistent :=
  Scheme.isConsistent_mirror (hmix := k2Grade4_hmix) (hT := isConsistent_k2Grade4)

/-! ### Completeness -/

/-- The faces of the mirrored grade-four scheme are the faces of the interval plan. -/
theorem k2Mirror4_faces : k2Mirror4.{u}.toCellScheme.faces = Geometry.intervalPlan univ := rfl

/-- A face of the interval plan is inside `{0, 1}`, inside `{2, 3}`, the ground set, or mixed. -/
theorem intervalPlan_cases {B : Finset (Fin 4)} (hB : B ∈ Geometry.intervalPlan univ) :
    B ⊆ leftFace ∨ B ⊆ rightFace ∨ B = univ ∨ B ∈ k2MF := by
  by_cases hl : B ⊆ leftFace
  · exact .inl hl
  by_cases hr : B ⊆ rightFace
  · exact .inr (.inl hr)
  by_cases hu : B = univ
  · exact .inr (.inr (.inl hu))
  exact .inr (.inr (.inr (mem_filter.mpr ⟨hB, hl, hr, hu⟩)))

/-- **A cell of full scope of the grade-four scheme at every grade from one to four**: a ladder
point at the grade one, a controller at the grades two to four. -/
theorem k2Grade4_exists_full {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    ∃ f, k2Grade4.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), j) := by
  rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | hj2
  · exact ⟨k2Lad4 (Classical.arbitrary _, Sum.inl (0 : Fin 8)), k2Grade4_hlad _⟩
  · exact k2Grade4_hexist hj4 j hj2 le_rfl

/-- **The mirrored grade-four scheme is complete**: every graded face of the interval plan is the
graded index of a cell; the attachment cells at the faces inside `{0, 1}` or `{2, 3}`, the cells
of full scope at the ground set, and their copies at the mixed faces
(`Scheme.exists_gradedIndex_mirror`). -/
theorem k2Mirror4_isComplete : k2Mirror4.{u}.toCellScheme.IsComplete := by
  rintro ⟨B, j⟩ ⟨hB, hj0, hjB⟩
  change B ∈ Geometry.intervalPlan univ at hB
  change j ≤ #B at hjB
  have hB4 : #B ≤ 4 := (card_le_univ B).trans_eq (Fintype.card_fin 4)
  rcases intervalPlan_cases hB with hp | hp | rfl | hm
  · have hB2 : #B ≤ 2 := (card_le_card hp).trans (by decide)
    obtain ⟨d, hd⟩ := (by decide : ∀ B : Finset (Fin 4), ∀ j : Fin 3, B ⊆ leftFace → 0 < (j : ℕ) →
      (j : ℕ) ≤ #B → ∃ d : Fin 8, (attScope d, attGrade d) = (B, (j : ℕ))) B ⟨j, by omega⟩ hp
      hj0 hjB
    exact ⟨Fin.castAdd _ (k2Att4 d),
      (Scheme.gradedIndex_mirror_castAdd (hmix := k2Grade4_hmix) _).trans
      ((k2Grade4_hatt d).trans hd)⟩
  · have hB2 : #B ≤ 2 := (card_le_card hp).trans (by decide)
    obtain ⟨d, hd⟩ := (by decide : ∀ B : Finset (Fin 4), ∀ j : Fin 3, B ⊆ rightFace → 0 < (j : ℕ) →
      (j : ℕ) ≤ #B → ∃ d : Fin 8, (attScope d, attGrade d) = (B, (j : ℕ))) B ⟨j, by omega⟩ hp
      hj0 hjB
    exact ⟨Fin.castAdd _ (k2Att4 d),
      (Scheme.gradedIndex_mirror_castAdd (hmix := k2Grade4_hmix) _).trans
      ((k2Grade4_hatt d).trans hd)⟩
  · obtain ⟨f, hf⟩ := k2Grade4_exists_full.{u} hj0 (hjB.trans hB4)
    exact ⟨Fin.castAdd _ f, (Scheme.gradedIndex_mirror_castAdd (hmix := k2Grade4_hmix) _).trans hf⟩
  · obtain ⟨f, hf⟩ := k2Grade4_exists_full.{u} hj0 (hjB.trans hB4)
    exact Scheme.exists_gradedIndex_mirror (hmix := k2Grade4_hmix) hm hjB hf

/-! ### Bountifulness: the lifts that close -/

/-- Capped lifts are invariant under rewriting the two pairs. -/
theorem k2Mirror4_cappedLift_congr {X X' Y Y' : Finset (Fin 4) × ℕ} (hX : X = X') (hY : Y = Y')
    {h : X ≤ Y} {h' : X' ≤ Y'} (hl : k2Mirror4.{u}.rows.CappedLift h) :
    k2Mirror4.{u}.rows.CappedLift h' := by
  subst hX
  subst hY
  exact hl

/-- **Lifts from a mixed source** (`ProcessRank.k2Mirror4_cappedLift`): every inclusion of graded
faces whose source face is mixed lifts capped. -/
theorem k2Mirror4_cappedLift_of_mixed {X Y : Finset (Fin 4) × ℕ}
    (hX : X ∈ k2Mirror4.{u}.toCellScheme.gradedFaces)
    (hY : Y ∈ k2Mirror4.{u}.toCellScheme.gradedFaces) (h : X ≤ Y) (hU : X.1 ∈ k2MF) :
    k2Mirror4.{u}.rows.CappedLift h :=
  k2Mirror4_cappedLift hU hY.1 h.1 hX.2.1 hX.2.2 h.2
    (hY.2.2.trans ((card_le_univ _).trans_eq (Fintype.card_fin 4)))

/-- **Lifts within one face**, at every pair of grades (`CellScheme.Rows.cappedLift_of_fst_eq`). -/
theorem k2Mirror4_cappedLift_of_fst_eq {X Y : Finset (Fin 4) × ℕ} (h : X ≤ Y) (hXY : X.1 = Y.1) :
    k2Mirror4.{u}.rows.CappedLift h :=
  CellScheme.Rows.cappedLift_of_fst_eq h hXY

/-- The attachment cells of the mirrored grade-four scheme. -/
noncomputable abbrev k2AttM (e : Fin k2AttachmentBase.{u}.S.card) : Fin k2Mirror4.{u}.card :=
  Fin.castAdd _ (k2Att4 e)

/-- The attachment cells form a lower embedding of the attachment into the grade-four scheme. -/
theorem isLowerEmbedding_k2Att_k2Grade4 :
    k2AttachmentBase.{u}.S.toCellScheme.IsLowerEmbedding k2Grade4.{u}.toCellScheme k2Att4 :=
  isLowerEmbedding_k2Ladder_k2Grade4.comp
    (Scheme.isLowerEmbedding_castAdd (S := k2AttachmentBase.{u}.S) 1 _ _ k2AttachmentBase.noFull)

/-- The rows of the grade-four scheme pull back to those of the attachment. -/
theorem comap_rows_k2Att_k2Grade4 :
    k2Grade4.{u}.rows.comap isLowerEmbedding_k2Att_k2Grade4 = k2AttachmentBase.{u}.S.rows := by
  have h := CellScheme.Rows.comap_comap k2Grade4.{u}.rows isLowerEmbedding_k2Ladder_k2Grade4
    (Scheme.isLowerEmbedding_castAdd (S := k2AttachmentBase.{u}.S) 1 _ _ k2AttachmentBase.noFull)
  rw [comap_rows_k2Ladder_k2Grade4, Scheme.comap_rows_castAdd (h := k2AttachmentBase.noFull)] at h
  exact h.symm

theorem k2Mirror4_gradedIndex_k2AttM (e : Fin k2AttachmentBase.{u}.S.card) :
    k2Mirror4.{u}.toCellScheme.gradedIndex (k2AttM e) =
      k2AttachmentBase.{u}.S.toCellScheme.gradedIndex e :=
  (Scheme.gradedIndex_mirror_castAdd (hmix := k2Grade4_hmix) _).trans (k2Grade4_hatt e)

/-- **The attachment cells form a lower embedding of the attachment into the mirrored scheme**: a
cell below an attachment cell has scope inside `{0, 1}` or `{2, 3}`, so it is no copy (copies have
mixed scope), and it is an attachment cell of the grade-four scheme. -/
theorem isLowerEmbedding_k2Att_k2Mirror4 :
    k2AttachmentBase.{u}.S.toCellScheme.IsLowerEmbedding k2Mirror4.{u}.toCellScheme k2AttM where
  injective := (Fin.castAdd_injective _ _).comp isLowerEmbedding_k2Att_k2Grade4.injective
  grade_eq t := (congrArg Prod.snd (Scheme.gradedIndex_mirror_castAdd (hmix := k2Grade4_hmix)
    _)).trans (isLowerEmbedding_k2Att_k2Grade4.grade_eq t)
  le_iff s t := by
    rw [Scheme.gradedIndex_mirror_castAdd (hmix := k2Grade4_hmix),
      Scheme.gradedIndex_mirror_castAdd (hmix := k2Grade4_hmix)]
    exact isLowerEmbedding_k2Att_k2Grade4.le_iff s t
  mem_range t d hd := by
    rw [k2Mirror4_gradedIndex_k2AttM] at hd
    induction d using Fin.addCases with
    | left c =>
      rw [Scheme.gradedIndex_mirror_castAdd (hmix := k2Grade4_hmix), ← k2Grade4_hatt t] at hd
      obtain ⟨e, rfl⟩ := isLowerEmbedding_k2Att_k2Grade4.mem_range t c hd
      exact ⟨e, rfl⟩
    | right j =>
      exfalso
      have hs : k2Mirror4.{u}.toCellScheme.scope (Fin.natAdd _ j) ⊆
          k2AttachmentBase.{u}.S.toCellScheme.scope t := hd.1
      rw [Scheme.scope_mirror_natAdd] at hs
      obtain ⟨hl, hr⟩ := not_subset_of_mem_mixedFacesOf _ ((k2Grade4.copyEquiv k2MF).symm j).2.1
      rcases k2_hAtt t with h | h
      exacts [hl (hs.trans h), hr (hs.trans h)]

/-- **The rows of the mirrored scheme pull back to those of the attachment.** -/
theorem comap_rows_k2Att_k2Mirror4 :
    k2Mirror4.{u}.rows.comap isLowerEmbedding_k2Att_k2Mirror4 = k2AttachmentBase.{u}.S.rows := by
  rw [← comap_rows_k2Att_k2Grade4]
  ext s t
  rw [CellScheme.Rows.comap_row, CellScheme.Rows.comap_row]
  exact k2Grade4.{u}.rows.row_congr (Scheme.mirrorOrig_castAdd _ _ _)
    (Scheme.mirrorOrig_castAdd _ _ _)

/-- A point of the image of `leftEmb` lies in `{0, 1}`. -/
theorem mem_leftFace_of_mem_range {x : Fin 4} (hx : x ∈ Set.range leftEmb) : x ∈ leftFace := by
  obtain ⟨i, rfl⟩ := hx
  fin_cases i <;> decide

/-- A point of the image of `rightEmb` lies in `{2, 3}`. -/
theorem mem_rightFace_of_mem_range {x : Fin 4} (hx : x ∈ Set.range rightEmb) : x ∈ rightFace := by
  obtain ⟨i, rfl⟩ := hx
  fin_cases i <;> decide

/-- An old cell of the mirrored scheme keeps its scope. -/
theorem k2Mirror4_scope_castAdd (c : Fin k2Grade4.{u}.card) :
    k2Mirror4.{u}.toCellScheme.scope (Fin.castAdd (k2Grade4.{u}.copyCount k2MF) c) =
      k2Grade4.{u}.toCellScheme.scope c :=
  Scheme.mirrorScope_castAdd _ _ c

/-- The attachment cells of the mirrored scheme keep their scopes. -/
theorem k2Mirror4_scope_k2AttM (e : Fin k2AttachmentBase.{u}.S.card) :
    k2Mirror4.{u}.toCellScheme.scope (k2AttM e) = k2AttachmentBase.{u}.S.toCellScheme.scope e :=
  (k2Mirror4_scope_castAdd _).trans (congrArg Prod.fst (k2Grade4_hatt e))

/-- The cells of the mirrored scheme of scope inside a face `F` other than the ground set and
containing no mixed face are attachment cells. -/
theorem k2Mirror4_mem_range_of_subset {F : Finset (Fin 4)} (hF : F ≠ univ)
    (hFm : ∀ U ∈ k2MF, ¬ U ⊆ F) (z : Fin k2Mirror4.{u}.card)
    (hz : k2Mirror4.{u}.toCellScheme.scope z ⊆ F) : z ∈ Set.range k2AttM := by
  induction z using Fin.addCases with
  | right j =>
    exfalso
    rw [Scheme.scope_mirror_natAdd] at hz
    exact hFm _ ((k2Grade4.copyEquiv k2MF).symm j).2.1 hz
  | left c =>
    rw [k2Mirror4_scope_castAdd] at hz
    obtain ⟨e, rfl⟩ := k2Grade4_hproperScope c fun h ↦ hF (univ_subset_iff.mp (h ▸ hz))
    exact ⟨e, rfl⟩

/-- **The restriction of the mirrored scheme to `{0, 1}` is the test scheme.** -/
theorem k2Mirror4_comap_leftEmb : k2Mirror4.{u}.comap leftEmb = testScheme := by
  have hf : univ.map leftEmb ∈ k2AttachmentType.{u}.toCellScheme.faces := by
    change univ.map leftEmb ∈ Geometry.intervalPlan univ
    decide
  refine (Scheme.comap_eq_of_strictMono (S := k2AttachmentBase.{u}.S) (T := k2Mirror4.{u})
    (φ := k2AttM) leftEmb (fun _ _ h ↦ h) isLowerEmbedding_k2Att_k2Mirror4 k2Mirror4_scope_k2AttM
    comap_rows_k2Att_k2Mirror4 rfl rfl fun z hz ↦ ?_).trans (isTestType_comap_leftEmb hf).1
  refine k2Mirror4_mem_range_of_subset (F := leftFace) (by decide)
    (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).1) z fun x hx ↦ ?_
  exact mem_leftFace_of_mem_range (hz hx)

/-- **The restriction of the mirrored scheme to `{2, 3}` is the test scheme.** -/
theorem k2Mirror4_comap_rightEmb : k2Mirror4.{u}.comap rightEmb = testScheme := by
  have hf : univ.map rightEmb ∈ k2AttachmentType.{u}.toCellScheme.faces := by
    change univ.map rightEmb ∈ Geometry.intervalPlan univ
    decide
  refine (Scheme.comap_eq_of_strictMono (S := k2AttachmentBase.{u}.S) (T := k2Mirror4.{u})
    (φ := k2AttM) rightEmb (fun _ _ h ↦ h) isLowerEmbedding_k2Att_k2Mirror4 k2Mirror4_scope_k2AttM
    comap_rows_k2Att_k2Mirror4 rfl rfl fun z hz ↦ ?_).trans (isTestType_comap_rightEmb hf).1
  refine k2Mirror4_mem_range_of_subset (F := rightFace) (by decide)
    (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).2) z fun x hx ↦ ?_
  exact mem_rightFace_of_mem_range (hz hx)

/-- **Lifts inside `{0, 1}`**: the capped lifts of the test scheme
(`ProcessRank.isBountiful_testScheme`) through the restriction to `{0, 1}`
(`ProcessRank.k2Mirror4_comap_leftEmb`, `Scheme.cappedLift_comap_iff`). -/
theorem k2Mirror4_cappedLift_of_subset_leftFace {X Y : Finset (Fin 4) × ℕ}
    (hX : X ∈ k2Mirror4.{u}.toCellScheme.gradedFaces)
    (hY : Y ∈ k2Mirror4.{u}.toCellScheme.gradedFaces) (h : X ≤ Y) (hYl : Y.1 ⊆ leftFace) :
    k2Mirror4.{u}.rows.CappedLift h := by
  have hpre : ∀ C : Finset (Fin 4), C ⊆ leftFace → ∃ B : Finset (Fin 2), B.map leftEmb = C := by
    decide
  obtain ⟨B, hB⟩ := hpre X.1 (h.1.trans hYl)
  obtain ⟨C, hC⟩ := hpre Y.1 hYl
  have hBC : B ⊆ C := Finset.map_subset_map.mp (by rw [hB, hC]; exact h.1)
  have hfaces : ∀ B : Finset (Fin 2), B ∈ Geometry.intervalPlan univ := by decide
  have hgX : (B, X.2) ∈ testScheme.{u}.toCellScheme.gradedFaces := by
    refine ⟨hfaces B, hX.2.1, ?_⟩
    have := hX.2.2
    rw [← hB, card_map] at this
    exact this
  have hgY : (C, Y.2) ∈ testScheme.{u}.toCellScheme.gradedFaces := by
    refine ⟨hfaces C, hY.2.1, ?_⟩
    have := hY.2.2
    rw [← hC, card_map] at this
    exact this
  have hl := isBountiful_testScheme.{u} hgX hgY (⟨hBC, h.2⟩ : (B, X.2) ≤ (C, Y.2))
  rw [← k2Mirror4_comap_leftEmb] at hl
  exact k2Mirror4_cappedLift_congr (X := Prod.map (Finset.map leftEmb) id (B, X.2))
    (Y := Prod.map (Finset.map leftEmb) id (C, Y.2)) (Prod.ext hB rfl) (Prod.ext hC rfl)
    ((Scheme.cappedLift_comap_iff k2Mirror4 leftEmb _).mp hl)

/-- **Lifts inside `{2, 3}`**, as inside `{0, 1}`. -/
theorem k2Mirror4_cappedLift_of_subset_rightFace {X Y : Finset (Fin 4) × ℕ}
    (hX : X ∈ k2Mirror4.{u}.toCellScheme.gradedFaces)
    (hY : Y ∈ k2Mirror4.{u}.toCellScheme.gradedFaces) (h : X ≤ Y) (hYr : Y.1 ⊆ rightFace) :
    k2Mirror4.{u}.rows.CappedLift h := by
  have hpre : ∀ C : Finset (Fin 4), C ⊆ rightFace → ∃ B : Finset (Fin 2), B.map rightEmb = C := by
    decide
  obtain ⟨B, hB⟩ := hpre X.1 (h.1.trans hYr)
  obtain ⟨C, hC⟩ := hpre Y.1 hYr
  have hBC : B ⊆ C := Finset.map_subset_map.mp (by rw [hB, hC]; exact h.1)
  have hfaces : ∀ B : Finset (Fin 2), B ∈ Geometry.intervalPlan univ := by decide
  have hgX : (B, X.2) ∈ testScheme.{u}.toCellScheme.gradedFaces := by
    refine ⟨hfaces B, hX.2.1, ?_⟩
    have := hX.2.2
    rw [← hB, card_map] at this
    exact this
  have hgY : (C, Y.2) ∈ testScheme.{u}.toCellScheme.gradedFaces := by
    refine ⟨hfaces C, hY.2.1, ?_⟩
    have := hY.2.2
    rw [← hC, card_map] at this
    exact this
  have hl := isBountiful_testScheme.{u} hgX hgY (⟨hBC, h.2⟩ : (B, X.2) ≤ (C, Y.2))
  rw [← k2Mirror4_comap_rightEmb] at hl
  exact k2Mirror4_cappedLift_congr (X := Prod.map (Finset.map rightEmb) id (B, X.2))
    (Y := Prod.map (Finset.map rightEmb) id (C, Y.2)) (Prod.ext hB rfl) (Prod.ext hC rfl)
    ((Scheme.cappedLift_comap_iff k2Mirror4 rightEmb _).mp hl)

/-! ### Bountifulness and legality from the crossing lifts -/

/-- **The crossing lifts**: the capped lifts of the mirrored grade-four scheme between graded
faces `X ≤ Y` with `X` inside `{0, 1}` or `{2, 3}` and `Y` inside neither (a mixed face or the
ground set).  These are the inclusions the closed cases above leave; the least of them is
`({1}, 1) ≤ ({1, 2}, 1)`. -/
def K2CrossingLifts : Prop :=
  ∀ ⦃X Y : Finset (Fin 4) × ℕ⦄, X ∈ k2Mirror4.{u}.toCellScheme.gradedFaces →
    Y ∈ k2Mirror4.{u}.toCellScheme.gradedFaces → ∀ h : X ≤ Y,
      (X.1 ⊆ leftFace ∨ X.1 ⊆ rightFace) → ¬ Y.1 ⊆ leftFace → ¬ Y.1 ⊆ rightFace →
        k2Mirror4.{u}.rows.CappedLift h

/-- **Bountifulness from the crossing lifts**: every other inclusion of graded faces lifts capped,
inside `{0, 1}` or `{2, 3}` through the test scheme, from a mixed face by the mirror lifts, from the
ground set within the ground set. -/
theorem k2Mirror4_isBountiful_of_crossing (hcross : K2CrossingLifts.{u}) :
    k2Mirror4.{u}.rows.IsBountiful := by
  intro X Y hX hY h
  by_cases hYl : Y.1 ⊆ leftFace
  · exact k2Mirror4_cappedLift_of_subset_leftFace hX hY h hYl
  by_cases hYr : Y.1 ⊆ rightFace
  · exact k2Mirror4_cappedLift_of_subset_rightFace hX hY h hYr
  have hXB : X.1 ∈ Geometry.intervalPlan univ := hX.1
  rcases intervalPlan_cases hXB with hl | hr | hu | hm
  · exact hcross hX hY h (.inl hl) hYl hYr
  · exact hcross hX hY h (.inr hr) hYl hYr
  · exact k2Mirror4_cappedLift_of_fst_eq h (hu.trans (univ_subset_iff.mp (hu ▸ h.1)).symm)
  · exact k2Mirror4_cappedLift_of_mixed hX hY h hm

/-- **Legality from the crossing lifts.** -/
theorem k2Mirror4_isLegal_of_crossing (hcross : K2CrossingLifts.{u}) : k2Mirror4.{u}.IsLegal where
  isWellFormed := k2Mirror4_isWellFormed
  isCoded := k2Mirror4_isCoded
  isConsistent := k2Mirror4_isConsistent
  isBountiful := k2Mirror4_isBountiful_of_crossing hcross
  isComplete := k2Mirror4_isComplete

/-! ### The side lifts at the grade one -/

/-- **The attachment lifts from `({0, 1}, 1)` to `(univ, 1)`**: its cells below `(univ, 1)` lie
below `({0, 1}, 1)` or `({2, 3}, 1)`, no cell lies below both, and the boundary lift glues
(`CellScheme.Rows.cappedLift_of_union`). -/
theorem k2Att_cappedLift_left_one :
    k2AttachmentBase.{u}.S.rows.CappedLift (X := (leftFace, 1))
      (Y := ((univ : Finset (Fin 4)), 1)) ⟨subset_univ _, le_rfl⟩ := by
  have hempty : k2AttachmentBase.{u}.S.toCellScheme.below (∅, 1) = ∅ := by
    ext d
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hd ↦ (by decide : ∀ d : Fin 8, ¬ attScope d ⊆ ∅) d hd.1
  exact CellScheme.Rows.cappedLift_of_union (R := k2AttachmentBase.{u}.S.rows) (I := (leftFace, 1))
    (U := (leftFace, 1)) (V := (rightFace, 1)) (O := (∅, 1)) (Y := ((univ : Finset (Fin 4)), 1))
    le_rfl ⟨empty_subset _, le_rfl⟩
    ⟨empty_subset _, le_rfl⟩ ⟨subset_univ _, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
    (fun d hd ↦ (k2_hAtt d).imp (fun h ↦ ⟨h, hd.2⟩) fun h ↦ ⟨h, hd.2⟩)
    (fun d hl hr ↦ ⟨fun x hx ↦ absurd ((by decide : ∀ x : Fin 4, x ∈ leftFace → x ∉ rightFace) x
      (hl.1 hx)) (not_not.mpr (hr.1 hx)), hl.2⟩)
    (CellScheme.Rows.cappedLift_refl _) (CellScheme.Rows.cappedLift_of_below_eq_empty hempty _)

/-- **The attachment lifts from `({2, 3}, 1)` to `(univ, 1)`**, as from `({0, 1}, 1)`. -/
theorem k2Att_cappedLift_right_one :
    k2AttachmentBase.{u}.S.rows.CappedLift (X := (rightFace, 1))
      (Y := ((univ : Finset (Fin 4)), 1)) ⟨subset_univ _, le_rfl⟩ := by
  have hempty : k2AttachmentBase.{u}.S.toCellScheme.below (∅, 1) = ∅ := by
    ext d
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hd ↦ (by decide : ∀ d : Fin 8, ¬ attScope d ⊆ ∅) d hd.1
  exact CellScheme.Rows.cappedLift_of_union (R := k2AttachmentBase.{u}.S.rows) (I := (rightFace, 1))
    (U := (rightFace, 1)) (V := (leftFace, 1)) (O := (∅, 1)) (Y := ((univ : Finset (Fin 4)), 1))
    le_rfl ⟨empty_subset _, le_rfl⟩
    ⟨empty_subset _, le_rfl⟩ ⟨subset_univ _, le_rfl⟩ ⟨subset_univ _, le_rfl⟩
    (fun d hd ↦ (k2_hAtt d).symm.imp (fun h ↦ ⟨h, hd.2⟩) fun h ↦ ⟨h, hd.2⟩)
    (fun d hr hl ↦ ⟨fun x hx ↦ absurd ((by decide : ∀ x : Fin 4, x ∈ leftFace → x ∉ rightFace) x
      (hl.1 hx)) (not_not.mpr (hr.1 hx)), hr.2⟩)
    (CellScheme.Rows.cappedLift_refl _) (CellScheme.Rows.cappedLift_of_below_eq_empty hempty _)

/-- **The ladder lifts from a face `F` other than the ground set at the grade one to `(univ, 1)`**
when the attachment does (`Scheme.cappedLift_ladderBase_one`, with the rank glue of the rank
members, `Scheme.rankGlue_rankMember`). -/
theorem k2Ladder_cappedLift_one {F : Finset (Fin 4)} (hF : ¬ univ ⊆ F)
    (hold : k2AttachmentBase.{u}.S.rows.CappedLift (X := (F, 1))
      (Y := ((univ : Finset (Fin 4)), 1)) ⟨subset_univ _, le_rfl⟩) :
    k2Ladder.{u}.rows.CappedLift (X := (F, 1)) (Y := ((univ : Finset (Fin 4)), 1))
      ⟨subset_univ _, le_rfl⟩ :=
  Scheme.cappedLift_ladderBase_one (hS := k2AttachmentBase.noFull) k2AttachmentBase.wf
    (by decide) (Scheme.rankProf_le _ 8) (Scheme.rankGlue_rankMember k2AttachmentBase.wf k2_card_le)
    _ (fun h ↦ hF h.1) hold

/-- The ladder is a source prefix of the grade-four scheme at every pair of grade one: every cell
of grade one is a ladder cell. -/
theorem isSourcePrefix_k2Ladder_k2Grade4 (C : Finset (Fin 4)) :
    k2Ladder.{u}.toCellScheme.IsSourcePrefix k2Grade4.{u}.toCellScheme
      (Fin.castAdd k2Cat4.{u}.card ∘ (Fin.castAdd k2Cat3.{u}.card ∘ Fin.castAdd k2Cat2.{u}.card))
      (C, 1) := by
  refine CellScheme.IsSourcePrefix.of_grade_le isLowerEmbedding_k2Ladder_k2Grade4
    (fun t ↦ (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
      ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
        (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ t))) (fun d hd ↦ ?_) C
  induction d using Fin.addCases with
  | right i =>
    have hg : k2Grade4.{u}.toCellScheme.grade (Fin.natAdd _ i) = 4 :=
      Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i
    omega
  | left z =>
    have hz : k2Grade4.{u}.toCellScheme.grade (Fin.castAdd _ z) =
        k2Grade3.{u}.toCellScheme.grade z := Scheme.appendFullCellsScheme_grade_castAdd _ _ _ z
    rw [hz] at hd
    induction z using Fin.addCases with
    | right i =>
      have hg : k2Grade3.{u}.toCellScheme.grade (Fin.natAdd _ i) = 3 :=
        Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i
      omega
    | left w =>
      have hw : k2Grade3.{u}.toCellScheme.grade (Fin.castAdd _ w) =
          k2Grade2.{u}.toCellScheme.grade w := Scheme.appendFullCellsScheme_grade_castAdd _ _ _ w
      rw [hw] at hd
      induction w using Fin.addCases with
      | right i =>
        have hg : k2Grade2.{u}.toCellScheme.grade (Fin.natAdd _ i) = 2 :=
          Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i
        omega
      | left t => exact ⟨t, rfl⟩

/-- **The grade-four scheme lifts from `(F, 1)` to `(univ, 1)`** when the ladder does: below
`(univ, 1)` its cells are ladder cells (`CellScheme.IsSourcePrefix.cappedLift_iff`). -/
theorem k2Grade4_cappedLift_one {F : Finset (Fin 4)}
    (hlad : k2Ladder.{u}.rows.CappedLift (X := (F, 1)) (Y := ((univ : Finset (Fin 4)), 1))
      ⟨subset_univ _, le_rfl⟩) :
    k2Grade4.{u}.rows.CappedLift (X := (F, 1)) (Y := ((univ : Finset (Fin 4)), 1))
      ⟨subset_univ _, le_rfl⟩ := by
  have hpre := isSourcePrefix_k2Ladder_k2Grade4.{u} univ
  refine (hpre.cappedLift_iff (R := k2Grade4.{u}.rows) _ le_rfl).mp ?_
  rw [show k2Grade4.{u}.rows.comap hpre.isLowerEmbedding = k2Ladder.{u}.rows from
    comap_rows_k2Ladder_k2Grade4]
  exact hlad

/-- **Lifts into the full face pass to the mirrored scheme** from a face containing no mixed face
(`Scheme.cappedLift_mirror_of`). -/
theorem k2Mirror4_cappedLift_univ_of {F : Finset (Fin 4)} {k : ℕ} (hF : ∀ U ∈ k2MF, ¬ U ⊆ F)
    (hT : k2Grade4.{u}.rows.CappedLift (X := (F, k)) (Y := ((univ : Finset (Fin 4)), k))
      ⟨subset_univ _, le_rfl⟩) :
    k2Mirror4.{u}.rows.CappedLift (X := (F, k)) (Y := ((univ : Finset (Fin 4)), k))
      ⟨subset_univ _, le_rfl⟩ :=
  Scheme.cappedLift_mirror_of (hmix := k2Grade4_hmix) (fun U hU ↦ (mixedFacesOf_spec U hU).2) _
    rfl hF hT

/-- **The side lift of `{0, 1}` at the grade one** on the mirrored scheme. -/
theorem k2Mirror4_cappedLift_left_one :
    k2Mirror4.{u}.rows.CappedLift (X := (leftFace, 1)) (Y := ((univ : Finset (Fin 4)), 1))
      ⟨subset_univ _, le_rfl⟩ :=
  k2Mirror4_cappedLift_univ_of (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).1)
    (k2Grade4_cappedLift_one (k2Ladder_cappedLift_one (by decide) k2Att_cappedLift_left_one))

/-- **The side lift of `{2, 3}` at the grade one** on the mirrored scheme. -/
theorem k2Mirror4_cappedLift_right_one :
    k2Mirror4.{u}.rows.CappedLift (X := (rightFace, 1)) (Y := ((univ : Finset (Fin 4)), 1))
      ⟨subset_univ _, le_rfl⟩ :=
  k2Mirror4_cappedLift_univ_of (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).2)
    (k2Grade4_cappedLift_one (k2Ladder_cappedLift_one (by decide) k2Att_cappedLift_right_one))

/-! ### The crossing lifts from the side lifts -/

/-- **A crossing lift from the side lifts**: for `X ≤ Y` with `X` inside `{0, 1}` or `{2, 3}` and
`Y` inside neither, the lift goes through the side face into `(univ, X.2)` (the side lifts at the
grade of `X`); into a mixed face it is extracted by `CellScheme.Rows.cappedLift_of_extend` from the
mirror lift of the mixed face into the full face; the grade is then raised within the face. -/
theorem k2Mirror4_cappedLift_crossing {X Y : Finset (Fin 4) × ℕ}
    (hX : X ∈ k2Mirror4.{u}.toCellScheme.gradedFaces)
    (hY : Y ∈ k2Mirror4.{u}.toCellScheme.gradedFaces) (h : X ≤ Y)
    (hside : X.1 ⊆ leftFace ∨ X.1 ⊆ rightFace) (hYl : ¬ Y.1 ⊆ leftFace) (hYr : ¬ Y.1 ⊆ rightFace)
    (hL : k2Mirror4.{u}.rows.CappedLift (X := (leftFace, X.2))
      (Y := ((univ : Finset (Fin 4)), X.2)) ⟨subset_univ _, le_rfl⟩)
    (hR : k2Mirror4.{u}.rows.CappedLift (X := (rightFace, X.2))
      (Y := ((univ : Finset (Fin 4)), X.2)) ⟨subset_univ _, le_rfl⟩) :
    k2Mirror4.{u}.rows.CappedLift h := by
  have hcard4 : X.2 ≤ #(univ : Finset (Fin 4)) := hX.2.2.trans (card_le_univ _)
  have hXU : k2Mirror4.{u}.rows.CappedLift (X := X) (Y := ((univ : Finset (Fin 4)), X.2))
      ⟨subset_univ _, le_rfl⟩ := by
    rcases hside with hl | hr
    · have h1 := k2Mirror4_cappedLift_of_subset_leftFace (Y := (leftFace, X.2)) hX
        ⟨(by decide : leftFace ∈ Geometry.intervalPlan univ), hX.2.1,
          hX.2.2.trans (card_le_card hl)⟩ ⟨hl, le_rfl⟩ subset_rfl
      exact h1.trans hL
    · have h1 := k2Mirror4_cappedLift_of_subset_rightFace (Y := (rightFace, X.2)) hX
        ⟨(by decide : rightFace ∈ Geometry.intervalPlan univ), hX.2.1,
          hX.2.2.trans (card_le_card hr)⟩ ⟨hr, le_rfl⟩ subset_rfl
      exact h1.trans hR
  have hY1 : Y.1 ∈ Geometry.intervalPlan univ := hY.1
  have hsame : k2Mirror4.{u}.rows.CappedLift (X := X) (Y := (Y.1, X.2)) ⟨h.1, le_rfl⟩ := by
    rcases intervalPlan_cases hY1 with hl | hr | hu | hm
    · exact absurd hl hYl
    · exact absurd hr hYr
    · exact k2Mirror4_cappedLift_congr (X := X) (Y := ((univ : Finset (Fin 4)), X.2))
        (X' := X) (Y' := (Y.1, X.2)) rfl (Prod.ext hu.symm rfl) hXU
    · exact CellScheme.Rows.cappedLift_of_extend (X := X) (Y := (Y.1, X.2))
        (Z := ((univ : Finset (Fin 4)), X.2)) ⟨h.1, le_rfl⟩ ⟨subset_univ _, le_rfl⟩ rfl hXU
        (k2Mirror4_cappedLift_of_mixed (X := (Y.1, X.2)) (Y := ((univ : Finset (Fin 4)), X.2))
          ⟨hY.1, hX.2.1, hX.2.2.trans (card_le_card h.1)⟩
          ⟨(by decide : (univ : Finset (Fin 4)) ∈ Geometry.intervalPlan univ), hX.2.1, hcard4⟩
          ⟨subset_univ _, le_rfl⟩ hm)
  exact hsame.trans (CellScheme.Rows.cappedLift_of_fst_eq (X := (Y.1, X.2)) (Y := Y)
    ⟨subset_rfl, h.2⟩ rfl)

/-- The grade-two scheme in the grade-four scheme: a lower embedding of its cells. -/
theorem isLowerEmbedding_k2Grade2_k2Grade4 :
    k2Grade2.{u}.toCellScheme.IsLowerEmbedding k2Grade4.{u}.toCellScheme
      (Fin.castAdd k2Cat4.{u}.card ∘ Fin.castAdd k2Cat3.{u}.card) :=
  (Scheme.isLowerEmbedding_castAdd (S := k2Grade3.{u}) 4 _
    (fun i ↦ k2Phi4 (k2Cat4.equivFin.symm i).1) k2Grade3_not_le_four).comp
    (Scheme.isLowerEmbedding_castAdd (S := k2Grade2.{u}) 3 _
      (fun i ↦ k2Phi3 (k2Cat3.equivFin.symm i).1) k2Grade2_not_le_three)

/-- The rows of the grade-four scheme pull back to those of the grade-two scheme. -/
theorem comap_rows_k2Grade2_k2Grade4 :
    k2Grade4.{u}.rows.comap isLowerEmbedding_k2Grade2_k2Grade4 = k2Grade2.{u}.rows := by
  have h := CellScheme.Rows.comap_comap k2Grade4.{u}.rows
    (Scheme.isLowerEmbedding_castAdd (S := k2Grade3.{u}) 4 _
      (fun i ↦ k2Phi4 (k2Cat4.equivFin.symm i).1) k2Grade3_not_le_four)
    (Scheme.isLowerEmbedding_castAdd (S := k2Grade2.{u}) 3 _
      (fun i ↦ k2Phi3 (k2Cat3.equivFin.symm i).1) k2Grade2_not_le_three)
  rw [Scheme.comap_rows_castAdd (S := k2Grade3.{u}) (k := 4) (M := k2Cat4.{u}.card)
    (r := fun i ↦ k2Phi4 (k2Cat4.equivFin.symm i).1) (h := k2Grade3_not_le_four),
    Scheme.comap_rows_castAdd (S := k2Grade2.{u}) (k := 3) (M := k2Cat3.{u}.card)
    (r := fun i ↦ k2Phi3 (k2Cat3.equivFin.symm i).1) (h := k2Grade2_not_le_three)] at h
  exact h.symm

/-- The grade-two scheme is a source prefix of the grade-four scheme at every pair of grade two:
every cell of grade at most two is a cell of the grade-two scheme. -/
theorem isSourcePrefix_k2Grade2_k2Grade4 (C : Finset (Fin 4)) :
    k2Grade2.{u}.toCellScheme.IsSourcePrefix k2Grade4.{u}.toCellScheme
      (Fin.castAdd k2Cat4.{u}.card ∘ Fin.castAdd k2Cat3.{u}.card) (C, 2) := by
  refine CellScheme.IsSourcePrefix.of_grade_le isLowerEmbedding_k2Grade2_k2Grade4
    (fun t ↦ (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
      (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ t)) (fun d hd ↦ ?_) C
  induction d using Fin.addCases with
  | right i =>
    have hg : k2Grade4.{u}.toCellScheme.grade (Fin.natAdd _ i) = 4 :=
      Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i
    omega
  | left z =>
    have hz : k2Grade4.{u}.toCellScheme.grade (Fin.castAdd _ z) =
        k2Grade3.{u}.toCellScheme.grade z := Scheme.appendFullCellsScheme_grade_castAdd _ _ _ z
    rw [hz] at hd
    induction z using Fin.addCases with
    | right i =>
      have hg : k2Grade3.{u}.toCellScheme.grade (Fin.natAdd _ i) = 3 :=
        Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i
      omega
    | left w => exact ⟨w, rfl⟩

/-- **The grade-four scheme lifts from `(F, 2)` to `(univ, 2)`** when the grade-two scheme does:
below `(univ, 2)` its cells are those of the grade-two scheme. -/
theorem k2Grade4_cappedLift_two {F : Finset (Fin 4)}
    (h2 : k2Grade2.{u}.rows.CappedLift (X := (F, 2)) (Y := ((univ : Finset (Fin 4)), 2))
      ⟨subset_univ _, le_rfl⟩) :
    k2Grade4.{u}.rows.CappedLift (X := (F, 2)) (Y := ((univ : Finset (Fin 4)), 2))
      ⟨subset_univ _, le_rfl⟩ := by
  have hpre := isSourcePrefix_k2Grade2_k2Grade4.{u} univ
  refine (hpre.cappedLift_iff (R := k2Grade4.{u}.rows) _ le_rfl).mp ?_
  rw [show k2Grade4.{u}.rows.comap hpre.isLowerEmbedding = k2Grade2.{u}.rows from
    comap_rows_k2Grade2_k2Grade4]
  exact h2

/-- **The side lifts at the grade two**, on the grade-two scheme: from `({0, 1}, 2)` and from
`({2, 3}, 2)` into `(univ, 2)`.  Not compiled here.  The first inclusion of graded faces of the
mirrored scheme whose lift is not reached is `({0, 1}, 2) ≤ ({0, 1, 2}, 2)`; the first of these
lifts gives it through `CellScheme.Rows.cappedLift_of_extend`. -/
def K2GradeTwoSideLifts : Prop :=
  k2Grade2.{u}.rows.CappedLift (X := (leftFace, 2)) (Y := ((univ : Finset (Fin 4)), 2))
      ⟨subset_univ _, le_rfl⟩ ∧
    k2Grade2.{u}.rows.CappedLift (X := (rightFace, 2)) (Y := ((univ : Finset (Fin 4)), 2))
      ⟨subset_univ _, le_rfl⟩

/-- **The crossing lifts from the side lifts at the grade two**: a source inside `{0, 1}` or
`{2, 3}` has grade one or two; at the grade one the side lifts are compiled
(`ProcessRank.k2Mirror4_cappedLift_left_one`, `ProcessRank.k2Mirror4_cappedLift_right_one`), at
the grade two they are the hypothesis, carried to the grade-four scheme by
`ProcessRank.k2Grade4_cappedLift_two` and to the mirrored scheme by
`ProcessRank.k2Mirror4_cappedLift_univ_of`. -/
theorem k2Mirror4_crossingLifts_of_gradeTwo (h2 : K2GradeTwoSideLifts.{u}) :
    K2CrossingLifts.{u} := by
  intro X Y hX hY h hside hYl hYr
  have hX2 : X.2 ≤ 2 := by
    rcases hside with hl | hr
    · exact hX.2.2.trans ((card_le_card hl).trans (by decide))
    · exact hX.2.2.trans ((card_le_card hr).trans (by decide))
  obtain ⟨X1, X2⟩ := X
  change X2 ≤ 2 at hX2
  have hX0 : 0 < X2 := hX.2.1
  rcases (show X2 = 1 ∨ X2 = 2 by omega) with rfl | rfl
  · exact k2Mirror4_cappedLift_crossing hX hY h hside hYl hYr k2Mirror4_cappedLift_left_one
      k2Mirror4_cappedLift_right_one
  · exact k2Mirror4_cappedLift_crossing hX hY h hside hYl hYr
      (k2Mirror4_cappedLift_univ_of (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).1)
        (k2Grade4_cappedLift_two h2.1))
      (k2Mirror4_cappedLift_univ_of (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).2)
        (k2Grade4_cappedLift_two h2.2))

/-- **Legality of the mirrored grade-four scheme from the side lifts at the grade two.** -/
theorem k2Mirror4_isLegal_of_gradeTwoSideLifts (h2 : K2GradeTwoSideLifts.{u}) :
    k2Mirror4.{u}.IsLegal :=
  k2Mirror4_isLegal_of_crossing (k2Mirror4_crossingLifts_of_gradeTwo h2)

end VaughtConjecture.ProcessRank
