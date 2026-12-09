/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1GradeFourMixedLifts

/-!
# Legality of the mirrored grade-four scheme of the test with `K = 1`, given the crossing lifts

Process rank `ω₁`, the finite span of mutual rigidity: the mirrored grade-four scheme
`ProcessRank.k1Mirror4` of the test with `K = 1`, as for `K = 2` (`ProcessRank.k2Mirror4`).

Proved outright:
* **well-formedness, coding, consistency** (`ProcessRank.k1Mirror4_isWellFormed`,
  `ProcessRank.k1Mirror4_isCoded`, `ProcessRank.k1Mirror4_isConsistent`), through the mirror;
* **completeness** (`ProcessRank.k1Mirror4_isComplete`): the attachment cells at the faces inside
  `{0, 1}` or `{2, 3}`, a ladder point or a controller at the ground set, and their copies at the
  mixed faces;
* **the lifts that close**: inside `{0, 1}` or inside `{2, 3}`, through the restrictions of the
  mirrored scheme to these faces, which are the test scheme
  (`ProcessRank.k1Mirror4_cappedLift_of_subset_leftFace`,
  `ProcessRank.k1Mirror4_cappedLift_of_subset_rightFace`); from a mixed face
  (`ProcessRank.k1Mirror4_cappedLift_of_mixed`, from `ProcessRank.k1Mirror4_cappedLift`); and
  within one face (`ProcessRank.k1Mirror4_cappedLift_of_fst_eq`).

**Conditional**: the remaining inclusions, from a graded face inside `{0, 1}` or `{2, 3}` into a
larger graded face inside neither, are the hypothesis `ProcessRank.K1CrossingLifts`, which is
stated and not proved; it remains open.  Legality of the mirrored scheme is proved from it
(`ProcessRank.k1Mirror4_isLegal_of_crossing`), not outright.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

/-! ### Well-formedness, coding and consistency -/

/-- **The mirrored grade-four scheme is well formed** (`Scheme.isWellFormed_mirror`). -/
theorem k1Mirror4_isWellFormed : k1Mirror4.{u}.IsWellFormed :=
  Scheme.isWellFormed_mirror (hmix := k1Grade4_hmix) (hT := k1Grade4Type.isWellFormed)
    (h𝒰 := fun _ hU ↦ (mem_filter.mp hU).1)

/-- **The mirrored grade-four scheme is coded** (`Scheme.isCoded_mirror`). -/
theorem k1Mirror4_isCoded : k1Mirror4.{u}.IsCoded :=
  Scheme.isCoded_mirror (hmix := k1Grade4_hmix) (hT := k1Grade4Type.isCoded)

/-- **The mirrored grade-four scheme has consistent rows** (`Scheme.isConsistent_mirror`). -/
theorem k1Mirror4_isConsistent : k1Mirror4.{u}.rows.IsConsistent :=
  Scheme.isConsistent_mirror (hmix := k1Grade4_hmix) (hT := isConsistent_k1Grade4)

/-! ### Completeness -/

/-- The faces of the mirrored grade-four scheme are the faces of the interval plan. -/
theorem k1Mirror4_faces : k1Mirror4.{u}.toCellScheme.faces = Geometry.intervalPlan univ := rfl

/-- **A cell of full scope of the grade-four scheme at every grade from one to four**: a ladder
point at the grade one, a controller at the grades two to four. -/
theorem k1Grade4_exists_full {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    ∃ f, k1Grade4.{u}.toCellScheme.gradedIndex f = ((univ : Finset (Fin 4)), j) := by
  rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | hj2
  · exact ⟨k1Lad4 (Classical.arbitrary _, Sum.inl (0 : Fin 8)), k1Grade4_hlad _⟩
  · exact k1Grade4_hexist hj4 j hj2 le_rfl

/-- **The mirrored grade-four scheme is complete**: every graded face of the interval plan is the
graded index of a cell; the attachment cells at the faces inside `{0, 1}` or `{2, 3}`, the cells
of full scope at the ground set, and their copies at the mixed faces
(`Scheme.exists_gradedIndex_mirror`). -/
theorem k1Mirror4_isComplete : k1Mirror4.{u}.toCellScheme.IsComplete := by
  rintro ⟨B, j⟩ ⟨hB, hj0, hjB⟩
  change B ∈ Geometry.intervalPlan univ at hB
  change j ≤ #B at hjB
  have hB4 : #B ≤ 4 := (card_le_univ B).trans_eq (Fintype.card_fin 4)
  rcases intervalPlan_cases hB with hp | hp | rfl | hm
  · have hB2 : #B ≤ 2 := (card_le_card hp).trans (by decide)
    obtain ⟨d, hd⟩ := (by decide : ∀ B : Finset (Fin 4), ∀ j : Fin 3, B ⊆ leftFace → 0 < (j : ℕ) →
      (j : ℕ) ≤ #B → ∃ d : Fin 8, (attScope d, attGrade d) = (B, (j : ℕ))) B ⟨j, by omega⟩ hp
      hj0 hjB
    exact ⟨Fin.castAdd _ (k1Att4 d),
      (Scheme.gradedIndex_mirror_castAdd (hmix := k1Grade4_hmix) _).trans
      ((k1Grade4_hatt d).trans hd)⟩
  · have hB2 : #B ≤ 2 := (card_le_card hp).trans (by decide)
    obtain ⟨d, hd⟩ := (by decide : ∀ B : Finset (Fin 4), ∀ j : Fin 3, B ⊆ rightFace → 0 < (j : ℕ) →
      (j : ℕ) ≤ #B → ∃ d : Fin 8, (attScope d, attGrade d) = (B, (j : ℕ))) B ⟨j, by omega⟩ hp
      hj0 hjB
    exact ⟨Fin.castAdd _ (k1Att4 d),
      (Scheme.gradedIndex_mirror_castAdd (hmix := k1Grade4_hmix) _).trans
      ((k1Grade4_hatt d).trans hd)⟩
  · obtain ⟨f, hf⟩ := k1Grade4_exists_full.{u} hj0 (hjB.trans hB4)
    exact ⟨Fin.castAdd _ f, (Scheme.gradedIndex_mirror_castAdd (hmix := k1Grade4_hmix) _).trans hf⟩
  · obtain ⟨f, hf⟩ := k1Grade4_exists_full.{u} hj0 (hjB.trans hB4)
    exact Scheme.exists_gradedIndex_mirror (hmix := k1Grade4_hmix) hm hjB hf

/-! ### Bountifulness: the lifts that close -/

/-- Capped lifts are invariant under rewriting the two pairs. -/
theorem k1Mirror4_cappedLift_congr {X X' Y Y' : Finset (Fin 4) × ℕ} (hX : X = X') (hY : Y = Y')
    {h : X ≤ Y} {h' : X' ≤ Y'} (hl : k1Mirror4.{u}.rows.CappedLift h) :
    k1Mirror4.{u}.rows.CappedLift h' := by
  subst hX
  subst hY
  exact hl

/-- **Lifts from a mixed source** (`ProcessRank.k1Mirror4_cappedLift`): every inclusion of graded
faces whose source face is mixed lifts capped. -/
theorem k1Mirror4_cappedLift_of_mixed {X Y : Finset (Fin 4) × ℕ}
    (hX : X ∈ k1Mirror4.{u}.toCellScheme.gradedFaces)
    (hY : Y ∈ k1Mirror4.{u}.toCellScheme.gradedFaces) (h : X ≤ Y) (hU : X.1 ∈ k2MF) :
    k1Mirror4.{u}.rows.CappedLift h :=
  k1Mirror4_cappedLift hU hY.1 h.1 hX.2.1 hX.2.2 h.2
    (hY.2.2.trans ((card_le_univ _).trans_eq (Fintype.card_fin 4)))

/-- **Lifts within one face**, at every pair of grades (`CellScheme.Rows.cappedLift_of_fst_eq`). -/
theorem k1Mirror4_cappedLift_of_fst_eq {X Y : Finset (Fin 4) × ℕ} (h : X ≤ Y) (hXY : X.1 = Y.1) :
    k1Mirror4.{u}.rows.CappedLift h :=
  CellScheme.Rows.cappedLift_of_fst_eq h hXY

/-- The attachment cells of the mirrored grade-four scheme. -/
noncomputable abbrev k1AttM (e : Fin k2AttachmentBase.{u}.S.card) : Fin k1Mirror4.{u}.card :=
  Fin.castAdd _ (k1Att4 e)

theorem k1Mirror4_gradedIndex_k1AttM (e : Fin k2AttachmentBase.{u}.S.card) :
    k1Mirror4.{u}.toCellScheme.gradedIndex (k1AttM e) =
      k2AttachmentBase.{u}.S.toCellScheme.gradedIndex e :=
  (Scheme.gradedIndex_mirror_castAdd (hmix := k1Grade4_hmix) _).trans (k1Grade4_hatt e)

/-- **The attachment cells form a lower embedding of the attachment into the mirrored scheme**: a
cell below an attachment cell has scope inside `{0, 1}` or `{2, 3}`, so it is no copy (copies have
mixed scope), and it is an attachment cell of the grade-four scheme. -/
theorem isLowerEmbedding_k1Att_k1Mirror4 :
    k2AttachmentBase.{u}.S.toCellScheme.IsLowerEmbedding k1Mirror4.{u}.toCellScheme k1AttM where
  injective := (Fin.castAdd_injective _ _).comp isLowerEmbedding_k1Att4.injective
  grade_eq t := (congrArg Prod.snd (Scheme.gradedIndex_mirror_castAdd (hmix := k1Grade4_hmix)
    _)).trans (isLowerEmbedding_k1Att4.grade_eq t)
  le_iff s t := by
    rw [Scheme.gradedIndex_mirror_castAdd (hmix := k1Grade4_hmix),
      Scheme.gradedIndex_mirror_castAdd (hmix := k1Grade4_hmix)]
    exact isLowerEmbedding_k1Att4.le_iff s t
  mem_range t d hd := by
    rw [k1Mirror4_gradedIndex_k1AttM] at hd
    induction d using Fin.addCases with
    | left c =>
      rw [Scheme.gradedIndex_mirror_castAdd (hmix := k1Grade4_hmix), ← k1Grade4_hatt t] at hd
      obtain ⟨e, rfl⟩ := isLowerEmbedding_k1Att4.mem_range t c hd
      exact ⟨e, rfl⟩
    | right j =>
      exfalso
      have hs : k1Mirror4.{u}.toCellScheme.scope (Fin.natAdd _ j) ⊆
          k2AttachmentBase.{u}.S.toCellScheme.scope t := hd.1
      rw [Scheme.scope_mirror_natAdd] at hs
      obtain ⟨hl, hr⟩ := not_subset_of_mem_mixedFacesOf _ ((k1Grade4.copyEquiv k2MF).symm j).2.1
      rcases k2_hAtt t with h | h
      exacts [hl (hs.trans h), hr (hs.trans h)]

/-- **The rows of the mirrored scheme pull back to those of the attachment.** -/
theorem comap_rows_k1Att_k1Mirror4 :
    k1Mirror4.{u}.rows.comap isLowerEmbedding_k1Att_k1Mirror4 = k2AttachmentBase.{u}.S.rows := by
  rw [← comap_rows_k1Att4]
  ext s t
  rw [CellScheme.Rows.comap_row, CellScheme.Rows.comap_row]
  exact k1Grade4.{u}.rows.row_congr (Scheme.mirrorOrig_castAdd _ _ _)
    (Scheme.mirrorOrig_castAdd _ _ _)

/-- An old cell of the mirrored scheme keeps its scope. -/
theorem k1Mirror4_scope_castAdd (c : Fin k1Grade4.{u}.card) :
    k1Mirror4.{u}.toCellScheme.scope (Fin.castAdd (k1Grade4.{u}.copyCount k2MF) c) =
      k1Grade4.{u}.toCellScheme.scope c :=
  Scheme.mirrorScope_castAdd _ _ c

/-- The attachment cells of the mirrored scheme keep their scopes. -/
theorem k1Mirror4_scope_k1AttM (e : Fin k2AttachmentBase.{u}.S.card) :
    k1Mirror4.{u}.toCellScheme.scope (k1AttM e) = k2AttachmentBase.{u}.S.toCellScheme.scope e :=
  (k1Mirror4_scope_castAdd _).trans (congrArg Prod.fst (k1Grade4_hatt e))

/-- The cells of the mirrored scheme of scope inside a face `F` other than the ground set and
containing no mixed face are attachment cells. -/
theorem k1Mirror4_mem_range_of_subset {F : Finset (Fin 4)} (hF : F ≠ univ)
    (hFm : ∀ U ∈ k2MF, ¬ U ⊆ F) (z : Fin k1Mirror4.{u}.card)
    (hz : k1Mirror4.{u}.toCellScheme.scope z ⊆ F) : z ∈ Set.range k1AttM := by
  induction z using Fin.addCases with
  | right j =>
    exfalso
    rw [Scheme.scope_mirror_natAdd] at hz
    exact hFm _ ((k1Grade4.copyEquiv k2MF).symm j).2.1 hz
  | left c =>
    rw [k1Mirror4_scope_castAdd] at hz
    obtain ⟨e, rfl⟩ := k1Grade4_hproperScope c fun h ↦ hF (univ_subset_iff.mp (h ▸ hz))
    exact ⟨e, rfl⟩

/-- **The restriction of the mirrored scheme to `{0, 1}` is the test scheme.** -/
theorem k1Mirror4_comap_leftEmb : k1Mirror4.{u}.comap leftEmb = testScheme := by
  have hf : univ.map leftEmb ∈ k2AttachmentType.{u}.toCellScheme.faces := by
    change univ.map leftEmb ∈ Geometry.intervalPlan univ
    decide
  refine (Scheme.comap_eq_of_strictMono (S := k2AttachmentBase.{u}.S) (T := k1Mirror4.{u})
    (φ := k1AttM) leftEmb (fun _ _ h ↦ h) isLowerEmbedding_k1Att_k1Mirror4 k1Mirror4_scope_k1AttM
    comap_rows_k1Att_k1Mirror4 rfl rfl fun z hz ↦ ?_).trans (isTestType_comap_leftEmb hf).1
  refine k1Mirror4_mem_range_of_subset (F := leftFace) (by decide)
    (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).1) z fun x hx ↦ ?_
  exact mem_leftFace_of_mem_range (hz hx)

/-- **The restriction of the mirrored scheme to `{2, 3}` is the test scheme.** -/
theorem k1Mirror4_comap_rightEmb : k1Mirror4.{u}.comap rightEmb = testScheme := by
  have hf : univ.map rightEmb ∈ k2AttachmentType.{u}.toCellScheme.faces := by
    change univ.map rightEmb ∈ Geometry.intervalPlan univ
    decide
  refine (Scheme.comap_eq_of_strictMono (S := k2AttachmentBase.{u}.S) (T := k1Mirror4.{u})
    (φ := k1AttM) rightEmb (fun _ _ h ↦ h) isLowerEmbedding_k1Att_k1Mirror4 k1Mirror4_scope_k1AttM
    comap_rows_k1Att_k1Mirror4 rfl rfl fun z hz ↦ ?_).trans (isTestType_comap_rightEmb hf).1
  refine k1Mirror4_mem_range_of_subset (F := rightFace) (by decide)
    (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).2) z fun x hx ↦ ?_
  exact mem_rightFace_of_mem_range (hz hx)

/-- **Lifts inside `{0, 1}`**: the capped lifts of the test scheme
(`ProcessRank.isBountiful_testScheme`) through the restriction to `{0, 1}`
(`ProcessRank.k1Mirror4_comap_leftEmb`, `Scheme.cappedLift_comap_iff`). -/
theorem k1Mirror4_cappedLift_of_subset_leftFace {X Y : Finset (Fin 4) × ℕ}
    (hX : X ∈ k1Mirror4.{u}.toCellScheme.gradedFaces)
    (hY : Y ∈ k1Mirror4.{u}.toCellScheme.gradedFaces) (h : X ≤ Y) (hYl : Y.1 ⊆ leftFace) :
    k1Mirror4.{u}.rows.CappedLift h := by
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
  rw [← k1Mirror4_comap_leftEmb] at hl
  exact k1Mirror4_cappedLift_congr (X := Prod.map (Finset.map leftEmb) id (B, X.2))
    (Y := Prod.map (Finset.map leftEmb) id (C, Y.2)) (Prod.ext hB rfl) (Prod.ext hC rfl)
    ((Scheme.cappedLift_comap_iff k1Mirror4 leftEmb _).mp hl)

/-- **Lifts inside `{2, 3}`**, as inside `{0, 1}`. -/
theorem k1Mirror4_cappedLift_of_subset_rightFace {X Y : Finset (Fin 4) × ℕ}
    (hX : X ∈ k1Mirror4.{u}.toCellScheme.gradedFaces)
    (hY : Y ∈ k1Mirror4.{u}.toCellScheme.gradedFaces) (h : X ≤ Y) (hYr : Y.1 ⊆ rightFace) :
    k1Mirror4.{u}.rows.CappedLift h := by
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
  rw [← k1Mirror4_comap_rightEmb] at hl
  exact k1Mirror4_cappedLift_congr (X := Prod.map (Finset.map rightEmb) id (B, X.2))
    (Y := Prod.map (Finset.map rightEmb) id (C, Y.2)) (Prod.ext hB rfl) (Prod.ext hC rfl)
    ((Scheme.cappedLift_comap_iff k1Mirror4 rightEmb _).mp hl)

/-! ### Bountifulness and legality from the crossing lifts -/

/-- **The crossing lifts** (a hypothesis, open): every inclusion `X ≤ Y` of graded faces of the
mirrored grade-four scheme of the test with `K = 1`, with the face of `X` inside `{0, 1}` or inside
`{2, 3}` and the face of `Y` inside neither (a mixed face or the ground set), lifts capped.  These
are the inclusions the closed cases above leave; one minimal example is `({1}, 1) ≤ ({1, 2}, 1)`.
They are not proved here. -/
def K1CrossingLifts : Prop :=
  ∀ ⦃X Y : Finset (Fin 4) × ℕ⦄, X ∈ k1Mirror4.{u}.toCellScheme.gradedFaces →
    Y ∈ k1Mirror4.{u}.toCellScheme.gradedFaces → ∀ h : X ≤ Y,
      (X.1 ⊆ leftFace ∨ X.1 ⊆ rightFace) → ¬ Y.1 ⊆ leftFace → ¬ Y.1 ⊆ rightFace →
        k1Mirror4.{u}.rows.CappedLift h

/-- **Bountifulness, conditional on the crossing lifts**: given `ProcessRank.K1CrossingLifts`, every
inclusion of graded faces lifts capped; the others lift
inside `{0, 1}` or `{2, 3}` through the test scheme, from a mixed face by the mirror lifts, from the
ground set within the ground set. -/
theorem k1Mirror4_isBountiful_of_crossing (hcross : K1CrossingLifts.{u}) :
    k1Mirror4.{u}.rows.IsBountiful := by
  intro X Y hX hY h
  by_cases hYl : Y.1 ⊆ leftFace
  · exact k1Mirror4_cappedLift_of_subset_leftFace hX hY h hYl
  by_cases hYr : Y.1 ⊆ rightFace
  · exact k1Mirror4_cappedLift_of_subset_rightFace hX hY h hYr
  have hXB : X.1 ∈ Geometry.intervalPlan univ := hX.1
  rcases intervalPlan_cases hXB with hl | hr | hu | hm
  · exact hcross hX hY h (.inl hl) hYl hYr
  · exact hcross hX hY h (.inr hr) hYl hYr
  · exact k1Mirror4_cappedLift_of_fst_eq h (hu.trans (univ_subset_iff.mp (hu ▸ h.1)).symm)
  · exact k1Mirror4_cappedLift_of_mixed hX hY h hm

/-- **Legality of the mirrored grade-four scheme, conditional on the crossing lifts**: well
formed, coded, consistent and complete outright, and bountiful given the hypothesis
`ProcessRank.K1CrossingLifts`, which remains open. -/
theorem k1Mirror4_isLegal_of_crossing (hcross : K1CrossingLifts.{u}) :
    k1Mirror4.{u}.IsLegal where
  isWellFormed := k1Mirror4_isWellFormed
  isCoded := k1Mirror4_isCoded
  isConsistent := k1Mirror4_isConsistent
  isBountiful := k1Mirror4_isBountiful_of_crossing hcross
  isComplete := k1Mirror4_isComplete

end VaughtConjecture.ProcessRank
