/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK2GradeFourControllers

/-!
# The prescribed labels on the grade-four scheme of the test with `K = 2`

Process rank `ω₁`, the finite span of mutual rigidity: the labels `k2Left`, `k2Right` of the
attachment, extended to the grade-four scheme `ProcessRank.k2Grade4`.

Let `P` be the labels of the attachment (`ProcessRank.k2AttLabel`) and `C` their orbit code at the
grade four (`ProcessRank.k2Code4`, a state of the grade-four catalogue by
`ProcessRank.k2Code4_mem`).  The labels on the grade-four scheme are the upper decoder of `P`, at
the grade four with cap grade five and block bound `16`, applied to the row of `C`
(`ProcessRank.k2Grade4Label`).  Compiled here (theorem named):
* they are lawful (`ProcessRank.isLawful_k2Grade4Label`): the row is lawful and the upper decoder
  is a witness bounded by the grade four sending only `⊥` to `⊥`;
* each is `⊤` or below `ω ^ 2` (`ProcessRank.atStage_k2Grade4Label`), by the stage bound of the
  upper decoder (`ProcessRank.atStage_upperDecoderAt`) at a row in `codeGrid 4 16`;
* on the attachment cells they are the prescribed labels (`ProcessRank.k2Grade4Label_att`), and on
  every cell of the ladder they are the labels of the ladder (`ProcessRank.k2Grade4Label_ladder`,
  through `Scheme.LadderBaseData.upperDecoderAt_stateExtOf_orbitCode_ofLawfulBelowOne` at the
  grades two, three and four);
* with them the grade-four scheme is a stage type at the stage `ω ^ 2`
  (`ProcessRank.k2Grade4Type`), whose faces on `{0, 1}` and `{2, 3}` are the test types with
  `k2Left` and `k2Right` (`ProcessRank.exists_restrictFace_k2Grade4_left`,
  `ProcessRank.exists_restrictFace_k2Grade4_right`): its faces along a pure embedding are those of
  the ladder type (`ProcessRank.restrictFace_k2Grade4Type`), every controller having full scope.

The comparison with the lower grades is made on the ladder only; at the grade three the labels do
not extend the grade-two labels on the grade-two controllers
(`ProcessRank.k2Grade3Label_k2SepCell_ne`).

Open: the mirror conditions and the mixed-face lifts at the grade four, legality of the completed
scheme, the four-point span of mutual rigidity of the test pair, and the countable upper bound on
the Scott classes.  None of these is claimed here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label
open scoped Ordinal

/-- The **labels on the grade-four scheme**: the upper decoder of the attachment labels, at the
grade four with cap grade five and block bound `16`, applied to the row of the code at the grade
four of the attachment labels. -/
noncomputable def k2Grade4Label (z : Fin k2Grade4.{u}.card) : Label.{u} :=
  upperDecoderAt 4 5 16 (fun e : Fin k2AttachmentBase.{u}.S.card ↦ k2AttLabel e) (k2Phi4 k2Code4 z)

/-- **The labels on the grade-four scheme are lawful**: the row of the code is lawful and the upper
decoder is a witness bounded by the grade four sending only `⊥` to `⊥`. -/
theorem isLawful_k2Grade4Label : k2Grade4.{u}.rows.IsLawful k2Grade4Label :=
  (isLawful_k2Phi4 k2Code4_mem).map_of_apply_eq_bot k2Grade4_grade_le
    (isWitness_upperDecoderAt (by decide)) fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot

/-- **The stage bound**: each label on the grade-four scheme is `⊤` or below `ω ^ 2`. -/
theorem atStage_k2Grade4Label (z : Fin k2Grade4.{u}.card) : AtStage (ω ^ 2) (k2Grade4Label z) :=
  atStage_upperDecoderAt atStage_k2AttLabel
    (.inl (lt_omega0_sq_of_mem_codeGrid (k2Phi4_mem_codeGrid k2Code4_mem z)))

/-- **On the attachment cells the labels are the prescribed labels.** -/
theorem k2Grade4Label_att (e : Fin k2AttachmentBase.{u}.S.card) :
    k2Grade4Label (Fin.castAdd _ (k2Att3 e)) = k2AttLabel e := by
  unfold k2Grade4Label
  rw [k2Phi4_castAdd, k2Sec4_att k2Code4_mem e]
  exact upperDecoderAt_orbitCode e

/-- **On the cells of the ladder the labels are those of the ladder**: the upper decoders at the
grades two, three and four read the extensions of the successive orbit codes as the extensions of
the codes they come from, down to the attachment labels
(`Scheme.LadderBaseData.upperDecoderAt_stateExtOf_orbitCode_ofLawfulBelowOne`). -/
theorem k2Grade4Label_ladder (t : Fin k2Ladder.{u}.card) :
    k2Grade4Label (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ t))) = k2LadderLabel t := by
  have hl : k2AttachmentBase.{u}.S.rows.IsLawful fun e ↦ k2AttLabel e := isLawful_k2AttLabel
  have hR := hl.isLawfulBelow ((univ : Finset (Fin 4)), 1)
  obtain ⟨-, hC4l, hC4v, -, -⟩ := mem_k2Cat4.mp (k2Code4_mem.{u})
  obtain ⟨-, hC3l, hC3v, -, -⟩ := mem_k2Cat3.mp (orbitCode_mem_k2Cat3 (k2Code4_mem.{u}))
  have hC4 : k2AttachmentBase.{u}.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 1)
      fun d ↦ k2Code4 d := hC4l.mono (X := ((univ : Finset (Fin 4)), 1)) ⟨subset_rfl, by decide⟩
  have hC3 : k2AttachmentBase.{u}.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 1)
      fun d ↦ orbitCode 3 k2Code4 d :=
    hC3l.mono (X := ((univ : Finset (Fin 4)), 1)) ⟨subset_rfl, by decide⟩
  have hC2 : k2AttachmentBase.{u}.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 1)
      fun d ↦ orbitCode 2 (orbitCode 3 k2Code4) d := hC3.orbitCode fun d ↦ d.2.2.trans one_le_two
  have htop : k2AttLabel.{u} (0 : Fin 8) ≠ ⊥ := by simp [k2AttLabel, attCell, k2Left]
  have hpos4 : ∃ d : Fin k2AttachmentBase.{u}.S.card, k2Code4.{u} d ≠ ⊥ :=
    ⟨(0 : Fin 8), fun h ↦ htop (orbitCode_eq_bot_iff.mp h)⟩
  have hpos3 : ∃ d : Fin k2AttachmentBase.{u}.S.card, orbitCode 3 k2Code4.{u} d ≠ ⊥ :=
    ⟨(0 : Fin 8), fun h ↦ htop (orbitCode_eq_bot_iff.mp (orbitCode_eq_bot_iff.mp h))⟩
  have h2 := k2AttachmentBase.upperDecoderAt_stateExtOf_orbitCode_ofLawfulBelowOne k2_card_le
    (K := 3) (B' := 16) le_rfl hC3 hC2 hC3v hpos3 t
  have h3 := k2AttachmentBase.upperDecoderAt_stateExtOf_orbitCode_ofLawfulBelowOne k2_card_le
    (K := 4) (B' := 16) (by decide) hC4 hC3 hC4v hpos4 t
  have h4 := k2AttachmentBase.upperDecoderAt_stateExtOf_orbitCode_ofLawfulBelowOne k2_card_le
    (K := 5) (B' := 16) (by decide) hR hC4 (k2AttachmentBase.isSelfVisible_one_of_isLawful hl)
    ⟨(0 : Fin 8), htop⟩ t
  unfold k2Grade4Label
  rw [k2Phi4_castAdd]
  unfold k2Sec4
  rw [k2Phi3_castAdd]
  unfold k2Sec3
  rw [k2Phi_castAdd, k2ControllerRow_of_isLawfulBelow hC2, h2, h3]
  exact h4.trans (congrFun (k2AttachmentBase.stateExtOf_eq_stateExt k2_card_le hl) t)

/-! ### The grade-four stage type -/

/-- **The grade-four stage type** at the stage `ω ^ 2`: the grade-four scheme with the decoded
labels.  The mirror conditions and the mixed-face lifts at the grade four, legality of the
completed scheme, the four-point span of mutual rigidity and the countable upper bound on the Scott
classes stay open. -/
noncomputable def k2Grade4Type : StageType.{u} (ω ^ 2) 4 where
  toScheme := k2Grade4
  label := k2Grade4Label
  isWellFormed := Scheme.isWellFormed_appendFullCells k2Grade3Type.isWellFormed (by decide)
    (by decide)
  isCoded := Scheme.isCoded_appendFullCells k2Grade3Type.isCoded fun i d ↦
    lt_omega0_sq_of_mem_codeGrid (k2Phi4_mem_codeGrid (k2Cat4.equivFin.symm i).2 d)
  isLawful := isLawful_k2Grade4Label
  atStage := atStage_k2Grade4Label

/-- The old cells of the ladder in the grade-four scheme form a lower embedding. -/
theorem isLowerEmbedding_k2Ladder_k2Grade4 :
    k2Ladder.{u}.toCellScheme.IsLowerEmbedding k2Grade4.{u}.toCellScheme
      (Fin.castAdd k2Cat4.{u}.card ∘ (Fin.castAdd k2Cat3.{u}.card ∘ Fin.castAdd k2Cat2.{u}.card)) :=
  (Scheme.isLowerEmbedding_castAdd (S := k2Grade3.{u}) 4 _
    (fun i ↦ k2Phi4 (k2Cat4.equivFin.symm i).1) k2Grade3_not_le_four).comp
    isLowerEmbedding_k2Ladder_k2Grade3

/-- The rows of the grade-four scheme pull back to those of the ladder. -/
theorem comap_rows_k2Ladder_k2Grade4 :
    k2Grade4.{u}.rows.comap isLowerEmbedding_k2Ladder_k2Grade4 = k2Ladder.{u}.rows := by
  have h := CellScheme.Rows.comap_comap k2Grade4.{u}.rows
    (Scheme.isLowerEmbedding_castAdd (S := k2Grade3.{u}) 4 _
      (fun i ↦ k2Phi4 (k2Cat4.equivFin.symm i).1) k2Grade3_not_le_four)
    isLowerEmbedding_k2Ladder_k2Grade3
  rw [Scheme.comap_rows_castAdd (S := k2Grade3.{u}) (k := 4) (M := k2Cat4.{u}.card)
    (r := fun i ↦ k2Phi4 (k2Cat4.equivFin.symm i).1) (h := k2Grade3_not_le_four),
    comap_rows_k2Ladder_k2Grade3] at h
  exact h.symm

/-- The cells of the grade-four scheme outside the ladder have full scope. -/
theorem k2Grade4_scope_of_not_mem {z : Fin k2Grade4.{u}.card}
    (hz : z ∉ Set.range
      (Fin.castAdd k2Cat4.{u}.card ∘ (Fin.castAdd k2Cat3.{u}.card ∘ Fin.castAdd k2Cat2.{u}.card))) :
    k2Grade4.{u}.toCellScheme.scope z = univ := by
  induction z using Fin.addCases with
  | right j => exact Scheme.appendFullCellsScheme_scope_natAdd _ _ _ j
  | left z =>
    refine (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
      (k2Grade3_scope_of_not_mem fun ⟨d, hd⟩ ↦ hz ⟨d, congrArg (Fin.castAdd _) hd⟩)

/-- **The faces of the grade-four type along a pure embedding are those of the ladder type**: the
controllers of the grades two to four have full scope, so none is visible through an embedding
missing a point, and the labels on the ladder are those of the ladder. -/
theorem restrictFace_k2Grade4Type {f : Fin 2 ↪ Fin 4} (hf : ∃ x, x ∉ Set.range f) :
    StageType.restrictFace f k2Grade4Type.{u} = StageType.restrictFace f k2LadderType.{u} := by
  obtain ⟨x, hx⟩ := hf
  refine StageType.restrictFace_eq_of_strictMono (s := k2LadderType) (t := k2Grade4Type)
    (φ := Fin.castAdd k2Cat4.{u}.card ∘ (Fin.castAdd k2Cat3.{u}.card ∘ Fin.castAdd k2Cat2.{u}.card))
    f ((Fin.strictMono_castAdd _).comp ((Fin.strictMono_castAdd _).comp (Fin.strictMono_castAdd _)))
    isLowerEmbedding_k2Ladder_k2Grade4
    (fun d ↦ (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
      ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
        (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ d))) comap_rows_k2Ladder_k2Grade4 rfl rfl
    (fun d ↦ k2Grade4Label_ladder d) fun z hz ↦ ?_
  by_contra hzr
  have hs : k2Grade4.{u}.toCellScheme.scope z = univ := k2Grade4_scope_of_not_mem hzr
  change ((k2Grade4.{u}.toCellScheme.scope z : Finset (Fin 4)) : Set (Fin 4)) ⊆ _ at hz
  rw [hs, coe_univ] at hz
  exact hx (hz (Set.mem_univ x))

/-- **The left face of the grade-four type is the test type with `k2Left`.** -/
theorem exists_restrictFace_k2Grade4_left :
    ∃ p, StageType.restrictFace leftEmb k2Grade4Type.{u} = some p ∧ IsTestType p k2Left := by
  rw [restrictFace_k2Grade4Type ⟨3, by
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd (congrArg Fin.val hi) (by decide)⟩]
  exact exists_restrictFace_k2Ladder_left

/-- **The right face of the grade-four type is the test type with `k2Right`.** -/
theorem exists_restrictFace_k2Grade4_right :
    ∃ q, StageType.restrictFace rightEmb k2Grade4Type.{u} = some q ∧ IsTestType q k2Right := by
  rw [restrictFace_k2Grade4Type ⟨0, by
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd (congrArg Fin.val hi) (by decide)⟩]
  exact exists_restrictFace_k2Ladder_right

end VaughtConjecture.ProcessRank
