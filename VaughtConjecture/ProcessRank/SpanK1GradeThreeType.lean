/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1GradeThreeAppend

/-!
# The prescribed labels on the grade-three scheme of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: the labels `k1Left`, `k1Right` of the
attachment, extended to the grade-three scheme `ProcessRank.k1Grade3`, as at the grade two
(`ProcessRank.k1Grade2Type`) and as for `K = 2` (`ProcessRank.k2Grade3Type`).

* **The labels** (`ProcessRank.k1Grade3Label`): the upper decoder of the attachment labels, at the
  grade three with cap grade four and block bound `16`, applied to the row of their code at the
  grade three `ProcessRank.k1Code3`.  They are lawful (`ProcessRank.isLawful_k1Grade3Label`) and
  at the stage `ω ^ 2` (`ProcessRank.atStage_k1Grade3Label`), and on the eight attachment cells
  they are the prescribed labels, the apexes `ω * 3 + 2` and `ω * 4 + 2` included
  (`ProcessRank.k1Grade3Label_k1Att3`).
* **The stage type** (`ProcessRank.k1Grade3Type`) at the stage `ω ^ 2`.
* **The faces** (`ProcessRank.restrictFace_k1Grade3Type_left`,
  `ProcessRank.restrictFace_k1Grade3Type_right`): along `leftEmb` and `rightEmb` they are every
  test type with `k1Left` and with `k1Right`.  Every cell outside the attachment has full scope, so
  the faces are those of `ProcessRank.k1AttachmentType` (`ProcessRank.restrictFace_k1Grade3Type`);
  only the agreement on the attachment is used.

The mirror conditions at the grade three are not considered here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label
open scoped Ordinal

/-! ### The decoded labels -/

/-- The **labels on the grade-three scheme**: the upper decoder of the attachment labels, at the
grade three with cap grade four and block bound `16`, applied to the row of the code at the grade
three of the attachment labels. -/
noncomputable def k1Grade3Label (z : Fin k1Grade3.{u}.card) : Label.{u} :=
  upperDecoderAt 3 4 16 (fun e : Fin k2AttachmentBase.{u}.S.card ↦ k1AttLabel e) (k1Phi3 k1Code3 z)

/-- **The labels on the grade-three scheme are lawful**: the row of the code is lawful and the
upper decoder is a witness bounded by the grade three sending only `⊥` to `⊥`. -/
theorem isLawful_k1Grade3Label : k1Grade3.{u}.rows.IsLawful k1Grade3Label :=
  (isLawful_k1Phi3 k1Code3_mem).map_of_apply_eq_bot k1Grade3_grade_le
    (isWitness_upperDecoderAt (by decide)) fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot

/-- **The stage bound**: each label on the grade-three scheme is `⊤` or below `ω ^ 2`
(`ProcessRank.atStage_upperDecoderAt`). -/
theorem atStage_k1Grade3Label (z : Fin k1Grade3.{u}.card) : AtStage (ω ^ 2) (k1Grade3Label z) :=
  atStage_upperDecoderAt (fun d ↦ atStage_k1AttLabel d)
    (.inl (lt_omega0_sq_of_mem_codeGrid (k1Phi3_mem_codeGrid k1Code3_mem z)))

/-- The attachment cells of the grade-three scheme. -/
noncomputable abbrev k1Att3 (e : Fin k2AttachmentBase.{u}.S.card) : Fin k1Grade3.{u}.card :=
  Fin.castAdd _ (k1Att2 e)

/-- **On the attachment cells the labels are the prescribed labels**, the apexes `ω * 3 + 2` and
`ω * 4 + 2` included: the section of the code reads the code there
(`ProcessRank.k1Sec3_att`), and the upper decoder restores the attachment labels from their code
(`upperDecoderAt_orbitCode`). -/
theorem k1Grade3Label_k1Att3 (e : Fin k2AttachmentBase.{u}.S.card) :
    k1Grade3Label (k1Att3 e) = k1AttLabel e := by
  unfold k1Grade3Label
  rw [k1Phi3_castAdd, k1Sec3_att k1Code3_mem e]
  exact upperDecoderAt_orbitCode e

/-! ### The grade-three stage type -/

/-- **The grade-three stage type of the test with `K = 1`** at the stage `ω ^ 2`: the grade-three
scheme with the decoded labels. -/
noncomputable def k1Grade3Type : StageType.{u} (ω ^ 2) 4 where
  toScheme := k1Grade3
  label := k1Grade3Label
  isWellFormed := Scheme.isWellFormed_appendFullCells k1Grade2Type.isWellFormed (by decide)
    (by decide)
  isCoded := Scheme.isCoded_appendFullCells k1Grade2Type.isCoded fun i d ↦
    lt_omega0_sq_of_mem_codeGrid (k1Phi3_mem_codeGrid (k1Cat3.equivFin.symm i).2 d)
  isLawful := isLawful_k1Grade3Label
  atStage := atStage_k1Grade3Label

/-! ### The faces -/

/-- The attachment cells form a lower embedding of the attachment into the grade-three scheme. -/
theorem isLowerEmbedding_k1Att3 :
    k2AttachmentBase.{u}.S.toCellScheme.IsLowerEmbedding k1Grade3.{u}.toCellScheme
      (Fin.castAdd k1Cat3.{u}.card ∘ (Fin.castAdd k1Cat2.{u}.card ∘
        Fin.castAdd (Scheme.ladderCard k2AttachmentBase.{u}.S K1Member.{u} 8))) :=
  (Scheme.isLowerEmbedding_castAdd (S := k1Grade2.{u}) 3 _
    (fun i ↦ k1Phi3 (k1Cat3.equivFin.symm i).1) k1Grade2_not_le_three).comp
    isLowerEmbedding_k1Att2

/-- The rows of the grade-three scheme pull back to those of the attachment. -/
theorem comap_rows_k1Att3 :
    k1Grade3.{u}.rows.comap isLowerEmbedding_k1Att3 = k2AttachmentBase.{u}.S.rows := by
  have h := CellScheme.Rows.comap_comap k1Grade3.{u}.rows
    (Scheme.isLowerEmbedding_castAdd (S := k1Grade2.{u}) 3 _
      (fun i ↦ k1Phi3 (k1Cat3.equivFin.symm i).1) k1Grade2_not_le_three)
    isLowerEmbedding_k1Att2
  rw [Scheme.comap_rows_castAdd (S := k1Grade2.{u}) (k := 3) (M := k1Cat3.{u}.card)
    (r := fun i ↦ k1Phi3 (k1Cat3.equivFin.symm i).1) (h := k1Grade2_not_le_three)] at h
  exact h.symm.trans comap_rows_k1Att2

/-- **The faces of the grade-three type along a pure embedding are those of the attachment
type**: the ladder points and the controllers of grades two and three have full scope, and the
labels on the attachment cells are the prescribed ones. -/
theorem restrictFace_k1Grade3Type {f : Fin 2 ↪ Fin 4} (hf : ∃ x, x ∉ Set.range f) :
    StageType.restrictFace f k1Grade3Type.{u} = StageType.restrictFace f k1AttachmentType.{u} := by
  refine StageType.restrictFace_eq_of_strictMono (s := k1AttachmentType) (t := k1Grade3Type)
    (φ := Fin.castAdd k1Cat3.{u}.card ∘ (Fin.castAdd k1Cat2.{u}.card ∘
      Fin.castAdd (Scheme.ladderCard k2AttachmentBase.{u}.S K1Member.{u} 8))) f
    ((Fin.strictMono_castAdd _).comp ((Fin.strictMono_castAdd _).comp (Fin.strictMono_castAdd _)))
    isLowerEmbedding_k1Att3
    (fun d ↦ (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
      ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
        (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ d))) comap_rows_k1Att3 rfl rfl
    (fun d ↦ k1Grade3Label_k1Att3 d) fun z hz ↦ ?_
  obtain ⟨x, hx⟩ := hf
  have hfull (hs : k1Grade3Type.{u}.toCellScheme.scope z = univ) : False := by
    rw [hs, coe_univ] at hz
    exact hx (hz (Set.mem_univ x))
  induction z using Fin.addCases with
  | left c =>
    induction c using Fin.addCases with
    | left c' =>
      induction c' using Fin.addCases with
      | left d => exact ⟨d, rfl⟩
      | right j =>
        exact (hfull ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
          ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
            (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ j)))).elim
    | right j =>
      exact (hfull ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
        (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ j))).elim
  | right j => exact (hfull (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ j)).elim

/-- **The face of the grade-three type on `{0, 1}` is every test type with `k1Left`.** -/
theorem restrictFace_k1Grade3Type_left {p : StageType.{u} (ω ^ 2) 2} (hp : IsTestType p k1Left) :
    StageType.restrictFace leftEmb k1Grade3Type.{u} = some p := by
  have hf : univ.map leftEmb ∈ k1AttachmentType.{u}.toCellScheme.faces := by
    change univ.map leftEmb ∈ Geometry.intervalPlan univ
    decide
  rw [restrictFace_k1Grade3Type ⟨3, by
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd (congrArg Fin.val hi) (by decide)⟩,
    StageType.restrictFace_of_mem _ leftEmb hf, (isTestType_k1Attachment_comap_leftEmb hf).eq hp]

/-- **The face of the grade-three type on `{2, 3}` is every test type with `k1Right`.** -/
theorem restrictFace_k1Grade3Type_right {q : StageType.{u} (ω ^ 2) 2}
    (hq : IsTestType q k1Right) : StageType.restrictFace rightEmb k1Grade3Type.{u} = some q := by
  have hf : univ.map rightEmb ∈ k1AttachmentType.{u}.toCellScheme.faces := by
    change univ.map rightEmb ∈ Geometry.intervalPlan univ
    decide
  rw [restrictFace_k1Grade3Type ⟨0, by
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd (congrArg Fin.val hi) (by decide)⟩,
    StageType.restrictFace_of_mem _ rightEmb hf,
    (isTestType_k1Attachment_comap_rightEmb hf).eq hq]

end VaughtConjecture.ProcessRank
