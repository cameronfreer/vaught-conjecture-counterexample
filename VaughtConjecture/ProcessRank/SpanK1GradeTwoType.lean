/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1GradeTwoAppend

/-!
# The prescribed labels on the grade-two scheme of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: the labels `k1Left`, `k1Right` of the
attachment, extended to the grade-two scheme `ProcessRank.k1Grade2`, as for `K = 2`.

* **The labels** (`ProcessRank.k1Grade2Label`): the upper decoder of the attachment labels, at the
  grade two with cap grade three and block bound `16`, applied to the row of their code
  `ProcessRank.k1Code`.  They are lawful (`ProcessRank.isLawful_k1Grade2Label`) and at the stage
  `ω ^ 2` (`ProcessRank.atStage_k1Grade2Label`), and on the eight attachment cells they are the
  prescribed labels, the apexes `ω * 3 + 2` and `ω * 4 + 2` included
  (`ProcessRank.k1Grade2Label_k1Att2`).
* **The stage type** (`ProcessRank.k1Grade2Type`) at the stage `ω ^ 2`.
* **The faces** (`ProcessRank.restrictFace_k1Grade2Type_left`,
  `ProcessRank.restrictFace_k1Grade2Type_right`): along `leftEmb` and `rightEmb` they are every test
  type with `k1Left` and with `k1Right`.  The cells of proper scope are the attachment cells, so
  the faces are those of `ProcessRank.k1AttachmentType` (`ProcessRank.restrictFace_k1Grade2Type`);
  only the agreement on the attachment is used.

On the ladder points the labels are the decoded readings of the code at the base indices of the
member of the code, whose ranks are the rank vector of the code; they are not compared here with
the labels `ProcessRank.k1LadderLabel`, which use the member `ProcessRank.k1LabelMember`.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label
open scoped Ordinal

/-! ### The decoded labels -/

/-- The **labels on the grade-two scheme**: the upper decoder of the attachment labels, at the grade
two with cap grade three and block bound `16`, applied to the row of the code of the attachment
labels. -/
noncomputable def k1Grade2Label (z : Fin k1Grade2.{u}.card) : Label.{u} :=
  upperDecoderAt 2 3 16 (fun e : Fin k2AttachmentBase.{u}.S.card ↦ k1AttLabel e) (k1Phi k1Code z)

/-- **The labels on the grade-two scheme are lawful**: the row of the code is lawful and the upper
decoder is a witness bounded by the grade two sending only `⊥` to `⊥`. -/
theorem isLawful_k1Grade2Label : k1Grade2.{u}.rows.IsLawful k1Grade2Label :=
  (isLawful_k1Phi k1Code_mem).map_of_apply_eq_bot k1Grade2_grade_le
    (isWitness_upperDecoderAt (by decide)) fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot

/-- **The stage bound**: each label on the grade-two scheme is `⊤` or below `ω ^ 2`
(`ProcessRank.atStage_upperDecoderAt`). -/
theorem atStage_k1Grade2Label (z : Fin k1Grade2.{u}.card) : AtStage (ω ^ 2) (k1Grade2Label z) :=
  atStage_upperDecoderAt (fun d ↦ atStage_k1AttLabel d)
    (.inl (lt_omega0_sq_of_mem_codeGrid (k1Phi_mem_codeGrid k1Code_mem z)))

/-- The attachment cells of the grade-two scheme. -/
noncomputable abbrev k1Att2 (e : Fin k2AttachmentBase.{u}.S.card) : Fin k1Grade2.{u}.card :=
  Fin.castAdd _ (Fin.castAdd _ e)

/-- **On the attachment cells the labels are the prescribed labels**, the apexes `ω * 3 + 2` and
`ω * 4 + 2` included: the controller row of the code reads the code there, and the upper decoder
restores the attachment labels from their code (`upperDecoderAt_orbitCode`). -/
theorem k1Grade2Label_k1Att2 (e : Fin k2AttachmentBase.{u}.S.card) :
    k1Grade2Label (k1Att2 e) = k1AttLabel e := by
  unfold k1Grade2Label
  rw [k1Phi_castAdd, k1ControllerRow_castAdd k1Code_mem]
  exact upperDecoderAt_orbitCode e

/-! ### The grade-two stage type -/

/-- **The grade-two stage type of the test with `K = 1`** at the stage `ω ^ 2`: the grade-two
scheme with the decoded labels. -/
noncomputable def k1Grade2Type : StageType.{u} (ω ^ 2) 4 where
  toScheme := k1Grade2
  label := k1Grade2Label
  isWellFormed := Scheme.isWellFormed_appendFullCells k1LadderType.isWellFormed (by decide)
    (by decide)
  isCoded := Scheme.isCoded_appendFullCells k1LadderType.isCoded fun i d ↦
    lt_omega0_sq_of_mem_codeGrid (k1Phi_mem_codeGrid (k1Cat2.equivFin.symm i).2 d)
  isLawful := isLawful_k1Grade2Label
  atStage := atStage_k1Grade2Label

/-! ### The faces -/

/-- The attachment cells form a lower embedding of the attachment into the grade-two scheme. -/
theorem isLowerEmbedding_k1Att2 :
    k2AttachmentBase.{u}.S.toCellScheme.IsLowerEmbedding k1Grade2.{u}.toCellScheme
      (Fin.castAdd k1Cat2.{u}.card ∘
        Fin.castAdd (Scheme.ladderCard k2AttachmentBase.{u}.S K1Member.{u} 8)) :=
  (Scheme.isLowerEmbedding_castAdd (S := k1Ladder.{u}) 2 _
    (fun i ↦ k1Phi (k1Cat2.equivFin.symm i).1) k1Ladder_not_le).comp
    (Scheme.isLowerEmbedding_castAdd (S := k2Attachment) 1 _ _ k2AttachmentBase.noFull)

/-- The rows of the grade-two scheme pull back to those of the attachment. -/
theorem comap_rows_k1Att2 :
    k1Grade2.{u}.rows.comap isLowerEmbedding_k1Att2 = k2AttachmentBase.{u}.S.rows := by
  have h := CellScheme.Rows.comap_comap k1Grade2.{u}.rows
    (Scheme.isLowerEmbedding_castAdd (S := k1Ladder.{u}) 2 _
      (fun i ↦ k1Phi (k1Cat2.equivFin.symm i).1) k1Ladder_not_le)
    (Scheme.isLowerEmbedding_castAdd (S := k2Attachment) 1 _ _ k2AttachmentBase.noFull)
  rw [Scheme.comap_rows_castAdd (S := k1Ladder.{u}) (k := 2) (M := k1Cat2.{u}.card)
    (r := fun i ↦ k1Phi (k1Cat2.equivFin.symm i).1) (h := k1Ladder_not_le)] at h
  exact h.symm.trans (Scheme.comap_rows_castAdd (h := k2AttachmentBase.noFull))

/-- **The faces of the grade-two type along a pure embedding are those of the attachment type**:
the ladder points and the controllers have full scope, and the labels on the attachment cells are
the prescribed ones. -/
theorem restrictFace_k1Grade2Type {f : Fin 2 ↪ Fin 4} (hf : ∃ x, x ∉ Set.range f) :
    StageType.restrictFace f k1Grade2Type.{u} = StageType.restrictFace f k1AttachmentType.{u} := by
  refine StageType.restrictFace_eq_of_strictMono (s := k1AttachmentType) (t := k1Grade2Type)
    (φ := Fin.castAdd k1Cat2.{u}.card ∘
      Fin.castAdd (Scheme.ladderCard k2AttachmentBase.{u}.S K1Member.{u} 8)) f
    ((Fin.strictMono_castAdd _).comp (Fin.strictMono_castAdd _)) isLowerEmbedding_k1Att2
    (fun d ↦ (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
      (Scheme.appendFullCellsScheme_scope_castAdd _ _ _ d)) comap_rows_k1Att2 rfl rfl
    (fun d ↦ k1Grade2Label_k1Att2 d) fun z hz ↦ ?_
  obtain ⟨x, hx⟩ := hf
  have hfull (hs : k1Grade2Type.{u}.toCellScheme.scope z = univ) : False := by
    rw [hs, coe_univ] at hz
    exact hx (hz (Set.mem_univ x))
  induction z using Fin.addCases with
  | left c =>
    induction c using Fin.addCases with
    | left d => exact ⟨d, rfl⟩
    | right j =>
      exact (hfull ((Scheme.appendFullCellsScheme_scope_castAdd _ _ _ _).trans
        (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ j))).elim
  | right j => exact (hfull (Scheme.appendFullCellsScheme_scope_natAdd _ _ _ j)).elim

/-- **The face of the grade-two type on `{0, 1}` is every test type with `k1Left`.** -/
theorem restrictFace_k1Grade2Type_left {p : StageType.{u} (ω ^ 2) 2} (hp : IsTestType p k1Left) :
    StageType.restrictFace leftEmb k1Grade2Type.{u} = some p := by
  have hf : univ.map leftEmb ∈ k1AttachmentType.{u}.toCellScheme.faces := by
    change univ.map leftEmb ∈ Geometry.intervalPlan univ
    decide
  rw [restrictFace_k1Grade2Type ⟨3, by
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd (congrArg Fin.val hi) (by decide)⟩,
    StageType.restrictFace_of_mem _ leftEmb hf, (isTestType_k1Attachment_comap_leftEmb hf).eq hp]

/-- **The face of the grade-two type on `{2, 3}` is every test type with `k1Right`.** -/
theorem restrictFace_k1Grade2Type_right {q : StageType.{u} (ω ^ 2) 2}
    (hq : IsTestType q k1Right) : StageType.restrictFace rightEmb k1Grade2Type.{u} = some q := by
  have hf : univ.map rightEmb ∈ k1AttachmentType.{u}.toCellScheme.faces := by
    change univ.map rightEmb ∈ Geometry.intervalPlan univ
    decide
  rw [restrictFace_k1Grade2Type ⟨0, by
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd (congrArg Fin.val hi) (by decide)⟩,
    StageType.restrictFace_of_mem _ rightEmb hf,
    (isTestType_k1Attachment_comap_rightEmb hf).eq hq]

end VaughtConjecture.ProcessRank
