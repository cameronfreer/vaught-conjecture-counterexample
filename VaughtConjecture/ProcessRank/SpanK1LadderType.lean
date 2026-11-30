/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1Ladder
import VaughtConjecture.ProcessRank.SpanK2Span

/-!
# The labelled grade-one ladder of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: the grade-one ladder
`ProcessRank.k1Ladder` over the restricted rank members, labelled by `k1Left` and `k1Right` and a
restricted member's table, as a stage type at the stage `ω ^ 2`.

* **The attachment** (`ProcessRank.k1AttachmentType`): the labels `k1Left` on `{0, 1}` and
  `k1Right` on `{2, 3}` (`ProcessRank.k1AttLabel`), the apexes `ω * 3 + 2` and `ω * 4 + 2`
  included.  They are lawful (`ProcessRank.isLawful_k1AttLabel`): on each side they are the lawful
  test labels, and the attachment is glued from its sides.
* **The member and the table** (`ProcessRank.k1LabelMember`, `ProcessRank.k1LabelTable`): the
  ranks `(3, 1, 3, 2)` on the left and `(3, 2, 3, 2)` on the right, a member of the restricted
  catalogue (`ProcessRank.isSpanRankMember_k1LabelRanks`; the two copies of `c₀` and of `c₀₁` have
  the rank `3`), and the positive table `⊥, ω + 1, ω * 2 + 1, ⊤, …`.  At every cell of grade one of
  the attachment the labels are the table at the ranks (`ProcessRank.k1AttLabel_eq_k1LabelTable`).
  The apexes have grade two; the table is not read there.
* **The labels on the ladder** (`ProcessRank.k1LadderLabel`): the attachment labels on the old
  cells, apexes included, and the table at the base indices of the member on the ladder points.
  They are lawful (`ProcessRank.isLawful_k1LadderLabel`, by `Scheme.isLawful_ladderExtend`, which
  constrains only the cells of grade one) and at the stage `ω ^ 2`
  (`ProcessRank.atStage_k1LadderLabel`); with them the ladder is a stage type
  (`ProcessRank.k1LadderType`, well formed and coded as `ProcessRank.k1Ladder`, with consistent
  rows `ProcessRank.isConsistent_k1LadderType`).
* **The faces** (`ProcessRank.restrictFace_k1LadderType_left`,
  `ProcessRank.restrictFace_k1LadderType_right`): along `leftEmb` and `rightEmb` the faces are
  every test type with `k1Left` and with `k1Right` (`ProcessRank.IsTestType.eq`); the ladder points
  have full scope (`ProcessRank.restrictFace_k1LadderType`).

Open: the legality of the labelled ladder, the controllers of grade two and above, and the
four-point span of mutual rigidity of the test with `K = 1`.  None of these is claimed here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label
open scoped Ordinal

/-! ### The labels of the attachment -/

/-- The labels on the attachment: `k1Left` on `{0, 1}` and `k1Right` on `{2, 3}`, the apexes
included. -/
noncomputable def k1AttLabel (d : Fin 8) : Label.{u} :=
  if (d : ℕ) < 4 then k1Left (attCell d) else k1Right (attCell d)

theorem k1AttLabel_attField_inl (i : Fin 4) : k1AttLabel.{u} (attField (.inl i)) = k1Left i := by
  fin_cases i <;> rfl

theorem k1AttLabel_attField_inr (i : Fin 4) : k1AttLabel.{u} (attField (.inr i)) = k1Right i := by
  fin_cases i <;> rfl

/-- **The labels `k1Left` and `k1Right` form a lawful section of the attachment**: on each side
they are the lawful test labels (`ProcessRank.isLawful_k1Left`, `ProcessRank.isLawful_k1Right`),
and the attachment is glued from its two sides. -/
theorem isLawful_k1AttLabel : k2AttachmentBase.{u}.S.rows.IsLawful fun d ↦ k1AttLabel d := by
  let w : Fin k2AttachmentBase.{u}.S.card → Label.{u} := fun d ↦ k1AttLabel d
  have hside (b : Bool) :
      k2AttachmentBase.{u}.S.rows.IsLawfulBelow (sideFace b, 2) fun d ↦ w d := by
    refine (isLawfulBelow_attSide_iff b w).mp ?_
    cases b
    · convert isLawful_k1Left.isLawfulBelow ((univ : Finset (Fin 2)), 2) using 2 with i
      exact k1AttLabel_attField_inl i.1
    · convert isLawful_k1Right.isLawfulBelow ((univ : Finset (Fin 2)), 2) using 2 with i
      exact k1AttLabel_attField_inr i.1
  have hY : ∀ d ∈ k2AttachmentBase.{u}.S.toCellScheme.below ((univ : Finset (Fin 4)), 2),
      d ∈ k2AttachmentBase.{u}.S.toCellScheme.below (sideFace false, 2) ∨
        d ∈ k2AttachmentBase.{u}.S.toCellScheme.below (sideFace true, 2) := fun d hd ↦
    (k2_hAtt d).imp (fun h ↦ ⟨h, hd.2⟩) fun h ↦ ⟨h, hd.2⟩
  exact (CellScheme.Rows.IsLawfulBelow.glue (w := w) (hside false)
    (hside true) hY).isLawful fun d ↦ ⟨subset_univ _, (by decide : ∀ e : Fin 8, attGrade e ≤ 2) d⟩

/-- The labels of the attachment are at the stage `ω ^ 2`. -/
theorem atStage_k1AttLabel (d : Fin 8) : AtStage (ω ^ 2 : Ordinal.{u}) (k1AttLabel d) := by
  fin_cases d
  all_goals first
    | exact .inr rfl
    | exact atStage_omega0_add_one
    | exact atStage_lit_two_one
    | exact atStage_lit_three_two
    | exact atStage_lit_four_two

/-- **The stage type over the attachment** at the stage `ω ^ 2`, with the labels `k1Left` on
`{0, 1}` and `k1Right` on `{2, 3}`. -/
noncomputable def k1AttachmentType : StageType.{u} (ω ^ 2) 4 where
  toScheme := k2Attachment
  label := k1AttLabel
  isWellFormed := isWellFormed_k2Attachment
  isCoded := isCoded_k2Attachment
  isLawful := isLawful_k1AttLabel
  atStage := atStage_k1AttLabel

/-! ### The member and the table of the labels -/

/-- The ranks of the right side, `(3, 2, 3, 2)`. -/
def k1RightRanks : Fin 4 → ℕ := ![3, 2, 3, 2]

/-- On the cells of grade one, the right ranks follow the order of the test row. -/
theorem k1RightRanks_le_of_testRow_le {d e : Fin 4} (hd : testGrade d = 1) (he : testGrade e = 1)
    (h : testRow.{u} e ≤ testRow d) : k1RightRanks e ≤ k1RightRanks d := by
  have h₁ := omega0_add_one_lt.{u}
  revert hd he h
  fin_cases d <;> fin_cases e <;>
    first
    | exact fun _ _ _ ↦ by decide
    | exact fun hd ↦ absurd hd (by decide)
    | exact fun _ _ h ↦ absurd h (not_le.mpr h₁)

/-- **The right ranks have lawful tables**, by order interpolation against the lawful test row. -/
theorem hasLawfulTables_k1RightRanks :
    Scheme.HasLawfulTables.{u} testScheme 8 fun d ↦ k1RightRanks d := by
  refine Scheme.hasLawfulTables_of_order isWellFormed_testScheme (fun d _ ↦ by
    fin_cases d <;> decide) isLawful_testRow (fun d hd ↦ ?_) (fun s hs d e hde ↦ ?_)
    (fun s t hs ht hst ↦ ⟨t, rfl, ?_⟩)
  · change testGrade d = 1 at hd
    exact iff_of_false (by revert hd; fin_cases d <;> decide) (testRow_ne_bot d)
  · have hv (x : Fin 4) : visibilityReplace 1 1 (testRow.{u} x) = testRow x :=
      ((isSelfVisible_testRow x).mono (by fin_cases x <;> decide)).visibilityReplace_eq 1
    have hde' : testRow.{u} e.1 ≤ testRow d.1 := hde.trans_eq (hv _)
    have hg1 (x : testScheme.{u}.toCellScheme.below
        (testScheme.{u}.toCellScheme.gradedIndex s)) : testGrade x.1 = 1 := by
      have h₁ : testGrade x.1 ≤ 1 := hs ▸ x.2.2
      have h₂ : 1 ≤ testGrade x.1 := (by decide : ∀ y : Fin 4, 1 ≤ testGrade y) x.1
      omega
    exact min_le_min_right _ (k1RightRanks_le_of_testRow_le (hg1 d) (hg1 e) hde')
  · revert hst
    change testScope s ⊆ testScope t → _
    change testGrade s = 1 at hs
    change testGrade t = 1 at ht
    revert hs ht
    fin_cases s <;> fin_cases t <;> decide

/-- The ranks of the labels: `(3, 1, 3, 2)` on the left, `(3, 2, 3, 2)` on the right. -/
def k1LabelRanks : Fin 4 ⊕ Fin 4 → ℕ := Sum.elim k1SideRanks k1RightRanks

/-- **The ranks of the labels are a member of the restricted catalogue**: dense with values `1`,
`2`, `3`, lawful tables on both sides, and admitted, the two copies of `c₀` and of `c₀₁` having
the rank `3`. -/
theorem isSpanRankMember_k1LabelRanks :
    IsSpanRankMember testScheme.{u} 8 k1Tops 1 k1LabelRanks := by
  refine ⟨fun x ↦ ?_, fun i hi x hix ↦ ?_, fun b ↦ ?_, fun _ _ d hd ↦ ?_⟩
  · rcases x with d | d <;> fin_cases d <;> decide
  · have hx : k1LabelRanks x ≤ 3 := by rcases x with d | d <;> fin_cases d <;> decide
    have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl
    exacts [⟨Sum.inl ⟨1, by decide⟩, rfl⟩, ⟨Sum.inr ⟨1, by decide⟩, rfl⟩,
      ⟨Sum.inl ⟨0, by decide⟩, rfl⟩]
  · cases b
    · exact hasLawfulTables_k1SideRanks
    · exact hasLawfulTables_k1RightRanks
  · rcases hd with rfl | rfl <;> rfl

/-- **The member of the labels.** -/
noncomputable def k1LabelMember : K1Member.{u} :=
  K1Member.ofSpanRankMember isSpanRankMember_k1LabelRanks

/-- **The table of the labels**: `⊥` at `0`, `ω + 1` at `1`, `ω * 2 + 1` at `2`, `⊤` above. -/
noncomputable def k1LabelTable (i : ℕ) : Label.{u} :=
  if i = 0 then ⊥ else if i = 1 then ((ω + 1 : Ordinal.{u}) : Label.{u})
    else if i = 2 then ((ω * 2 + 1 : Ordinal.{u}) : Label.{u}) else ⊤

/-- **The table of the labels is a positive table.** -/
theorem isPositiveTable_k1LabelTable : IsPositiveTable 8 k1LabelTable.{u} := by
  have h₁ := omega0_add_one_lt.{u}
  refine ⟨fun i j hij ↦ ?_, rfl, fun i ↦ ?_, fun i hi _ ↦ ?_⟩
  · unfold k1LabelTable
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | exact h₁.le | omega
  · unfold k1LabelTable
    split_ifs
    · exact isSelfVisible_bot _
    · exact isSelfVisible_omega0_add_one
    · exact isSelfVisible_omega0_mul_two_add_one
    · exact isSelfVisible_top _
  · unfold k1LabelTable
    split_ifs
    · omega
    all_goals exact WithBot.coe_ne_bot

/-- The table values are at the stage `ω ^ 2`. -/
theorem atStage_k1LabelTable (i : ℕ) : AtStage (ω ^ 2 : Ordinal.{u}) (k1LabelTable i) := by
  unfold k1LabelTable
  split_ifs
  · exact atStage_bot
  · exact atStage_omega0_add_one
  · exact atStage_lit_two_one
  · exact .inr rfl

/-- **At the cells of grade one the labels of the attachment are the table at the ranks.** -/
theorem k1AttLabel_eq_k1LabelTable (x : Fin 4 ⊕ Fin 4)
    (hx : k2AttachmentBase.{u}.S.toCellScheme.grade (attField x) = 1) :
    k1AttLabel (attField x) = k1LabelTable (k1LabelRanks x) := by
  rcases x with d | d
  · rw [k1AttLabel_attField_inl]
    revert hx
    fin_cases d <;> intro hx
    all_goals first
      | exact absurd hx (by decide)
      | simp [k1Left, k1LabelRanks, k1SideRanks, k1LabelTable]
  · rw [k1AttLabel_attField_inr]
    revert hx
    fin_cases d <;> intro hx
    all_goals first
      | exact absurd hx (by decide)
      | simp [k1Right, k1LabelRanks, k1RightRanks, k1LabelTable]

/-! ### The labelled ladder -/

/-- **The labels on the ladder**: the labels `k1Left`, `k1Right` on the attachment, apexes
included, and the table of the labels at the base indices of their member on the ladder points. -/
noncomputable def k1LadderLabel : Fin k1Ladder.{u}.card → Label.{u} :=
  Fin.append (fun d ↦ k1AttLabel d) fun j ↦
    k1LabelTable (Scheme.baseIndex 8 k1Prof k1LabelMember (Fin.natAdd _ j))

theorem k1LadderLabel_castAdd (d : Fin k2AttachmentBase.{u}.S.card) :
    k1LadderLabel (Fin.castAdd _ d) = k1AttLabel d :=
  Fin.append_left _ _ d

/-- **The labels on the ladder are lawful**: lawful on the attachment, and the table of the member
at its base indices at every cell of grade one (`Scheme.isLawful_ladderExtend`). -/
theorem isLawful_k1LadderLabel : k1Ladder.{u}.rows.IsLawful k1LadderLabel := by
  have hT := isPositiveTable_k1LabelTable.{u}
  refine Scheme.isLawful_ladderExtend k2AttachmentBase.wf (by decide) k1Prof_le k1LabelMember
    hT.1 hT.2.1 hT.2.2.1 hT.2.2.2 ?_ fun t ht ↦ ?_
  · convert isLawful_k1AttLabel.{u} using 1
    funext d
    exact k1LadderLabel_castAdd d
  · induction t using Fin.addCases with
    | left d =>
      rw [Scheme.appendFullCellsScheme_grade_castAdd] at ht
      rw [k1LadderLabel_castAdd, Scheme.baseIndex_castAdd, ← attField_fieldOf d,
        k1Prof_attField]
      rw [← attField_fieldOf d] at ht
      exact k1AttLabel_eq_k1LabelTable _ ht
    | right j => exact Fin.append_right _ _ j

/-- **The labels on the ladder are at the stage `ω ^ 2`.** -/
theorem atStage_k1LadderLabel (t : Fin k1Ladder.{u}.card) :
    AtStage (ω ^ 2 : Ordinal.{u}) (k1LadderLabel t) := by
  induction t using Fin.addCases with
  | left d => rw [k1LadderLabel_castAdd]; exact atStage_k1AttLabel d
  | right j => rw [k1LadderLabel, Fin.append_right]; exact atStage_k1LabelTable _

/-- **The labelled ladder of the test with `K = 1`** as a stage type at the stage `ω ^ 2`. -/
noncomputable def k1LadderType : StageType.{u} (ω ^ 2) 4 where
  toScheme := k1Ladder
  label := k1LadderLabel
  isWellFormed := isWellFormed_k1Ladder
  isCoded := isCoded_k1Ladder
  isLawful := isLawful_k1LadderLabel
  atStage := atStage_k1LadderLabel

/-- The rows of the labelled ladder are consistent. -/
theorem isConsistent_k1LadderType : k1LadderType.{u}.rows.IsConsistent := isConsistent_k1Ladder

/-! ### The faces -/

/-- **The face of the attachment type on the left side is the test type with `k1Left`**: the
scheme is that of the face of `ProcessRank.k2AttachmentType`, and the labels are those of the
left copy. -/
theorem isTestType_k1Attachment_comap_leftEmb
    (hf : univ.map leftEmb ∈ k1AttachmentType.{u}.toCellScheme.faces) :
    IsTestType (k1AttachmentType.{u}.comap leftEmb hf) k1Left := by
  refine ⟨(isTestType_comap_leftEmb hf).1, fun i j hij ↦ ?_⟩
  change k1AttLabel (k2Attachment.cellMap leftEmb i) = _
  rw [cellMap_leftEmb hij]
  exact (ite_eq_left (by change (j : ℕ) + 0 < 4; omega)).trans (congrArg _ (attCell_attEmbLeft j))

/-- **The face of the attachment type on the right side is the test type with `k1Right`.** -/
theorem isTestType_k1Attachment_comap_rightEmb
    (hf : univ.map rightEmb ∈ k1AttachmentType.{u}.toCellScheme.faces) :
    IsTestType (k1AttachmentType.{u}.comap rightEmb hf) k1Right := by
  refine ⟨(isTestType_comap_rightEmb hf).1, fun i j hij ↦ ?_⟩
  change k1AttLabel (k2Attachment.cellMap rightEmb i) = _
  rw [cellMap_rightEmb hij]
  exact (ite_eq_right (by change ¬ (j : ℕ) + 4 < 4; omega)).trans (congrArg _
    (attCell_attEmbRight j))

/-- **The faces of the labelled ladder along a pure embedding are those of the attachment type**:
the ladder points have full scope. -/
theorem restrictFace_k1LadderType {f : Fin 2 ↪ Fin 4} (hf : ∃ x, x ∉ Set.range f) :
    StageType.restrictFace f k1LadderType.{u} = StageType.restrictFace f k1AttachmentType.{u} := by
  refine StageType.restrictFace_eq_of_strictMono (s := k1AttachmentType) (t := k1LadderType)
    (φ := Fin.castAdd _) f (Fin.strictMono_castAdd _)
    (Scheme.isLowerEmbedding_castAdd (S := k2Attachment) 1 _ _ k2AttachmentBase.noFull)
    (fun d ↦ Scheme.appendFullCellsScheme_scope_castAdd _ _ _ d)
    (Scheme.comap_rows_castAdd (h := k2AttachmentBase.noFull)) rfl rfl
    (fun d ↦ k1LadderLabel_castAdd d) fun z hz ↦ ?_
  obtain ⟨x, hx⟩ := hf
  induction z using Fin.addCases with
  | left d => exact ⟨d, rfl⟩
  | right j =>
    exfalso
    have hs : k1LadderType.{u}.toCellScheme.scope (Fin.natAdd _ j) = univ :=
      Scheme.appendFullCellsScheme_scope_natAdd _ _ _ j
    rw [hs, coe_univ] at hz
    exact hx (hz (Set.mem_univ x))

/-- **The face of the labelled ladder on `{0, 1}` is every test type with `k1Left`.** -/
theorem restrictFace_k1LadderType_left {p : StageType.{u} (ω ^ 2) 2} (hp : IsTestType p k1Left) :
    StageType.restrictFace leftEmb k1LadderType.{u} = some p := by
  have hf : univ.map leftEmb ∈ k1AttachmentType.{u}.toCellScheme.faces := by
    change univ.map leftEmb ∈ Geometry.intervalPlan univ
    decide
  rw [restrictFace_k1LadderType ⟨3, by
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd (congrArg Fin.val hi) (by decide)⟩,
    StageType.restrictFace_of_mem _ leftEmb hf, (isTestType_k1Attachment_comap_leftEmb hf).eq hp]

/-- **The face of the labelled ladder on `{2, 3}` is every test type with `k1Right`.** -/
theorem restrictFace_k1LadderType_right {q : StageType.{u} (ω ^ 2) 2}
    (hq : IsTestType q k1Right) : StageType.restrictFace rightEmb k1LadderType.{u} = some q := by
  have hf : univ.map rightEmb ∈ k1AttachmentType.{u}.toCellScheme.faces := by
    change univ.map rightEmb ∈ Geometry.intervalPlan univ
    decide
  rw [restrictFace_k1LadderType ⟨0, by
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd (congrArg Fin.val hi) (by decide)⟩,
    StageType.restrictFace_of_mem _ rightEmb hf,
    (isTestType_k1Attachment_comap_rightEmb hf).eq hq]

end VaughtConjecture.ProcessRank
