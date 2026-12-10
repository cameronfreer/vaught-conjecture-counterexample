/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1PositiveCaps
import VaughtConjecture.ProcessRank.SpanK2Span

/-!
# The four-point span of the test with `K = 1`, given mutual forcing

Process rank `ω₁`, the finite span of mutual rigidity: the legal mirrored grade-four scheme
`ProcessRank.k1Mirror4` of the test with `K = 1`, with the grade-four labels carried to the copies,
as for `K = 2` (`ProcessRank.k2SpanType`).

* **The labels** (`ProcessRank.k1SpanLabel`): a cell of the mirrored scheme carries the grade-four
  label of its original.  They are lawful (`ProcessRank.isLawful_k1SpanLabel`), and with them the
  mirrored scheme is a stage type at the stage `ω ^ 2` (`ProcessRank.k1SpanType`), legal
  (`ProcessRank.isLegal_k1SpanType`, from `ProcessRank.k1Mirror4_isLegal`).
* **The faces** (`ProcessRank.restrictFace_k1SpanType_left`,
  `ProcessRank.restrictFace_k1SpanType_right`): the faces along `leftEmb` and `rightEmb` are every
  test type with `k1Left` and with `k1Right`; the cells of scope inside a side are attachment cells,
  which carry the prescribed labels (`ProcessRank.restrictFace_k1SpanType`).

**Conditional**: the span of mutual rigidity `ProcessRank.K1SpanTarget` follows by pruning
(`StageType.pruneTarget`) from the two forcing statements `k1SpanType.ForcesTopsOf leftEmb rightEmb`
and `k1SpanType.ForcesTopsOf rightEmb leftEmb`, which are hypotheses here
(`ProcessRank.k1SpanTarget_of_forcing`).
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

/-- **The labels of the span**: the grade-four label of the original. -/
noncomputable def k1SpanLabel (z : Fin k1Mirror4.{u}.card) : Label.{u} :=
  k1Grade4Label (k1Grade4.mirrorOrig k2MF z)

/-- **The labels of the span are lawful**: the pullback of the lawful grade-four labels along the
saturated mirroring. -/
theorem isLawful_k1SpanLabel : k1Mirror4.{u}.rows.IsLawful k1SpanLabel :=
  (Scheme.mirrorData k1Grade4_hmix).isLawful_comp isLawful_k1Grade4Label
    (Scheme.saturated_mirrorData k1Grade4_hmix)

/-- **The span of the test with `K = 1`**: the mirrored grade-four scheme with the labels of the
originals, at the stage `ω ^ 2`. -/
noncomputable def k1SpanType : StageType.{u} (ω ^ 2) (2 + 2) where
  toScheme := k1Mirror4
  label := k1SpanLabel
  isWellFormed := k1Mirror4_isWellFormed
  isCoded := k1Mirror4_isCoded
  isLawful := isLawful_k1SpanLabel
  atStage _ := atStage_k1Grade4Label _

/-- **The span is legal.** -/
theorem isLegal_k1SpanType : k1SpanType.{u}.IsLegal := k1Mirror4_isLegal

/-- On the attachment cells the labels of the span are the prescribed labels. -/
theorem k1SpanLabel_k1AttM (e : Fin k2AttachmentBase.{u}.S.card) :
    k1SpanLabel (k1AttM e) = k1AttLabel e := by
  unfold k1SpanLabel
  rw [Scheme.mirrorOrig_castAdd]
  exact k1Grade4Label_k1Att4 e

/-- **The faces of the span inside a proper face containing no mixed face are those of the
attachment type.** -/
theorem restrictFace_k1SpanType {f : Fin 2 ↪ Fin (2 + 2)} {F : Finset (Fin 4)} (hF : F ≠ univ)
    (hFm : ∀ U ∈ k2MF, ¬ U ⊆ F) (hf : ∀ x ∈ Set.range f, x ∈ F) :
    StageType.restrictFace f k1SpanType.{u} = StageType.restrictFace f k1AttachmentType.{u} :=
  StageType.restrictFace_eq_of_strictMono (s := k1AttachmentType) (t := k1SpanType)
    (φ := k1AttM) f (fun _ _ h ↦ h) isLowerEmbedding_k1Att_k1Mirror4 k1Mirror4_scope_k1AttM
    comap_rows_k1Att_k1Mirror4 rfl rfl k1SpanLabel_k1AttM fun z hz ↦
      k1Mirror4_mem_range_of_subset hF hFm z fun x hx ↦ hf x (hz hx)

/-- **The left face of the span is every test type with `k1Left`.** -/
theorem restrictFace_k1SpanType_left {p : StageType.{u} (ω ^ 2) 2}
    (hp : IsTestType p k1Left) : StageType.restrictFace leftEmb k1SpanType.{u} = some p := by
  rw [restrictFace_k1SpanType (F := leftFace) (by decide)
    (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).1) fun x hx ↦ mem_leftFace_of_mem_range hx]
  have hf : univ.map leftEmb ∈ k1AttachmentType.{u}.toCellScheme.faces := by
    change univ.map leftEmb ∈ Geometry.intervalPlan univ
    decide
  rw [StageType.restrictFace_of_mem _ leftEmb hf,
    (isTestType_k1Attachment_comap_leftEmb hf).eq hp]

/-- **The right face of the span is every test type with `k1Right`.** -/
theorem restrictFace_k1SpanType_right {p : StageType.{u} (ω ^ 2) 2}
    (hp : IsTestType p k1Right) : StageType.restrictFace rightEmb k1SpanType.{u} = some p := by
  rw [restrictFace_k1SpanType (F := rightFace) (by decide)
    (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).2) fun x hx ↦ mem_rightFace_of_mem_range hx]
  have hf : univ.map rightEmb ∈ k1AttachmentType.{u}.toCellScheme.faces := by
    change univ.map rightEmb ∈ Geometry.intervalPlan univ
    decide
  rw [StageType.restrictFace_of_mem _ rightEmb hf,
    (isTestType_k1Attachment_comap_rightEmb hf).eq hp]

/-- **The span of mutual rigidity of the test with `K = 1`, conditional on mutual forcing**: given
the two forcing statements (hypotheses here), pruning (`StageType.pruneTarget`) gives a legal type
on the same scheme with the same faces, every test type with `k1Left` along `leftEmb` and every
one with `k1Right` along `rightEmb`, in which both cores are rigid. -/
theorem k1SpanTarget_of_forcing
    (hl : k1SpanType.{u}.ForcesTopsOf leftEmb rightEmb)
    (hr : k1SpanType.{u}.ForcesTopsOf rightEmb leftEmb) : K1SpanTarget.{u} := by
  intro p q hp hq _ _
  obtain ⟨D, hD, -, hi, hj, hri, hrj⟩ := StageType.pruneTarget k1SpanType leftEmb rightEmb
    isLegal_k1SpanType hl hr
  exact ⟨D, leftEmb, rightEmb, disjoint_range_leftEmb_rightEmb, hD,
    hi.trans (restrictFace_k1SpanType_left hp), hj.trans (restrictFace_k1SpanType_right hq), hri,
    hrj⟩

end VaughtConjecture.ProcessRank
