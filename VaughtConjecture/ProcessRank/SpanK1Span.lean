/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1PositiveCaps
import VaughtConjecture.ProcessRank.SpanK2Span

/-!
# The four-point span of mutual rigidity of the test with `K = 1`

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

* **Pruning** (`ProcessRank.k1SpanTarget_of_forcing`): the span of mutual rigidity
  `ProcessRank.K1SpanTarget` follows by `StageType.pruneTarget` from the two forcing statements
  `k1SpanType.ForcesTopsOf leftEmb rightEmb` and `k1SpanType.ForcesTopsOf rightEmb leftEmb`, taken
  as hypotheses there.
* **Mutual forcing** (`ProcessRank.k1Span_mem_of_side`, for the side `s`): every admissible top
  support containing the copies of `c₀` and `c₀₁` on one side contains their copies on the other.
  Both apex labels are proper, so the forcing runs through the grade one.  The witness of the
  support is `⊤` at the copy of `c₀`, and availability gives a ladder point `u` labelled `⊤`, a top
  cell of the span.  On the ladder points the span reads the positive table of the attachment
  labels at the ladder indices of a member with their ranks
  (`ProcessRank.exists_k1Grade4Label_k1Lad4`), so the member of `u` agrees with those ranks up to
  the rank of `⊤`, and is separated (`ProcessRank.k1Member_isSeparated_of_posTable_eq_top`): its
  apex ranks are those of the proper apex labels, below the rank of `⊤`.  Admission makes it equal
  on the two copies of each designated cell, the row of `u` reads them equally
  (`ProcessRank.k1Mirror4_rowAt_k1Lad4_k1AttM`), and locality of the witness at `u`
  (`ProcessRank.k1Mirror4_locality_one`) carries the equality.  The two forcing statements follow
  (`ProcessRank.k1SpanType_forcesTopsOf_left_right`,
  `ProcessRank.k1SpanType_forcesTopsOf_right_left`), and with them the span of mutual rigidity
  (`ProcessRank.k1SpanTarget`), with no remaining premise.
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

/-! ### The labels of the span on the ladder points -/

set_option quotPrecheck false in
/-- The index of a ladder point for a member. -/
local notation "idx" => ladderIndex 8 k1Prof Prod.fst (Scheme.ladderCeil k1Prof)

/-- **The grade-four labels on the ladder points**: some restricted member `m` with the rank vector
of the attachment labels reads, at every ladder point `p`, the positive table of the attachment
labels at the ladder index of `m` at `p`.  The three upper decoders restore, one grade at a time,
the positive table of the state from that of its code
(`Label.upperDecoderAt_posTable_orbitCode`), and the codes have the rank vector of the state
(`Label.rankVector_orbitCode`). -/
theorem exists_k1Grade4Label_k1Lad4 :
    ∃ m : K1Member.{u}, (∀ d, k1Prof m d = rankVector (fun e ↦ k1AttLabel.{u} e) d) ∧
      ∀ p, k1Grade4Label (k1Lad4 p) = posTable (fun e ↦ k1AttLabel.{u} e) (idx m p) := by
  have h3 := orbitCode_mem_k1Cat3 (k1Code4_mem.{u})
  have h2 := orbitCode_mem_k1Cat2 h3
  have hA0 : k1AttLabel.{u} (0 : Fin 8) ≠ ⊥ := by simp [k1AttLabel, attCell, k1Left]
  have hAv : ∀ d : Fin k2AttachmentBase.{u}.S.card, IsSelfVisible 1 (k1AttLabel d) :=
    k2AttachmentBase.isSelfVisible_one_of_isLawful isLawful_k1AttLabel
  refine ⟨K1Member.ofState (k1Cat2_hyps h2).1 (k1Cat2_hyps h2).2, fun d ↦ ?_, fun p ↦ ?_⟩
  · rw [k1Prof_ofState_eq h2, Label.rankVector_orbitCode, Label.rankVector_orbitCode]
    exact Label.rankVector_orbitCode d
  · unfold k1Grade4Label
    rw [k1Phi4_castAdd]
    unfold k1Sec4
    rw [k1Phi3_castAdd]
    unfold k1Sec3
    rw [k1Phi_castAdd, k1ControllerRow_of_mem h2, Fin.append_right, Scheme.baseIndex_natAdd,
      Equiv.symm_apply_apply,
      Label.upperDecoderAt_posTable_orbitCode le_rfl (mem_k1Cat3.mp h3).2.2.1
        ⟨(0 : Fin 8), fun h ↦ hA0 (orbitCode_eq_bot_iff.mp (orbitCode_eq_bot_iff.mp h))⟩,
      Label.upperDecoderAt_posTable_orbitCode (by decide) (mem_k1Cat4.mp k1Code4_mem).2.2.1
        ⟨(0 : Fin 8), fun h ↦ hA0 (orbitCode_eq_bot_iff.mp h)⟩]
    exact Label.upperDecoderAt_posTable_orbitCode (by decide) hAv ⟨(0 : Fin 8), hA0⟩ _

/-- **A positive table at the top**: if the positive table of the attachment labels is `⊤` at an
index `j`, some cell labelled `⊤` has rank at most `j`. -/
theorem exists_eq_top_of_posTable_eq_top {j : ℕ}
    (h : posTable (fun e ↦ k1AttLabel.{u} e) j = ⊤) :
    ∃ e : Fin k2AttachmentBase.{u}.S.card, k1AttLabel.{u} e = ⊤ ∧
      rankVector (fun e ↦ k1AttLabel.{u} e) e ≤ j := by
  classical
  unfold posTable at h
  by_cases hj : j = 0
  · rw [ite_eq_left hj] at h
    exact absurd h bot_ne_top
  rw [ite_eq_right hj] at h
  have hv : valueTable (fun e ↦ k1AttLabel.{u} e) j = ⊤ := by
    rcases le_total (valueTable (fun e ↦ k1AttLabel.{u} e) j) 1 with h1 | h1
    · rw [max_eq_right h1] at h
      exact absurd h (fun h' ↦ WithTop.coe_ne_top (WithBot.coe_injective h'))
    · rwa [max_eq_left h1] at h
  by_contra hne
  push Not at hne
  have hlt : valueTable (fun e ↦ k1AttLabel.{u} e) j < ⊤ := by
    unfold valueTable
    refine (Finset.sup_lt_iff (bot_lt_top)).mpr fun e he ↦ lt_top_iff_ne_top.mpr fun h' ↦ ?_
    exact absurd (mem_filter.mp he).2 (not_le.mpr (hne e h'))
  exact absurd hv hlt.ne

/-- The attachment labels at the designated fields are `⊤`. -/
theorem k1AttLabel_attField_of_isDesignated {x : Fin 4 ⊕ Fin 4} (hx : IsDesignated k1Tops x) :
    k1AttLabel.{u} (attField x) = ⊤ := by
  rcases x with c | c <;> rcases hx with h | h <;> (change c = _ at h; subst h; rfl)

/-- The attachment labels at the undesignated fields are below `⊤`. -/
theorem k1AttLabel_attField_lt_top {x : Fin 4 ⊕ Fin 4} (hx : ¬ IsDesignated k1Tops x) :
    k1AttLabel.{u} (attField x) < ⊤ := by
  have h1 : fieldCell x = 1 ∨ fieldCell x = 3 :=
    (by decide : ∀ c : Fin 4, ¬ (c = 0 ∨ c = 2) → c = 1 ∨ c = 3) _ hx
  rcases x with c | c <;> rcases h1 with h | h <;> (change c = _ at h; subst h) <;>
    exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)

/-- **A member agreeing with the attachment labels up to the rank of `⊤` is separated**: if the
positive table of the attachment labels is `⊤` at an index `j` up to which a restricted member `m`
agrees with the ranks of the attachment labels, the designated fields of `m` have ranks at least
the rank of `⊤`, and the others (the cell `c₁` and the apex, on both sides) the ranks of their
proper labels, below it. -/
theorem k1Member_isSeparated_of_posTable_eq_top {mA m : K1Member.{u}}
    (hmA : ∀ d, k1Prof mA d = rankVector (fun e ↦ k1AttLabel.{u} e) d) {j : ℕ}
    (hj : j ≤ rankCut 8 (k1Prof mA) (k1Prof m))
    (htop : posTable (fun e ↦ k1AttLabel.{u} e) j = ⊤) :
    IsSeparated k1Tops fun x ↦ m.ranks x := by
  obtain ⟨e, heA, hej⟩ := exists_eq_top_of_posTable_eq_top htop
  set A : Fin k2AttachmentBase.{u}.S.card → Label.{u} := fun e ↦ k1AttLabel e with hA
  set rT := rankVector A e with hrT
  have hag (d : Fin k2AttachmentBase.{u}.S.card) :
      min (rankVector A d) rT = min (k1Prof m d) rT := by
    rw [← show k1Prof mA d = rankVector A d from hmA d]
    exact ((rankAgree_rankCut 8 _ _).mono (hej.trans hj)) d
  have hrT0 : 0 < rT := Nat.pos_of_ne_zero fun h ↦ by
    rw [hrT, rankVector_eq_zero_iff] at h
    exact bot_ne_top (h.symm.trans heA)
  intro x hx
  have hxA : A (attField x) = ⊤ := k1AttLabel_attField_of_isDesignated hx
  have hxr : rankVector A (attField x) = rT := by
    change valueRank A (A (attField x)) = valueRank A (A e)
    rw [hxA, show A e = ⊤ from heA]
  have hxm : rT ≤ m.ranks x := by
    have h := hag (attField x)
    rw [hxr, min_self, k1Prof_attField] at h
    exact min_eq_right_iff.mp h.symm
  refine ⟨(bot_lt_iff_ne_bot.mpr fun h ↦ ?_), fun y hy ↦ ?_⟩
  · have h0 : m.ranks x = 0 := h
    omega
  · have hyA : A (attField y) < A e := (show A e = ⊤ from heA) ▸ k1AttLabel_attField_lt_top hy
    have hyr : rankVector A (attField y) < rT :=
      valueRank_lt_valueRank (fun h ↦ bot_ne_top (h.symm.trans heA)) hyA
    have h := hag (attField y)
    rw [min_eq_left hyr.le, k1Prof_attField] at h
    have hym : m.ranks y < rT := by
      by_contra hc
      push Not at hc
      rw [min_eq_right hc] at h
      exact absurd h hyr.ne
    exact hym.trans_le hxm

/-! ### Mutual forcing -/

/-- **The cells of full scope at the grade one of the mirrored scheme are the ladder points.** -/
theorem k1Mirror4_eq_k1Lad4_of_gradedIndex_one {u : Fin k1Mirror4.{u}.card}
    (hu : k1Mirror4.{u}.toCellScheme.gradedIndex u = ((univ : Finset (Fin 4)), 1)) :
    ∃ p, u = Fin.castAdd _ (k1Lad4 p) := by
  induction u using Fin.addCases with
  | right j =>
    exfalso
    have hs : univ ⊆ k1Mirror4.{u}.toCellScheme.scope (Fin.natAdd _ j) := hu.ge.1
    rw [Scheme.scope_mirror_natAdd] at hs
    exact (mixedFacesOf_spec _ ((k1Grade4.copyEquiv k2MF).symm j).2.1).2 (univ_subset_iff.mp hs)
  | left c =>
    rw [Scheme.gradedIndex_mirror_castAdd (hmix := k1Grade4_hmix)] at hu
    obtain ⟨p, rfl⟩ := k1Grade4_hone c hu
    exact ⟨p, rfl⟩

/-- **A ladder point reads an attachment cell of grade one** through its ceiling and the rank of
its member at that cell. -/
theorem k1Mirror4_rowAt_k1Lad4_k1AttM (p : Scheme.LadderPt k2AttachmentBase.{u}.S K1Member.{u} 8)
    {e : Fin k2AttachmentBase.{u}.S.card} (he : k2AttachmentBase.{u}.S.toCellScheme.grade e = 1) :
    k1Mirror4.{u}.rowAt (Fin.castAdd _ (k1Lad4 p)) (k1AttM e) =
      ladderSource (Scheme.ladderCeil k1Prof p) (k1Prof p.1 e) := by
  rw [Scheme.rowAt_mirror_castAdd (hmix := k1Grade4_hmix), k1Grade4_hrowLA p e he,
    k1Grade4_hrowLL p (p.1, Sum.inr e),
    ladderIndex_parent (Scheme.ladderCeil_le k1Prof_le) (p.1, Sum.inr e)]
  rfl

/-- **Locality at a top cell of full scope at the grade one**, on the attachment cells of grade
one: a lawful labelling `w` of the mirrored scheme with `w u = ⊤` is, on these cells, the image of
the row of `u` under a transformation witness, capped by its suppressor at the grade one. -/
theorem k1Mirror4_locality_one {w : Fin k1Mirror4.{u}.card → Label.{u}}
    (hw : k1Mirror4.{u}.rows.IsLawful w) {u : Fin k1Mirror4.{u}.card}
    (hu : k1Mirror4.{u}.toCellScheme.gradedIndex u = ((univ : Finset (Fin 4)), 1))
    (hwu : w u = ⊤) :
    ∃ g σ, IsWitness g σ ∧ ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e = 1 →
      w (k1AttM e) = min (σ (k1Mirror4.{u}.rowAt u (k1AttM e))) (g 1) := by
  obtain ⟨g, σ, hgσ, h⟩ := hw.locality u
  refine ⟨g, σ, hgσ, fun e he1 ↦ ?_⟩
  have hmem : k1AttM e ∈
      k1Mirror4.{u}.toCellScheme.below (k1Mirror4.{u}.toCellScheme.gradedIndex u) := by
    rw [CellScheme.mem_below, hu, k1Mirror4_gradedIndex_k1AttM]
    exact ⟨subset_univ _, he1.le⟩
  have he : min (w (k1AttM e)) (w u) = min (σ (k1Mirror4.{u}.rows.row u ⟨k1AttM e, hmem⟩))
      (g (k1Mirror4.{u}.toCellScheme.grade (k1AttM e))) := h ⟨k1AttM e, hmem⟩
  rw [hwu, min_top_right] at he
  rw [he, Scheme.rowAt_of_mem hmem]
  exact congrArg (min _) (congrArg g
    ((congrArg Prod.snd (k1Mirror4_gradedIndex_k1AttM e)).trans he1))

/-- **Mutual forcing, one side at a time**: every admissible top support of the span containing
the copies of both designated cells `c₀` and `c₀₁` on the side `s` contains their copies on the
other side.  The witness `w` of the support is `⊤` at the copy of `c₀` on the side, so
availability gives a ladder point `u` of full scope at the grade one with `w u = ⊤`; it is a top
cell of the span, so the positive table of the attachment labels is `⊤` at its index
(`ProcessRank.exists_k1Grade4Label_k1Lad4`), and its member is separated
(`ProcessRank.k1Member_isSeparated_of_posTable_eq_top`), hence admitted with equal ranks on the
two copies of each designated cell.  The row of `u` reads the two copies equally
(`ProcessRank.k1Mirror4_rowAt_k1Lad4_k1AttM`), and locality of `w` at `u`
(`ProcessRank.k1Mirror4_locality_one`) carries the equality to `w`. -/
theorem k1Span_mem_of_side (s : Bool) {H : Set (Fin k1SpanType.{u}.card)}
    (hH : k1SpanType.{u}.IsAdmissibleTopSupport H)
    (hs : ∀ c ∈ k1Tops, k1AttM (attField (sideField s c)) ∈ H) {c : Fin 4} (hc : c ∈ k1Tops) :
    k1AttM (attField (sideField (!s) c)) ∈ H := by
  rcases hH with ⟨⟨S', lab, hwf, hcod, hlaw, hat⟩, hL, hs', h'⟩
  change S' = k1SpanType.toScheme at hs'
  subst hs'
  have hmem : ∀ j, lab j = ⊤ ↔ j ∈ H := fun j ↦ (h' j j rfl).2.1
  have hagree : ∀ j, k1SpanLabel j ≠ ⊤ → lab j = k1SpanLabel j := by
    intro j hj
    have h1 := (h' j j rfl).1
    dsimp only [k1SpanType] at h1
    exact h1 hj
  -- the copy of `c₀` on the side is `⊤`
  have h0 : lab (k1AttM (attField (sideField s 0))) = ⊤ := (hmem _).mpr (hs 0 (.inl rfl))
  -- availability into a ladder point
  set t0 : Fin k1Mirror4.{u}.card := Fin.castAdd _ (k1Lad4 (k1LabelMember, Sum.inl (0 : Fin 8)))
    with ht0
  have ht0g : k1Mirror4.{u}.toCellScheme.gradedIndex t0 = ((univ : Finset (Fin 4)), 1) :=
    (Scheme.gradedIndex_mirror_castAdd (hmix := k1Grade4_hmix) _).trans (k1Grade4_hlad _)
  have hc0g : k2AttachmentBase.{u}.S.toCellScheme.grade (attField (sideField s 0)) = 1 := by
    cases s <;> rfl
  have hs0 : k1Mirror4.{u}.toCellScheme.scope t0 = univ := congrArg Prod.fst ht0g
  obtain ⟨u, hu, hle⟩ := hlaw.availability (k1AttM (attField (sideField s 0))) t0
    (hs0 ▸ subset_univ _)
    (((congrArg Prod.snd (k1Mirror4_gradedIndex_k1AttM _)).trans hc0g).trans
      (congrArg Prod.snd ht0g).symm)
  have hu1 := hu.trans ht0g
  have hwu : lab u = ⊤ := top_le_iff.mp (h0 ▸ hle)
  have hDu : k1SpanLabel u = ⊤ := by
    by_contra hne
    exact hne ((hagree u hne).symm.trans hwu)
  obtain ⟨p, rfl⟩ := k1Mirror4_eq_k1Lad4_of_gradedIndex_one hu1
  -- the member of `u` is separated, hence equal on the two copies
  obtain ⟨mA, hmA, hlab⟩ := exists_k1Grade4Label_k1Lad4.{u}
  have htop : posTable (fun e ↦ k1AttLabel.{u} e) (idx mA p) = ⊤ := by
    rw [← hlab p, ← hDu]
    unfold k1SpanLabel
    rw [Scheme.mirrorOrig_castAdd]
  have hsep := k1Member_isSeparated_of_posTable_eq_top hmA (min_le_left _ _) htop
  have hadm : p.1.ranks (Sum.inl c) = p.1.ranks (Sum.inr c) := p.1.2.2.2.2 le_rfl hsep c hc
  -- the rows at the two copies agree
  have hcg (b : Bool) :
      k2AttachmentBase.{u}.S.toCellScheme.grade (attField (sideField b c)) = 1 := by
    rcases hc with rfl | rfl <;> cases b <;> rfl
  have hrow :
      k1Mirror4.{u}.rowAt (Fin.castAdd _ (k1Lad4 p)) (k1AttM (attField (sideField (!s) c))) =
        k1Mirror4.{u}.rowAt (Fin.castAdd _ (k1Lad4 p)) (k1AttM (attField (sideField s c))) := by
    rw [k1Mirror4_rowAt_k1Lad4_k1AttM p (hcg _), k1Mirror4_rowAt_k1Lad4_k1AttM p (hcg _),
      k1Prof_attField, k1Prof_attField]
    cases s
    · exact congrArg _ hadm.symm
    · exact congrArg _ hadm
  obtain ⟨g, σ, -, hloc⟩ := k1Mirror4_locality_one (w := lab) hlaw hu1 hwu
  refine (hmem _).mp ?_
  rw [hloc _ (hcg _), hrow, ← hloc _ (hcg _)]
  exact (hmem _).mpr (hs c hc)

/-! ### Visible top cells -/

/-- The attachment cells of the span keep their scopes. -/
theorem k1SpanType_scope_k1AttM (e : Fin k2AttachmentBase.{u}.S.card) :
    k1SpanType.{u}.toCellScheme.scope (k1AttM e) = k2AttachmentBase.{u}.S.toCellScheme.scope e :=
  k1Mirror4_scope_k1AttM e

/-- An attachment cell whose scope is contained in the image of `f` is visible through `f`. -/
theorem k1AttM_mem_visibleCells {f : Fin 2 ↪ Fin (2 + 2)} {e : Fin k2AttachmentBase.{u}.S.card}
    (he : attScope e ⊆ univ.map f) : k1AttM e ∈ k1SpanType.{u}.visibleCells f := by
  refine Scheme.mem_visibleCells.mpr fun x hx ↦ ?_
  rw [Finset.mem_coe, k1SpanType_scope_k1AttM] at hx
  obtain ⟨a, -, rfl⟩ := mem_map.mp (he hx)
  exact ⟨a, rfl⟩

/-- **The top cells of the span visible through `leftEmb`** are the left copies of the top
cells. -/
theorem eq_of_mem_visibleCells_k1Left {d : Fin k1SpanType.{u}.card}
    (hd : d ∈ k1SpanType.{u}.visibleCells leftEmb) (ht : k1SpanLabel d = ⊤) :
    ∃ c ∈ k1Tops, d = k1AttM (attField (.inl c)) := by
  have hsub := Scheme.mem_visibleCells.mp hd
  obtain ⟨e, rfl⟩ := k1Mirror4_mem_range_of_subset (F := leftFace) (by decide)
    (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).1) d
    fun x hx ↦ mem_leftFace_of_mem_range (hsub hx)
  rw [k1SpanType_scope_k1AttM] at hsub
  have hs : k2AttachmentBase.{u}.S.toCellScheme.scope e ⊆ leftFace := fun x hx ↦
    mem_leftFace_of_mem_range (hsub hx)
  have hlt := (by decide : ∀ e : Fin 8, attScope e ⊆ leftFace → (e : ℕ) < 4) e hs
  obtain ⟨c, rfl⟩ : ∃ c : Fin 4, e = attField (.inl c) := ⟨⟨e, hlt⟩, Fin.ext rfl⟩
  rw [k1SpanLabel_k1AttM] at ht
  exact ⟨c, by_contra fun hc ↦ (k1AttLabel_attField_lt_top (x := .inl c) hc).ne ht, rfl⟩

/-- **The top cells of the span visible through `rightEmb`** are the right copies of the top
cells. -/
theorem eq_of_mem_visibleCells_k1Right {d : Fin k1SpanType.{u}.card}
    (hd : d ∈ k1SpanType.{u}.visibleCells rightEmb) (ht : k1SpanLabel d = ⊤) :
    ∃ c ∈ k1Tops, d = k1AttM (attField (.inr c)) := by
  have hsub := Scheme.mem_visibleCells.mp hd
  obtain ⟨e, rfl⟩ := k1Mirror4_mem_range_of_subset (F := rightFace) (by decide)
    (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).2) d
    fun x hx ↦ mem_rightFace_of_mem_range (hsub hx)
  rw [k1SpanType_scope_k1AttM] at hsub
  have hs : k2AttachmentBase.{u}.S.toCellScheme.scope e ⊆ rightFace := fun x hx ↦
    mem_rightFace_of_mem_range (hsub hx)
  have hlt := (by decide : ∀ e : Fin 8, attScope e ⊆ rightFace → 4 ≤ (e : ℕ)) e hs
  have he8 : (e : ℕ) < 8 := e.2
  obtain ⟨c, rfl⟩ : ∃ c : Fin 4, e = attField (.inr c) :=
    ⟨⟨e - 4, by omega⟩, Fin.ext (show (e : ℕ) = (e : ℕ) - 4 + 4 by omega)⟩
  rw [k1SpanLabel_k1AttM] at ht
  exact ⟨c, by_contra fun hc ↦ (k1AttLabel_attField_lt_top (x := .inr c) hc).ne ht, rfl⟩

/-- The left copies of the top cells are top cells of the span visible through `leftEmb`. -/
theorem k1Span_left_top {H : Set (Fin k1SpanType.{u}.card)}
    (hleft : ∀ d ∈ k1SpanType.{u}.visibleCells leftEmb, k1SpanType.label d = ⊤ → d ∈ H)
    {c : Fin 4} (hc : c ∈ k1Tops) : k1AttM (attField (.inl c)) ∈ H :=
  hleft _ (k1AttM_mem_visibleCells ((by decide : ∀ c : Fin 4,
    attScope (attField.{u} (.inl c)) ⊆ univ.map leftEmb) c))
    ((k1SpanLabel_k1AttM _).trans (k1AttLabel_attField_of_isDesignated hc))

/-- The right copies of the top cells are top cells of the span visible through `rightEmb`. -/
theorem k1Span_right_top {H : Set (Fin k1SpanType.{u}.card)}
    (hright : ∀ d ∈ k1SpanType.{u}.visibleCells rightEmb, k1SpanType.label d = ⊤ → d ∈ H)
    {c : Fin 4} (hc : c ∈ k1Tops) : k1AttM (attField (.inr c)) ∈ H :=
  hright _ (k1AttM_mem_visibleCells ((by decide : ∀ c : Fin 4,
    attScope (attField.{u} (.inr c)) ⊆ univ.map rightEmb) c))
    ((k1SpanLabel_k1AttM _).trans (k1AttLabel_attField_of_isDesignated hc))

/-- **The left core forces the top cells of the right core** (`ProcessRank.k1Span_mem_of_side` on
the side `{0, 1}`). -/
theorem k1SpanType_forcesTopsOf_left_right : k1SpanType.{u}.ForcesTopsOf leftEmb rightEmb := by
  intro H hH hleft d hd hdt
  obtain ⟨c, hc, rfl⟩ := eq_of_mem_visibleCells_k1Right hd hdt
  exact k1Span_mem_of_side false hH (fun c' hc' ↦ k1Span_left_top hleft hc') hc

/-- **The right core forces the top cells of the left core** (`ProcessRank.k1Span_mem_of_side` on
the side `{2, 3}`). -/
theorem k1SpanType_forcesTopsOf_right_left : k1SpanType.{u}.ForcesTopsOf rightEmb leftEmb := by
  intro H hH hright d hd hdt
  obtain ⟨c, hc, rfl⟩ := eq_of_mem_visibleCells_k1Left hd hdt
  exact k1Span_mem_of_side true hH (fun c' hc' ↦ k1Span_right_top hright hc') hc

/-! ### The span of mutual rigidity -/

/-- **The span of mutual rigidity of the test with `K = 1`**: the two forcing statements hold
(`ProcessRank.k1SpanType_forcesTopsOf_left_right`,
`ProcessRank.k1SpanType_forcesTopsOf_right_left`), and pruning gives the span
(`ProcessRank.k1SpanTarget_of_forcing`). -/
theorem k1SpanTarget : K1SpanTarget.{u} :=
  k1SpanTarget_of_forcing k1SpanType_forcesTopsOf_left_right k1SpanType_forcesTopsOf_right_left

end VaughtConjecture.ProcessRank
