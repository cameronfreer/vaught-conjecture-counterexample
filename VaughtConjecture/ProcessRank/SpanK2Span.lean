/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK2PositiveCaps
import VaughtConjecture.ProcessRank.SpanPrune

/-!
# The span of mutual rigidity of the test with `K = 2`

Process rank `ω₁`, the finite span of mutual rigidity: the legal mirrored grade-four scheme
`ProcessRank.k2Mirror4` with the grade-four labels carried to the copies, its two faces, mutual
forcing of the two cores, and the span of mutual rigidity `ProcessRank.k2SpanTarget`.

* **The labels** (`ProcessRank.k2SpanLabel`): a cell of the mirrored scheme carries the grade-four
  label of its original.  They are lawful (`ProcessRank.isLawful_k2SpanLabel`, the pullback of a
  lawful section along a saturated mirroring), and with them the mirrored scheme is a stage type
  at the stage `ω ^ 2` (`ProcessRank.k2SpanType`), legal (`ProcessRank.isLegal_k2SpanType`, from
  `ProcessRank.k2Mirror4_isLegal`).
* **The faces** (`ProcessRank.restrictFace_k2SpanType_leftEmb`,
  `ProcessRank.restrictFace_k2SpanType_rightEmb`): the cells of scope inside `{0, 1}` or inside
  `{2, 3}` are attachment cells, which carry the prescribed labels, so the faces along `leftEmb`
  and `rightEmb` are those of the attachment type.
* **A test type is determined by its labels** (`ProcessRank.IsTestType.eq`): the scheme is the test
  scheme and the labels are given, and the remaining fields of a stage type are propositions.  So
  the faces are every test type with the labels `k2Left` and `k2Right`
  (`ProcessRank.restrictFace_k2SpanType_left`, `ProcessRank.restrictFace_k2SpanType_right`); no
  data beyond the labels is needed, and legality of the given types is not used.
* **Forcing** (`ProcessRank.k2SpanType_forcesTopsOf_left_right`,
  `ProcessRank.k2SpanType_forcesTopsOf_right_left`).  Let `w` witness an admissible top support
  containing the top cells of one face.  The apex of that face is `⊤` in `w`, so availability gives
  a cell `u` of full scope at the grade two with `w u = ⊤` (`ProcessRank.k2Mirror4_exists_top_two`).
  Since `w` agrees with the span off its tops, `u` is a top cell of the span; it is the controller
  of a catalogue state `R`, read on the attachment cells
  (`ProcessRank.k2Mirror4_rowAt_of_gradedIndex_two`).  Locality of the span at `u` sends the
  designated fields of `R` to `⊤` and the others to proper labels, so `R` is separated
  (`ProcessRank.isSeparated_of_k2SpanLabel_eq_top`), and admission at the grade two makes it equal
  on the two copies of every top cell.  Locality of `w` at `u` then gives `w` equal on the two
  copies (`ProcessRank.k2Span_agree_of_top`), so the top cells of the other face are `⊤` in `w`.
* **The span of mutual rigidity** (`ProcessRank.k2SpanTarget`): pruning
  (`StageType.pruneTarget`) turns the span of mutual forcing into a span of mutual rigidity with
  the same faces, along `leftEmb` and `rightEmb`, whose ranges are disjoint
  (`ProcessRank.disjoint_range_leftEmb_rightEmb`).
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

/-! ### Test types -/

/-- **A test type is determined by its labels.** -/
theorem IsTestType.eq {α : Ordinal.{u}} {p q : StageType.{u} α 2} {ℓ : Fin 4 → Label.{u}}
    (hp : IsTestType p ℓ) (hq : IsTestType q ℓ) : p = q := by
  refine StageType.ext (hp.1.trans hq.1.symm) fun i j hij ↦ ?_
  have hcard : p.card = 4 := congrArg Scheme.card hp.1
  let k : Fin 4 := ⟨i, hcard ▸ i.2⟩
  exact (hp.2 i k rfl).trans (hq.2 j k hij.symm).symm

/-! ### The labelled span -/

/-- **The labels of the span**: the grade-four label of the original. -/
noncomputable def k2SpanLabel (z : Fin k2Mirror4.{u}.card) : Label.{u} :=
  k2Grade4Label (k2Grade4.mirrorOrig k2MF z)

/-- **The labels of the span are lawful**: the pullback of the lawful grade-four labels along the
saturated mirroring. -/
theorem isLawful_k2SpanLabel : k2Mirror4.{u}.rows.IsLawful k2SpanLabel :=
  (Scheme.mirrorData k2Grade4_hmix).isLawful_comp isLawful_k2Grade4Label
    (Scheme.saturated_mirrorData k2Grade4_hmix)

/-- **The span of the test with `K = 2`**: the mirrored grade-four scheme with the labels of the
originals, at the stage `ω ^ 2`. -/
noncomputable def k2SpanType : StageType.{u} (ω ^ 2) (2 + 2) where
  toScheme := k2Mirror4
  label := k2SpanLabel
  isWellFormed := k2Mirror4_isWellFormed
  isCoded := k2Mirror4_isCoded
  isLawful := isLawful_k2SpanLabel
  atStage _ := atStage_k2Grade4Label _

/-- **The span is legal.** -/
theorem isLegal_k2SpanType : k2SpanType.{u}.IsLegal := k2Mirror4_isLegal

/-- On the attachment cells the labels of the span are the prescribed labels. -/
theorem k2SpanLabel_k2AttM (e : Fin k2AttachmentBase.{u}.S.card) :
    k2SpanLabel (k2AttM e) = k2AttLabel e := by
  unfold k2SpanLabel
  rw [Scheme.mirrorOrig_castAdd]
  exact k2Grade4Label_att e

/-- **The faces of the span inside `{0, 1}` or `{2, 3}` are those of the attachment type.** -/
theorem restrictFace_k2SpanType {f : Fin 2 ↪ Fin (2 + 2)} {F : Finset (Fin 4)} (hF : F ≠ univ)
    (hFm : ∀ U ∈ k2MF, ¬ U ⊆ F) (hf : ∀ x ∈ Set.range f, x ∈ F) :
    StageType.restrictFace f k2SpanType.{u} = StageType.restrictFace f k2AttachmentType.{u} :=
  StageType.restrictFace_eq_of_strictMono (s := k2AttachmentType) (t := k2SpanType)
    (φ := k2AttM) f (fun _ _ h ↦ h) isLowerEmbedding_k2Att_k2Mirror4 k2Mirror4_scope_k2AttM
    comap_rows_k2Att_k2Mirror4 rfl rfl k2SpanLabel_k2AttM fun z hz ↦
      k2Mirror4_mem_range_of_subset hF hFm z fun x hx ↦ hf x (hz hx)

/-- **The left face of the span is the test type with `k2Left`.** -/
theorem restrictFace_k2SpanType_leftEmb :
    ∃ p, StageType.restrictFace leftEmb k2SpanType.{u} = some p ∧ IsTestType p k2Left := by
  rw [restrictFace_k2SpanType (F := leftFace) (by decide)
    (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).1) fun x hx ↦ mem_leftFace_of_mem_range hx]
  exact exists_restrictFace_leftEmb

/-- **The right face of the span is the test type with `k2Right`.** -/
theorem restrictFace_k2SpanType_rightEmb :
    ∃ q, StageType.restrictFace rightEmb k2SpanType.{u} = some q ∧ IsTestType q k2Right := by
  rw [restrictFace_k2SpanType (F := rightFace) (by decide)
    (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).2) fun x hx ↦ mem_rightFace_of_mem_range hx]
  exact exists_restrictFace_rightEmb

/-- **The left face of the span is every test type with `k2Left`.** -/
theorem restrictFace_k2SpanType_left {p : StageType.{u} (ω ^ 2) 2} (hp : IsTestType p k2Left) :
    StageType.restrictFace leftEmb k2SpanType.{u} = some p := by
  obtain ⟨p₀, h₀, hp₀⟩ := restrictFace_k2SpanType_leftEmb.{u}
  rw [h₀, hp₀.eq hp]

/-- **The right face of the span is every test type with `k2Right`.** -/
theorem restrictFace_k2SpanType_right {q : StageType.{u} (ω ^ 2) 2} (hq : IsTestType q k2Right) :
    StageType.restrictFace rightEmb k2SpanType.{u} = some q := by
  obtain ⟨q₀, h₀, hq₀⟩ := restrictFace_k2SpanType_rightEmb.{u}
  rw [h₀, hq₀.eq hq]

/-- The ranges of `leftEmb` and `rightEmb` are disjoint. -/
theorem disjoint_range_leftEmb_rightEmb : Disjoint (Set.range leftEmb) (Set.range rightEmb) :=
  Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨j, hj⟩ ↦
    (by decide : ∀ i j : Fin 2, leftEmb i ≠ rightEmb j) i j (hi.trans hj.symm)

/-! ### Forcing -/

/-- **The cells of full scope at the grade two of the mirrored scheme read the attachment through
a catalogue state**: they are the grade-two controllers, and a controller of a state `R` reads an
attachment cell `e` as `R e`. -/
theorem k2Mirror4_rowAt_of_gradedIndex_two {u : Fin k2Mirror4.{u}.card}
    (hu : k2Mirror4.{u}.toCellScheme.gradedIndex u = ((univ : Finset (Fin 4)), 2)) :
    ∃ R ∈ k2Cat2.{u}, ∀ e, k2Mirror4.{u}.rowAt u (k2AttM e) = R e := by
  induction u using Fin.addCases with
  | right j =>
    exfalso
    have hs : univ ⊆ k2Mirror4.{u}.toCellScheme.scope (Fin.natAdd _ j) := hu.ge.1
    rw [Scheme.scope_mirror_natAdd] at hs
    exact (mixedFacesOf_spec _ ((k2Grade4.copyEquiv k2MF).symm j).2.1).2 (univ_subset_iff.mp hs)
  | left c =>
    rw [Scheme.gradedIndex_mirror_castAdd (hmix := k2Grade4_hmix)] at hu
    rcases k2Grade4_full_cases hu with ⟨g, rfl, hg⟩ | ⟨h4, -⟩
    · rcases k2Grade3_full_cases hg with ⟨h, rfl, hh⟩ | ⟨h3, -⟩
      · obtain ⟨-, i, rfl⟩ := exists_natAdd_of_gradedIndex hh le_rfl
        refine ⟨(k2Cat2.equivFin.symm i).1, (k2Cat2.equivFin.symm i).2, fun e ↦ ?_⟩
        obtain ⟨-, hl, -, -, -⟩ := mem_k2Cat2.mp (k2Cat2.equivFin.symm i).2
        rw [Scheme.rowAt_mirror_castAdd (hmix := k2Grade4_hmix), k2Grade4_rowAt_castAdd_castAdd,
          k2Grade3_rowAt_castAdd_castAdd, k2Grade2_rowAt_natAdd_castAdd,
          k2ControllerRow_of_isLawfulBelow (isLawfulBelow_one_of_two hl),
          Scheme.LadderBaseData.stateExtOf_castAdd']
      · exact absurd h3 (by decide)
    · exact absurd h4 (by decide)

/-- Every attachment cell lies below `(univ, 2)`. -/
theorem k2Att_le_two (e : Fin k2AttachmentBase.{u}.S.card) :
    k2AttachmentBase.{u}.S.toCellScheme.gradedIndex e ≤ ((univ : Finset (Fin 4)), 2) :=
  ⟨subset_univ _, (by decide : ∀ e : Fin 8, attGrade e ≤ 2) e⟩

/-- **Locality at a top cell of full scope at the grade two**, on the attachment cells: a lawful
labelling `w` of the mirrored scheme with `w u = ⊤` is, on the attachment cells, the image of the
row of `u` under a transformation witness. -/
theorem k2Mirror4_locality_att {w : Fin k2Mirror4.{u}.card → Label.{u}}
    (hw : k2Mirror4.{u}.rows.IsLawful w) {u : Fin k2Mirror4.{u}.card}
    (hu : k2Mirror4.{u}.toCellScheme.gradedIndex u = ((univ : Finset (Fin 4)), 2))
    (hwu : w u = ⊤) :
    ∃ g σ, IsWitness g σ ∧ ∀ e, w (k2AttM e) =
      min (σ (k2Mirror4.{u}.rowAt u (k2AttM e))) (g (attGrade e)) := by
  obtain ⟨g, σ, hgσ, h⟩ := hw.locality u
  refine ⟨g, σ, hgσ, fun e ↦ ?_⟩
  have hmem : k2AttM e ∈
      k2Mirror4.{u}.toCellScheme.below (k2Mirror4.{u}.toCellScheme.gradedIndex u) := by
    rw [CellScheme.mem_below, hu, k2Mirror4_gradedIndex_k2AttM]
    exact k2Att_le_two e
  have he : min (w (k2AttM e)) (w u) = min (σ (k2Mirror4.{u}.rows.row u ⟨k2AttM e, hmem⟩))
      (g (k2Mirror4.{u}.toCellScheme.grade (k2AttM e))) := h ⟨k2AttM e, hmem⟩
  rw [hwu, min_top_right] at he
  rw [he, Scheme.rowAt_of_mem hmem]
  exact congrArg (min _) (congrArg g (congrArg Prod.snd (k2Mirror4_gradedIndex_k2AttM e)))

/-- The attachment labels at the designated fields are `⊤`. -/
theorem k2AttLabel_attField_of_isDesignated {x : Fin 4 ⊕ Fin 4} (hx : IsDesignated k2Tops x) :
    k2AttLabel.{u} (attField x) = ⊤ := by
  rcases x with c | c <;> rcases hx with h | h | h <;> (change c = _ at h; subst h; rfl)

/-- The attachment labels at the undesignated fields are not `⊤`. -/
theorem k2AttLabel_attField_of_not_isDesignated {x : Fin 4 ⊕ Fin 4}
    (hx : ¬ IsDesignated k2Tops x) : k2AttLabel.{u} (attField x) ≠ ⊤ := by
  have h1 : fieldCell x = 1 := (by decide : ∀ c : Fin 4, ¬ (c = 0 ∨ c = 2 ∨ c = 3) → c = 1) _ hx
  rcases x with c | c <;> (change c = 1 at h1; subst h1) <;>
    exact fun h ↦ WithTop.coe_ne_top (WithBot.coe_injective h)

/-- **A top grade-two controller of the span reads a separated state**: locality at the
controller sends the designated fields to `⊤` and the others to proper labels, so the state is
above bottom at every designated field and above every undesignated field. -/
theorem isSeparated_of_k2SpanLabel_eq_top {u : Fin k2Mirror4.{u}.card}
    (hu : k2Mirror4.{u}.toCellScheme.gradedIndex u = ((univ : Finset (Fin 4)), 2))
    (hDu : k2SpanLabel u = ⊤) {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : ∀ e, k2Mirror4.{u}.rowAt u (k2AttM e) = R e) :
    IsSeparated k2Tops fun x ↦ R (attField x) := by
  obtain ⟨g, σ, hgσ, h⟩ := k2Mirror4_locality_att isLawful_k2SpanLabel hu hDu
  have h' : ∀ x, k2AttLabel (attField x) = min (σ (R (attField x))) (g (attGrade (attField x))) :=
    fun x ↦ by rw [← k2SpanLabel_k2AttM, h, hR]
  have hgr : ∀ x : Fin 4 ⊕ Fin 4, 1 ≤ attGrade (attField.{u} x) := by decide
  intro x hx
  have hx' := h' x
  rw [k2AttLabel_attField_of_isDesignated hx] at hx'
  have hσx : σ (R (attField x)) = ⊤ := top_le_iff.mp (hx'.le.trans (min_le_left _ _))
  have hg1 : g 1 = ⊤ :=
    top_le_iff.mp ((hx'.le.trans (min_le_right _ _)).trans (hgσ.antitone (hgr x)))
  refine ⟨bot_lt_iff_ne_bot.mpr fun hb ↦ ?_, fun y hy ↦ lt_of_not_ge fun hle ↦ ?_⟩
  · change R (attField x) = ⊥ at hb
    rw [hb, hgσ.map_bot] at hσx
    exact bot_ne_top hσx
  · have hσy : σ (R (attField y)) = ⊤ := top_le_iff.mp (hσx ▸ hgσ.monotone hle)
    have hy1 : attGrade (attField.{u} y) = 1 := by
      have h1 : fieldCell y = 1 :=
        (by decide : ∀ c : Fin 4, ¬ (c = 0 ∨ c = 2 ∨ c = 3) → c = 1) _ hy
      rcases y with c | c <;> (change c = 1 at h1; subst h1) <;> rfl
    have hy' := h' y
    rw [hσy, hy1, hg1, min_top_left] at hy'
    exact k2AttLabel_attField_of_not_isDesignated hy hy'

/-- The two copies of a cell have the same grade. -/
theorem attGrade_attField_inl_inr (c : Fin 4) :
    attGrade (attField.{u} (.inl c)) = attGrade (attField.{u} (.inr c)) := by
  revert c
  decide

/-- **The two copies of a top cell agree at a top controller of an admissible top support**: for a
lawful labelling `w` agreeing with the span off its tops and `⊤` at a cell `u` of full scope at the
grade two, `u` is a top grade-two controller of the span, its state is separated, hence by admission
equal on the two copies of every top cell, and locality at `u` carries this to `w`. -/
theorem k2Span_agree_of_top {w : Fin k2Mirror4.{u}.card → Label.{u}}
    (hw : k2Mirror4.{u}.rows.IsLawful w) (hagree : ∀ j, k2SpanLabel j ≠ ⊤ → w j = k2SpanLabel j)
    {u : Fin k2Mirror4.{u}.card}
    (hu : k2Mirror4.{u}.toCellScheme.gradedIndex u = ((univ : Finset (Fin 4)), 2))
    (hwu : w u = ⊤) {c : Fin 4} (hc : c ∈ k2Tops) :
    w (k2AttM (attField (.inl c))) = w (k2AttM (attField (.inr c))) := by
  have hDu : k2SpanLabel u = ⊤ := by
    by_contra hne
    exact hne ((hagree u hne).symm.trans hwu)
  obtain ⟨R, hRmem, hR⟩ := k2Mirror4_rowAt_of_gradedIndex_two hu
  have hsep := isSeparated_of_k2SpanLabel_eq_top hu hDu hR
  have hadm : R (attField (.inl c)) = R (attField (.inr c)) :=
    (mem_k2Cat2.mp hRmem).2.2.2.2 le_rfl hsep c hc
  obtain ⟨g, σ, -, h⟩ := k2Mirror4_locality_att hw hu hwu
  rw [h, h, hR, hR, hadm, attGrade_attField_inl_inr]

/-- **A top apex gives a top cell of full scope at the grade two**: availability from an apex
`({0, 1}, 2)` or `({2, 3}, 2)` labelled `⊤` into a cell of full scope at the grade two. -/
theorem k2Mirror4_exists_top_two {w : Fin k2Mirror4.{u}.card → Label.{u}}
    (hw : k2Mirror4.{u}.rows.IsLawful w) {b : Fin 4 ⊕ Fin 4} (hb : fieldCell b = 3)
    (hwb : w (k2AttM (attField b)) = ⊤) :
    ∃ u, k2Mirror4.{u}.toCellScheme.gradedIndex u = ((univ : Finset (Fin 4)), 2) ∧ w u = ⊤ := by
  obtain ⟨f, hf⟩ := k2Grade4_hexist.{u} le_rfl 2 le_rfl (by decide)
  have ht : k2Mirror4.{u}.toCellScheme.gradedIndex (Fin.castAdd _ f) =
      ((univ : Finset (Fin 4)), 2) :=
    (Scheme.gradedIndex_mirror_castAdd (hmix := k2Grade4_hmix) f).trans hf
  have hg : k2Mirror4.{u}.toCellScheme.grade (k2AttM (attField b)) = 2 :=
    (congrArg Prod.snd (k2Mirror4_gradedIndex_k2AttM (attField b))).trans (by
      rcases b with c | c <;> (change c = 3 at hb; subst hb) <;> rfl)
  have hs : k2Mirror4.{u}.toCellScheme.scope (Fin.castAdd _ f) = univ := congrArg Prod.fst ht
  obtain ⟨u, hu, hle⟩ := hw.availability (k2AttM (attField b)) (Fin.castAdd _ f)
    (hs ▸ subset_univ _) (hg.trans (congrArg Prod.snd ht).symm)
  exact ⟨u, hu.trans ht, top_le_iff.mp (hwb ▸ hle)⟩

/-- **Membership of the two copies of a top cell in an admissible top support** of the span, when
the support contains one of the two apexes: they are both in it or both out of it.  The witness
is `⊤` at the apex, so availability gives a cell of full scope at the grade two labelled `⊤`
(`ProcessRank.k2Mirror4_exists_top_two`), at which the two copies agree
(`ProcessRank.k2Span_agree_of_top`). -/
theorem k2Span_mem_iff {H : Set (Fin k2SpanType.{u}.card)}
    (hH : k2SpanType.{u}.IsAdmissibleTopSupport H) {b : Fin 4 ⊕ Fin 4} (hb : fieldCell b = 3)
    (hbH : k2AttM (attField b) ∈ H) {c : Fin 4} (hc : c ∈ k2Tops) :
    k2AttM (attField (.inl c)) ∈ H ↔ k2AttM (attField (.inr c)) ∈ H := by
  rcases hH with ⟨⟨S', lab, hwf, hcod, hlaw, hat⟩, hL, hs, h'⟩
  change S' = k2SpanType.toScheme at hs
  subst hs
  have hmem : ∀ j, lab j = ⊤ ↔ j ∈ H := fun j ↦ (h' j j rfl).2.1
  have hagree : ∀ j, k2SpanLabel j ≠ ⊤ → lab j = k2SpanLabel j := by
    intro j hj
    have h1 := (h' j j rfl).1
    dsimp only [k2SpanType] at h1
    exact h1 hj
  obtain ⟨u, hu, hwu⟩ := k2Mirror4_exists_top_two (w := lab) hlaw hb ((hmem _).mpr hbH)
  have h1 := k2Span_agree_of_top (w := lab) hlaw hagree hu hwu hc
  exact ⟨fun h ↦ (hmem _).mp (h1.symm.trans ((hmem _).mpr h)),
    fun h ↦ (hmem _).mp (h1.trans ((hmem _).mpr h))⟩

/-- The attachment cells of the span keep their scopes. -/
theorem k2SpanType_scope_k2AttM (e : Fin k2AttachmentBase.{u}.S.card) :
    k2SpanType.{u}.toCellScheme.scope (k2AttM e) = k2AttachmentBase.{u}.S.toCellScheme.scope e :=
  k2Mirror4_scope_k2AttM e

/-- An attachment cell whose scope is contained in the image of `f` is visible through `f`. -/
theorem k2AttM_mem_visibleCells {f : Fin 2 ↪ Fin (2 + 2)} {e : Fin k2AttachmentBase.{u}.S.card}
    (he : attScope e ⊆ univ.map f) : k2AttM e ∈ k2SpanType.{u}.visibleCells f := by
  refine Scheme.mem_visibleCells.mpr fun x hx ↦ ?_
  rw [Finset.mem_coe, k2SpanType_scope_k2AttM] at hx
  obtain ⟨a, -, rfl⟩ := mem_map.mp (he hx)
  exact ⟨a, rfl⟩

/-- **The top cells of the span visible through `leftEmb`** are the left copies of the top
cells. -/
theorem eq_of_mem_visibleCells_leftEmb {d : Fin k2SpanType.{u}.card}
    (hd : d ∈ k2SpanType.{u}.visibleCells leftEmb) (ht : k2SpanLabel d = ⊤) :
    ∃ c ∈ k2Tops, d = k2AttM (attField (.inl c)) := by
  have hsub := Scheme.mem_visibleCells.mp hd
  obtain ⟨e, rfl⟩ := k2Mirror4_mem_range_of_subset (F := leftFace) (by decide)
    (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).1) d
    fun x hx ↦ mem_leftFace_of_mem_range (hsub hx)
  rw [k2SpanType_scope_k2AttM] at hsub
  have hs : k2AttachmentBase.{u}.S.toCellScheme.scope e ⊆ leftFace := fun x hx ↦
    mem_leftFace_of_mem_range (hsub hx)
  have hlt := (by decide : ∀ e : Fin 8, attScope e ⊆ leftFace → (e : ℕ) < 4) e hs
  obtain ⟨c, rfl⟩ : ∃ c : Fin 4, e = attField (.inl c) := ⟨⟨e, hlt⟩, Fin.ext rfl⟩
  rw [k2SpanLabel_k2AttM] at ht
  exact ⟨c, by_contra fun hc ↦ k2AttLabel_attField_of_not_isDesignated (x := .inl c) hc ht, rfl⟩

/-- **The top cells of the span visible through `rightEmb`** are the right copies of the top
cells. -/
theorem eq_of_mem_visibleCells_rightEmb {d : Fin k2SpanType.{u}.card}
    (hd : d ∈ k2SpanType.{u}.visibleCells rightEmb) (ht : k2SpanLabel d = ⊤) :
    ∃ c ∈ k2Tops, d = k2AttM (attField (.inr c)) := by
  have hsub := Scheme.mem_visibleCells.mp hd
  obtain ⟨e, rfl⟩ := k2Mirror4_mem_range_of_subset (F := rightFace) (by decide)
    (fun U hU ↦ (not_subset_of_mem_mixedFacesOf U hU).2) d
    fun x hx ↦ mem_rightFace_of_mem_range (hsub hx)
  rw [k2SpanType_scope_k2AttM] at hsub
  have hs : k2AttachmentBase.{u}.S.toCellScheme.scope e ⊆ rightFace := fun x hx ↦
    mem_rightFace_of_mem_range (hsub hx)
  have hlt := (by decide : ∀ e : Fin 8, attScope e ⊆ rightFace → 4 ≤ (e : ℕ)) e hs
  have he8 : (e : ℕ) < 8 := e.2
  obtain ⟨c, rfl⟩ : ∃ c : Fin 4, e = attField (.inr c) :=
    ⟨⟨e - 4, by omega⟩, Fin.ext (show (e : ℕ) = (e : ℕ) - 4 + 4 by omega)⟩
  rw [k2SpanLabel_k2AttM] at ht
  exact ⟨c, by_contra fun hc ↦ k2AttLabel_attField_of_not_isDesignated (x := .inr c) hc ht, rfl⟩

/-- The left copies of the top cells are top cells of the span visible through `leftEmb`. -/
theorem k2Span_left_top {H : Set (Fin k2SpanType.{u}.card)}
    (hleft : ∀ d ∈ k2SpanType.{u}.visibleCells leftEmb, k2SpanType.label d = ⊤ → d ∈ H)
    {c : Fin 4} (hc : c ∈ k2Tops) : k2AttM (attField (.inl c)) ∈ H :=
  hleft _ (k2AttM_mem_visibleCells ((by decide : ∀ c : Fin 4,
    attScope (attField.{u} (.inl c)) ⊆ univ.map leftEmb) c))
    ((k2SpanLabel_k2AttM _).trans (k2AttLabel_attField_of_isDesignated hc))

/-- The right copies of the top cells are top cells of the span visible through `rightEmb`. -/
theorem k2Span_right_top {H : Set (Fin k2SpanType.{u}.card)}
    (hright : ∀ d ∈ k2SpanType.{u}.visibleCells rightEmb, k2SpanType.label d = ⊤ → d ∈ H)
    {c : Fin 4} (hc : c ∈ k2Tops) : k2AttM (attField (.inr c)) ∈ H :=
  hright _ (k2AttM_mem_visibleCells ((by decide : ∀ c : Fin 4,
    attScope (attField.{u} (.inr c)) ⊆ univ.map rightEmb) c))
    ((k2SpanLabel_k2AttM _).trans (k2AttLabel_attField_of_isDesignated hc))

/-- **The left core forces the top cells of the right core.** -/
theorem k2SpanType_forcesTopsOf_left_right : k2SpanType.{u}.ForcesTopsOf leftEmb rightEmb := by
  intro H hH hleft d hd hdt
  obtain ⟨c, hc, rfl⟩ := eq_of_mem_visibleCells_rightEmb hd hdt
  exact (k2Span_mem_iff hH (b := .inl 3) rfl (k2Span_left_top hleft (.inr (.inr rfl))) hc).mp
    (k2Span_left_top hleft hc)

/-- **The right core forces the top cells of the left core.** -/
theorem k2SpanType_forcesTopsOf_right_left : k2SpanType.{u}.ForcesTopsOf rightEmb leftEmb := by
  intro H hH hright d hd hdt
  obtain ⟨c, hc, rfl⟩ := eq_of_mem_visibleCells_leftEmb hd hdt
  exact (k2Span_mem_iff hH (b := .inr 3) rfl (k2Span_right_top hright (.inr (.inr rfl))) hc).mpr
    (k2Span_right_top hright hc)

/-! ### The span of mutual rigidity -/

/-- **The span of mutual rigidity of the test with `K = 2`**: pruning the span of mutual forcing
(`StageType.pruneTarget`) gives a legal type on the same scheme with the same faces, every test
type with the labels `k2Left` along `leftEmb` and every one with `k2Right` along `rightEmb`, in
which both cores are rigid. -/
theorem k2SpanTarget : K2SpanTarget.{u} := by
  intro p q hp hq _ _
  obtain ⟨D, hD, -, hi, hj, hri, hrj⟩ := StageType.pruneTarget k2SpanType leftEmb rightEmb
    isLegal_k2SpanType k2SpanType_forcesTopsOf_left_right k2SpanType_forcesTopsOf_right_left
  exact ⟨D, leftEmb, rightEmb, disjoint_range_leftEmb_rightEmb, hD,
    hi.trans (restrictFace_k2SpanType_left hp), hj.trans (restrictFace_k2SpanType_right hq), hri,
    hrj⟩

end VaughtConjecture.ProcessRank
