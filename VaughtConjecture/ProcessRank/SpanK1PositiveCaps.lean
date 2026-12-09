/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1BottomCap

/-!
# The positive caps and the legality of the mirrored grade-four scheme of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: the owner-capped lifts of the grade-two
scheme `ProcessRank.k1Grade2` at the positive caps self-visible at the grade two, from either
side, as for `K = 2`; hence the legality of the mirrored grade-four scheme
`ProcessRank.k1Mirror4`, with no remaining premise (`ProcessRank.k1Mirror4_isLegal`).

* **The attachment state** (`ProcessRank.k1_exists_attState`): the one-sided state lift on the test
  scheme (`ProcessRank.oneSidedStateLift`) gives an admitted state of the attachment, equal to the
  prescription on the side, agreeing capped with the catalogue state of the controller on all
  eight attachment cells.
* **The decoded row** (`ProcessRank.k1_exists_decodedRow`): the orbit decoder of that state applied
  to the row of its code is lawful, reads the state on the attachment, and agrees capped with the
  row of the controller on every cell: across the restricted ladder by
  `ProcessRank.min_k1ControllerRow_eq` (the controller rows being readable,
  `ProcessRank.isReadableAt_k1ControllerRow`), and on the new controllers by the agreement-height
  lemma.
* **The lifts** (`ProcessRank.k1Grade2_cappedLiftAtShort`,
  `ProcessRank.k1Grade2_hasOwnerCappedLifts_pos`, `ProcessRank.k1PositiveCapLifts`), and the
  legality (`ProcessRank.k1Mirror4_isLegal`).
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

/-- **The attachment state** (`ProcessRank.oneSidedStateLift` on the test scheme): for a state `R`
of the grade-two catalogue, a cap `h` self-visible at the grade two, and a labelling `V` lawful on
the side `b` agreeing with `R` capped at `h` there, some state `W` of the attachment, lawful below
`(univ, 2)`, with values self-visible at the grade one and admitted at the grade two for
`{c₀, c₀₁}` with `K = 1`, is `V` on the side `b` and agrees with `R` capped at `h` on all eight
cells. -/
theorem k1_exists_attState (b : Bool) {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ k1Cat2) {h : Label.{u}} (hh : IsSelfVisible 2 h)
    {V : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hV : k2AttachmentBase.{u}.S.rows.IsLawfulBelow (sideFace b, 2) fun d ↦ V d)
    (hVR : ∀ i : Fin testScheme.{u}.card, min (V (attSide b i)) h = min (R (attSide b i)) h) :
    ∃ W : Fin k2AttachmentBase.{u}.S.card → Label.{u},
      k2AttachmentBase.{u}.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 2) (fun d ↦ W d) ∧
      (∀ d, IsSelfVisible 1 (W d)) ∧ IsAdmitted k1Tops 1 2 (fun x ↦ W (attField x)) ∧
      (∀ i, W (attSide b i) = V (attSide b i)) ∧ ∀ d, min (W d) h = min (R d) h := by
  obtain ⟨-, hRl, hRv, -, hRA⟩ := mem_k1Cat2.mp hR
  have hRt : IsStateLawfulAt testScheme.{u} 2 fun x ↦ R (attField x) := fun b' ↦
    (isLawfulBelow_attSide_iff b' R).mpr
      (hRl.mono (X := (sideFace b', 2)) ⟨subset_univ _, le_rfl⟩)
  have hr : testScheme.{u}.rows.IsLawfulBelow ((univ : Finset (Fin 2)), 2)
      (fun i ↦ V (attSide b i.1)) := (isLawfulBelow_attSide_iff b V).mpr hV
  have hX : ((univ : Finset (Fin 2)), 2) ∈ testScheme.{u}.toCellScheme.gradedFaces :=
    ⟨(by decide : (univ : Finset (Fin 2)) ∈ Geometry.intervalPlan univ), by decide, by decide⟩
  obtain ⟨P', hP'l, hP'v, hP'A, hP'r, hP'c⟩ := oneSidedStateLift testScheme.{u} isLegal_testScheme
    k1Tops 1 2 (fun d hd ↦ by rcases hd with rfl | rfl <;> decide) b _ hX le_rfl h
    (fun x ↦ R (attField x)) (fun i ↦ V (attSide b i.1)) hh hRt (fun x ↦ hRv _) hRA hr
    fun d ↦ (hVR d.1).symm
  have hside (b' : Bool) :
      k2AttachmentBase.{u}.S.rows.IsLawfulBelow (sideFace b', 2) fun d ↦ P' (fieldOf d) := by
    refine (isLawfulBelow_attSide_iff b' fun d ↦ P' (fieldOf d)).mp ?_
    have e : (fun i : testScheme.{u}.toCellScheme.below ((univ : Finset (Fin 2)), 2) ↦
        P' (fieldOf (attSide b' i.1))) = fun i ↦ P' (sideField b' i.1) :=
      funext fun i ↦ by rw [attSide, fieldOf_attField]; rfl
    rw [e]
    exact hP'l b'
  refine ⟨fun d ↦ P' (fieldOf d), ?_, fun d ↦ hP'v _, ?_, fun i ↦ ?_, fun d ↦ ?_⟩
  · exact CellScheme.Rows.IsLawfulBelow.glue (w := fun d ↦ P' (fieldOf d)) (hside false)
      (hside true) fun d hd ↦ (k2_hAtt d).imp (fun h ↦ ⟨h, hd.2⟩) fun h ↦ ⟨h, hd.2⟩
  · have e : (fun x ↦ P' (fieldOf (attField x))) = P' := funext fun x ↦ by rw [fieldOf_attField]
    change IsAdmitted k1Tops 1 2 fun x ↦ P' (fieldOf (attField x))
    rw [e]
    exact hP'A
  · have hi : i ∈ testScheme.{u}.toCellScheme.below ((univ : Finset (Fin 2)), 2) :=
      ⟨subset_univ _, (by decide : ∀ i : Fin 4, testGrade i ≤ 2) i⟩
    change P' (fieldOf (attSide b i)) = V (attSide b i)
    rw [attSide, fieldOf_attField]
    exact hP'r ⟨i, hi⟩
  · refine (hP'c (fieldOf d)).trans ?_
    rw [attField_fieldOf]

/-- **The controller rows are readable** by the orbit decoder of their state at the grade two: on
the attachment they are the state, and on the ladder points `⊥`, `1` or a value of the state. -/
theorem isReadableAt_k1ControllerRow {Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hQ : Q ∈ k1Cat2) (t : Fin k1Ladder.{u}.card) : IsReadableAt 2 Q (k1ControllerRow Q t) := by
  obtain ⟨-, hQl, -, hQc, -⟩ := mem_k1Cat2.mp hQ
  induction t using Fin.addCases with
  | left e =>
    rw [k1ControllerRow_castAdd hQ]
    exact isReadableAt_apply Q e
  | right j =>
    rw [k1ControllerRow_of_mem hQ, Fin.append_right]
    rcases posTable_eq (Z := Q) (Scheme.baseIndex 8 k1Prof
        (K1Member.ofState (k1Cat2_hyps hQ).1 (k1Cat2_hyps hQ).2) (Fin.natAdd _ j))
      with h | h | ⟨e, h⟩ <;> rw [h]
    · exact .inl rfl
    · refine .inr (.inr (by_cases (fun hkey ↦ .inl ?_) fun hkey ↦ .inr hkey))
      obtain ⟨e, he0, hek⟩ := hkey
      have h1 : visibilityReplace 2 2 (1 : Label.{u}) = gridPoint 2 0 :=
        visibilityReplace_one_eq_gridPoint le_rfl
      exact (isOrbitKey_congr hek).mp (isOrbitKey_of_natural' hQc he0 (hek.trans h1))
    · exact isReadableAt_apply Q e

/-- **The decoded row**: for an admitted state `W` lawful below `(univ, 2)` agreeing capped at a
cap `h` (self-visible and short at the grade two, not `⊥`) with a catalogue state `R`, the orbit
decoder of `W` at `h` applied to the row of the orbit code of `W` is a lawful section of the
grade-two scheme that reads `W` on the attachment cells and agrees with the row of `R` capped at
`h` on every cell: on the attachment by `min_orbitCode_eq`, on the ladder by
`ProcessRank.min_k1ControllerRow_eq`, and on the new controllers by
`min_agreementHeight_eq_of_isShort`. -/
theorem k1_exists_decodedRow {W : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hWl : k2AttachmentBase.{u}.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 2) fun d ↦ W d)
    (hWv : ∀ d, IsSelfVisible 1 (W d)) (hWA : IsAdmitted k1Tops 1 2 fun x ↦ W (attField x))
    {h : Label.{u}} (hh : IsSelfVisible 2 h) (hs : IsShort 2 h) (hb : h ≠ ⊥)
    {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hR : R ∈ k1Cat2)
    (hWR : ∀ d, min (W d) h = min (R d) h) :
    ∃ r : Fin k1Grade2.{u}.card → Label.{u}, k1Grade2.{u}.rows.IsLawful r ∧
      (∀ d, r (k1Att2 d) = W d) ∧ ∀ z, min (r z) h = min (k1Phi R z) h := by
  obtain ⟨hRB, hRl, -, hRc, -⟩ := mem_k1Cat2.mp hR
  have hPC : orbitCode 2 W ∈ k1Cat2 := mem_k1Cat2.mpr
    ⟨fun e ↦ orbitMap_mem_codeGrid (by decide) _, hWl.orbitCode fun d ↦ d.2.2,
      fun e ↦ isSelfVisible_one_orbitCode (by decide) (hWv e), orbitCode_orbitCode,
      (isAdmitted_iff_of_le_iff (fun _ _ ↦ orbitCode_le_iff) fun _ ↦ orbitCode_eq_bot_iff).mpr
        hWA⟩
  obtain ⟨hPB, hPl, -, -, -⟩ := mem_k1Cat2.mp hPC
  have hPR : ∀ d, min (orbitCode 2 W d) h = min (R d) h := min_orbitCode_eq hh hs hRc hWR
  have hPW : ∀ d, min (orbitCode 2 W d) h = min (W d) h := fun d ↦ (hPR d).trans (hWR d).symm
  refine ⟨fun z ↦ orbitDecoder 2 W h (k1Phi (orbitCode 2 W) z),
    (isLawful_k1Phi hPC).map_of_apply_eq_bot k1Grade2_grade_le (isWitness_orbitDecoder hh hb)
      (fun _ ↦ eq_bot_of_orbitDecoder_eq_bot hb), fun d ↦ ?_, fun z ↦ ?_⟩
  · change orbitDecoder 2 W h (k1Phi (orbitCode 2 W) (k1Att2 d)) = W d
    rw [k1Phi_castAdd, k1ControllerRow_castAdd hPC]
    exact orbitDecoder_orbitCode hPW d
  · change min (orbitDecoder 2 W h (k1Phi (orbitCode 2 W) z)) h = min (k1Phi R z) h
    induction z using Fin.addCases with
    | left t =>
      rw [k1Phi_castAdd, k1Phi_castAdd,
        min_orbitDecoder_eq_of_isReadableAt hh hPW (isReadableAt_k1ControllerRow hPC t)]
      exact min_k1ControllerRow_eq hR hPC hb (hh.mono (by decide)) hPR t
    | right i =>
      rw [k1Phi_natAdd, k1Phi_natAdd, min_orbitDecoder_eq
        (isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1)]
      exact min_agreementHeight_eq_of_isShort hh hs (fun e ↦ ⟨hPB e, hRB e⟩) hPR _

/-- **The lift at a short cap below the row of a controller**: from the side `b` into `(univ, 2)`,
a prescription agreeing capped with the row of a grade-two controller extends, through the
attachment state and its decoded row, to a lawful section agreeing with that row capped. -/
theorem k1Grade2_cappedLiftAtShort (b : Bool) {v : Fin k1Grade2.{u}.card}
    (hv : k1Grade2.{u}.toCellScheme.gradedIndex v = ((univ : Finset (Fin 4)), 2)) :
    k1Grade2.{u}.rows.CappedLiftAtShort (X := (sideFace b, 2))
      (Y := ((univ : Finset (Fin 4)), 2)) ⟨subset_univ _, le_rfl⟩
      (k1Grade2.{u}.rows.rowBelow v hv) := by
  intro h hh hs hb f hf _ hfS
  obtain ⟨-, i, rfl⟩ := k1Grade2_exists_natAdd_of_gradedIndex hv le_rfl
  have hR := (k1Cat2.equivFin.symm i).2
  have hS (e : k1Grade2.{u}.toCellScheme.below ((univ : Finset (Fin 4)), 2)) :
      k1Grade2.{u}.rows.rowBelow (Fin.natAdd _ i) hv e = k1Phi (k1Cat2.equivFin.symm i).1 e.1 :=
    Scheme.appendFullCells_row_natAdd i _
  have hF : sideFace b ≠ univ := by cases b <;> decide
  have hpre := isSourcePrefix_k1Att2.{u} hF 2
  have hs' : k2AttachmentBase.{u}.S.rows.IsLawfulBelow (sideFace b, 2)
      (f ∘ hpre.belowEquiv le_rfl) := by
    have := (hpre.isLawfulBelow_iff (R := k1Grade2.{u}.rows) (X := (sideFace b, 2)) le_rfl).mpr hf
    rwa [show k1Grade2.{u}.rows.comap hpre.isLowerEmbedding = k2AttachmentBase.{u}.S.rows from
      comap_rows_k1Att2] at this
  set V := CellScheme.Rows.extendBot (sideFace b, 2) (f ∘ hpre.belowEquiv le_rfl) with hVdef
  have hV : k2AttachmentBase.{u}.S.rows.IsLawfulBelow (sideFace b, 2) fun d ↦ V d :=
    CellScheme.Rows.isLawfulBelow_extendBot.mpr hs'
  have hmem (j : Fin testScheme.{u}.card) :
      attSide b j ∈ k2AttachmentBase.{u}.S.toCellScheme.below (sideFace b, 2) := by
    rw [← image_attSide]
    exact ⟨j, ⟨subset_univ _, (by decide : ∀ i : Fin 4, testGrade i ≤ 2) j⟩, rfl⟩
  have hVR (j : Fin testScheme.{u}.card) :
      min (V (attSide b j)) h = min ((k1Cat2.equivFin.symm i).1 (attSide b j)) h := by
    rw [hVdef, CellScheme.Rows.extendBot_of_mem _ (hmem j)]
    change min (f (hpre.belowEquiv le_rfl ⟨attSide b j, hmem j⟩)) h = _
    rw [hfS, hS]
    exact congrArg (min · h) ((k1Phi_castAdd _ _).trans (k1ControllerRow_castAdd hR (attSide b j)))
  obtain ⟨W, hWl, hWv, hWA, hWV, hWR⟩ := k1_exists_attState b hR hh hV hVR
  obtain ⟨r, hrl, hrW, hrR⟩ := k1_exists_decodedRow hWl hWv hWA hh hs hb.ne' hR hWR
  refine ⟨fun z ↦ r z, hrl.isLawfulBelow _, fun e ↦ ?_, fun d ↦ by rw [hS d]; exact hrR d⟩
  obtain ⟨t, rfl⟩ :=
    (hpre.belowEquiv
      (le_rfl : ((sideFace b, 2) : Finset (Fin 4) × ℕ) ≤ (sideFace b, 2))).surjective e
  obtain ⟨j, -, hj⟩ : t.1 ∈ attSide b '' testScheme.{u}.toCellScheme.below
      ((univ : Finset (Fin 2)), 2) := by
    rw [image_attSide]
    exact t.2
  change r (k1Att2 t.1) = f (hpre.belowEquiv le_rfl t)
  rw [hrW, ← hj, hWV j, hj, hVdef, CellScheme.Rows.extendBot_of_mem _ t.2]
  rfl

/-- **The owner-capped lifts at a positive cap** self-visible at the grade two, from the side `b`
(`CellScheme.Rows.hasOwnerCappedLifts_of_rows_short`): the rows of the grade-two controllers are
lawful, short, not `⊤`, and lift at the short caps. -/
theorem k1Grade2_hasOwnerCappedLifts_pos (b : Bool) {c : Label.{u}} (hcb : ⊥ < c)
    (hc : IsSelfVisible 2 c) :
    k1Grade2.{u}.rows.HasOwnerCappedLifts (subset_univ (sideFace b)) 1 c := by
  refine CellScheme.Rows.hasOwnerCappedLifts_of_rows_short (subset_univ _) hcb hc
    (k1Grade2_hexist (by decide : 2 ≤ 2) 2 le_rfl le_rfl) fun u hu ↦ ?_
  obtain ⟨-, i, rfl⟩ := k1Grade2_exists_natAdd_of_gradedIndex hu le_rfl
  have hS (d : k1Grade2.{u}.toCellScheme.below ((univ : Finset (Fin 4)), 1 + 1)) :
      k1Grade2.{u}.rows.rowBelow (Fin.natAdd _ i) hu d = k1Phi (k1Cat2.equivFin.symm i).1 d.1 :=
    Scheme.appendFullCells_row_natAdd i _
  refine ⟨isConsistent_k1Grade2 _, fun d ↦ ?_, fun d ↦ ?_, k1Grade2_cappedLiftAtShort b hu⟩
  · rw [hS]
    exact isShort_of_mem_codeGrid (k1Phi_mem_codeGrid (k1Cat2.equivFin.symm i).2 _)
  · rw [hS]
    exact ne_top_of_mem_codeGrid' (k1Phi_mem_codeGrid (k1Cat2.equivFin.symm i).2 _)

/-- **The positive-cap lifts from each side** (`ProcessRank.K1PositiveCapLifts`). -/
theorem k1PositiveCapLifts (s : Bool) : K1PositiveCapLifts.{u} s :=
  fun _ hc hp ↦ k1Grade2_hasOwnerCappedLifts_pos s hp hc

/-- **The mirrored grade-four scheme of the test with `K = 1` is legal**, with no remaining
premise (`ProcessRank.k1Mirror4_isLegal_of_positiveCapLifts`, `ProcessRank.k1PositiveCapLifts`). -/
theorem k1Mirror4_isLegal : k1Mirror4.{u}.IsLegal :=
  k1Mirror4_isLegal_of_positiveCapLifts k1PositiveCapLifts

end VaughtConjecture.ProcessRank
