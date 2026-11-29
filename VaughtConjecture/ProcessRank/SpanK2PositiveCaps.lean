/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.Extension.OwnerCappedLift
import VaughtConjecture.MainTheorem.ReplicatedGradeStateStep
import VaughtConjecture.ProcessRank.SpanK2SideLifts
import VaughtConjecture.ProcessRank.SpanStateLift

/-!
# Legality of the mirrored grade-four scheme of the test with `K = 2`

Process rank `ω₁`, the finite span of mutual rigidity: the owner-capped lifts of the grade-two
scheme `ProcessRank.k2Grade2` at the positive caps, from either side of the attachment, and with
them the legality of the mirrored grade-four scheme `ProcessRank.k2Mirror4`.  Compiled here
(theorem named):
* **the sides as test schemes**: the cells of the side `b` (`ProcessRank.attSide`) form a lower
  embedding of the test scheme into the attachment (`ProcessRank.isLowerEmbedding_attSide`),
  pulling the rows back to those of the test scheme (`ProcessRank.comap_rows_attSide`), so
  lawfulness on a side is lawfulness on the test scheme (`ProcessRank.isLawfulBelow_attSide_iff`);
* **step one, the attachment state** (`ProcessRank.k2_exists_attState`): for a state `R` of the
  grade-two catalogue, a cap `h` self-visible at the grade two and a labelling `V` lawful on the
  side `b` agreeing with `R` capped at `h` there, the one-sided state lift on the test scheme
  (`ProcessRank.oneSidedStateLift`) gives a state of the attachment, lawful below `(univ, 2)`,
  self-visible at the grade one and admitted at the grade two, equal to `V` on the side `b` and
  agreeing with `R` capped at `h` on all eight cells (the other side may change above the cap);
* **step two, the decoded row** (`ProcessRank.k2_exists_decodedRow`): at a cap short at the grade
  two, the orbit decoder of that state applied to the row of its orbit code is lawful on the
  grade-two scheme, reads the state on the attachment cells, and agrees with the row of `R`
  capped at `h` on the ladder cells (readability, `ProcessRank.isReadableAt_k2ControllerRow`, and
  `Scheme.LadderBaseData.min_stateExtOf_eq`) and on the controller cells
  (`Label.min_agreementHeight_eq_of_isShort`);
* **the short lifts at the controllers** (`ProcessRank.k2Grade2_cappedLiftAtShort`), the
  owner-capped lifts at the positive caps (`ProcessRank.k2Grade2_hasOwnerCappedLifts_pos`, through
  `CellScheme.Rows.hasOwnerCappedLifts_of_rows_short`), the side lifts at the grade two
  (`ProcessRank.k2GradeTwoSideLifts`), and **legality** (`ProcessRank.k2Mirror4_isLegal`).

Open: the four-point span of mutual rigidity of the test pair, and the countable upper bound on the
Scott classes.  None of these is claimed here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

/-! ### The two sides of the attachment as test schemes -/

/-- The face of the side `b` of the attachment: `{0, 1}` for `false`, `{2, 3}` for `true`. -/
def sideFace (b : Bool) : Finset (Fin 4) := bif b then rightFace else leftFace

/-- The cell of the attachment of the test cell `i` on the side `b`. -/
def attSide (b : Bool) (i : Fin testScheme.{u}.card) : Fin k2AttachmentBase.{u}.S.card :=
  attField (sideField b (i : Fin 4))

/-- The field of a cell of the attachment. -/
def fieldOf (d : Fin k2AttachmentBase.{u}.S.card) : Fin 4 ⊕ Fin 4 :=
  if h : (d : ℕ) < 4 then Sum.inl ⟨d, h⟩
  else Sum.inr ⟨d - 4, by have := d.2; change _ < 8 at this; omega⟩

theorem fieldOf_attField (x : Fin 4 ⊕ Fin 4) : fieldOf.{u} (attField x) = x := by
  rcases x with i | i
  · have hi : ((attField.{u} (Sum.inl i) : Fin k2AttachmentBase.{u}.S.card) : ℕ) < 4 := i.2
    unfold fieldOf
    rw [dite_eq_left hi]
    rfl
  · have hi : ¬ ((attField.{u} (Sum.inr i) : Fin k2AttachmentBase.{u}.S.card) : ℕ) < 4 := by
      change ¬ ((i : ℕ) + 4 < 4)
      omega
    unfold fieldOf
    rw [dite_eq_right hi]
    exact congrArg Sum.inr (Fin.ext (by change (i : ℕ) + 4 - 4 = i; omega))

theorem attField_fieldOf (d : Fin k2AttachmentBase.{u}.S.card) : attField (fieldOf d) = d := by
  unfold fieldOf
  split_ifs with h
  · exact Fin.ext rfl
  · have := d.2
    change _ < 8 at this
    exact Fin.ext (by simp only [attField, Sum.elim_inr]; omega)

theorem attSide_val (b : Bool) (i : Fin testScheme.{u}.card) :
    ((attSide.{u} b i : Fin k2AttachmentBase.{u}.S.card) : ℕ) = i + bif b then 4 else 0 := by
  cases b <;> rfl

/-- **Each side of the attachment is a copy of the test scheme**: the cells of the side `b` form a
lower embedding of the test scheme into the attachment. -/
theorem isLowerEmbedding_attSide (b : Bool) :
    testScheme.{u}.toCellScheme.IsLowerEmbedding k2AttachmentBase.{u}.S.toCellScheme
      (attSide b) where
  injective i j h := by
    have := congrArg Fin.val h
    have hi := attSide_val.{u} b i
    have hj := attSide_val.{u} b j
    exact Fin.ext (by omega)
  grade_eq t := by
    change attGrade (attSide b t) = testGrade t
    exact (by decide : ∀ b : Bool, ∀ t : Fin 4, attGrade (attSide.{u} b t) = testGrade t) b t
  le_iff s t := by
    change (attScope (attSide b s), attGrade (attSide b s)) ≤
        (attScope (attSide b t), attGrade (attSide b t)) ↔
      (testScope s, testGrade s) ≤ (testScope t, testGrade t)
    simp only [Prod.mk_le_mk]
    exact (by decide : ∀ b : Bool, ∀ s t : Fin 4,
      attScope (attSide.{u} b s) ⊆ attScope (attSide.{u} b t) ∧
          attGrade (attSide.{u} b s) ≤ attGrade (attSide.{u} b t) ↔
        testScope s ⊆ testScope t ∧ testGrade s ≤ testGrade t) b s t
  mem_range t d hd := by
    change (attScope d, attGrade d) ≤ (attScope (attSide b t), attGrade (attSide b t)) at hd
    simp only [Prod.mk_le_mk] at hd
    have key : ∀ b : Bool, ∀ t : Fin 4, ∀ d : Fin 8,
        attScope d ⊆ attScope (attSide.{u} b t) ∧ attGrade d ≤ attGrade (attSide.{u} b t) →
          ∃ i : Fin 4, (i : ℕ) + (bif b then 4 else 0) = d := by decide
    obtain ⟨i, hi⟩ := key b t d hd
    exact ⟨i, Fin.ext ((attSide_val b i).trans hi)⟩

/-- The rows of the attachment pull back along a side to those of the test scheme. -/
theorem comap_rows_attSide (b : Bool) :
    k2AttachmentBase.{u}.S.rows.comap (isLowerEmbedding_attSide b) = testScheme.{u}.rows := by
  ext s t
  rw [CellScheme.Rows.comap_row]
  change attRow (attSide b t.1) = testRow t.1
  exact congrArg testRow (Fin.ext (by
    change ((attSide.{u} b t.1 : Fin k2AttachmentBase.{u}.S.card) : ℕ) % 4 = t.1
    rw [attSide_val]
    have := t.1.2
    change (t.1 : ℕ) < 4 at this
    cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega))

/-- The cells of the side `b` are the cells below `(sideFace b, 2)`. -/
theorem image_attSide (b : Bool) :
    attSide.{u} b '' testScheme.{u}.toCellScheme.below ((univ : Finset (Fin 2)), 2) =
      k2AttachmentBase.{u}.S.toCellScheme.below (sideFace b, 2) := by
  ext d
  constructor
  · rintro ⟨i, -, rfl⟩
    change (attScope (attSide b i), attGrade (attSide b i)) ≤ (sideFace b, 2)
    simp only [Prod.mk_le_mk]
    exact (by decide : ∀ b : Bool, ∀ i : Fin 4,
      attScope (attSide.{u} b i) ⊆ sideFace b ∧ attGrade (attSide.{u} b i) ≤ 2) b i
  · intro hd
    change (attScope d, attGrade d) ≤ (sideFace b, 2) at hd
    simp only [Prod.mk_le_mk] at hd
    have key : ∀ b : Bool, ∀ d : Fin 8, attScope d ⊆ sideFace b ∧ attGrade d ≤ 2 →
        ∃ i : Fin 4, (i : ℕ) + (bif b then 4 else 0) = d := by decide
    obtain ⟨i, hi⟩ := key b d hd
    exact ⟨i, ⟨subset_univ _, (by decide : ∀ i : Fin 4, testGrade i ≤ 2) i⟩,
      Fin.ext ((attSide_val b i).trans hi)⟩

/-- **Lawfulness on a side of the attachment is lawfulness on the test scheme.** -/
theorem isLawfulBelow_attSide_iff (b : Bool) (W : Fin k2AttachmentBase.{u}.S.card → Label.{u}) :
    testScheme.{u}.rows.IsLawfulBelow ((univ : Finset (Fin 2)), 2) (fun i ↦ W (attSide b i.1)) ↔
      k2AttachmentBase.{u}.S.rows.IsLawfulBelow (sideFace b, 2) (fun d ↦ W d) := by
  have h := CellScheme.Rows.isLawfulBelow_comap_iff (R := k2AttachmentBase.{u}.S.rows)
    (isLowerEmbedding_attSide b) (image_attSide b) (r := fun d ↦ W d)
  rw [comap_rows_attSide] at h
  exact h

/-! ### Step one: the attachment state -/

/-- **The attachment state** (`ProcessRank.oneSidedStateLift` on the test scheme): for a state `R`
of the grade-two catalogue, a cap `h` self-visible at the grade two, and a labelling `V` lawful on
the side `b` agreeing with `R` capped at `h` there, some state `W` of the attachment, lawful below
`(univ, 2)`, with values self-visible at the grade one and admitted at the grade two, is `V` on the
side `b` and agrees with `R` capped at `h` on all eight cells. -/
theorem k2_exists_attState (b : Bool) {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ k2Cat2) {h : Label.{u}} (hh : IsSelfVisible 2 h)
    {V : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hV : k2AttachmentBase.{u}.S.rows.IsLawfulBelow (sideFace b, 2) fun d ↦ V d)
    (hVR : ∀ i : Fin testScheme.{u}.card, min (V (attSide b i)) h = min (R (attSide b i)) h) :
    ∃ W : Fin k2AttachmentBase.{u}.S.card → Label.{u},
      k2AttachmentBase.{u}.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 2) (fun d ↦ W d) ∧
      (∀ d, IsSelfVisible 1 (W d)) ∧ IsAdmitted k2Tops 2 2 (fun x ↦ W (attField x)) ∧
      (∀ i, W (attSide b i) = V (attSide b i)) ∧ ∀ d, min (W d) h = min (R d) h := by
  obtain ⟨-, hRl, hRv, -, hRA⟩ := mem_k2Cat2.mp hR
  have hRt : IsStateLawfulAt testScheme.{u} 2 fun x ↦ R (attField x) := fun b' ↦
    (isLawfulBelow_attSide_iff b' R).mpr
      (hRl.mono (X := (sideFace b', 2)) ⟨subset_univ _, le_rfl⟩)
  have hr : testScheme.{u}.rows.IsLawfulBelow ((univ : Finset (Fin 2)), 2)
      (fun i ↦ V (attSide b i.1)) := (isLawfulBelow_attSide_iff b V).mpr hV
  have hX : ((univ : Finset (Fin 2)), 2) ∈ testScheme.{u}.toCellScheme.gradedFaces :=
    ⟨(by decide : (univ : Finset (Fin 2)) ∈ Geometry.intervalPlan univ), by decide, by decide⟩
  obtain ⟨P', hP'l, hP'v, hP'A, hP'r, hP'c⟩ := oneSidedStateLift testScheme.{u} isLegal_testScheme
    k2Tops 2 2 (fun d _ ↦ (by decide : ∀ d : Fin 4, testGrade d ≤ 2) d) b _ hX le_rfl h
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
    change IsAdmitted k2Tops 2 2 fun x ↦ P' (fieldOf (attField x))
    rw [e]
    exact hP'A
  · have hi : i ∈ testScheme.{u}.toCellScheme.below ((univ : Finset (Fin 2)), 2) :=
      ⟨subset_univ _, (by decide : ∀ i : Fin 4, testGrade i ≤ 2) i⟩
    change P' (fieldOf (attSide b i)) = V (attSide b i)
    rw [attSide, fieldOf_attField]
    exact hP'r ⟨i, hi⟩
  · refine (hP'c (fieldOf d)).trans ?_
    rw [attField_fieldOf]

/-! ### Step two: the decoded row -/

/-- A canonical labelling with a value of the natural key has an orbit key there. -/
theorem isOrbitKey_of_natural' {ι : Type*} [Fintype ι] {K : ℕ} {Q : ι → Label.{u}}
    (hQ : orbitCode K Q = Q) {d : ι} (hd : Q d ≠ ⊥)
    (hk : visibilityReplace K K (Q d) = gridPoint K 0) : IsOrbitKey K Q (Q d) := by
  by_contra ho
  have hne := orbitCode_ne_even_of_not_isOrbitKey hd ho 0
  have hP : orbitCode K Q d = gridPoint K (codeBlock K Q (Q d)) := by
    rw [orbitCode_apply]; exact orbitMap_of_not_isOrbitKey hd ho
  have hsv : IsSelfVisible K (orbitCode K Q d) := hP ▸ isSelfVisible_gridPoint K _
  rw [show orbitCode K Q d = Q d from congrFun hQ d] at hsv hne
  exact hne (hsv.symm.trans hk)

/-- **The controller rows of a canonical state are readable** at the grade two. -/
theorem isReadableAt_k2ControllerRow {Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hQ : Q ∈ k2Cat2) (t : Fin k2Ladder.{u}.card) : IsReadableAt 2 Q (k2ControllerRow Q t) := by
  obtain ⟨-, hQl, -, hQc, -⟩ := mem_k2Cat2.mp hQ
  rw [k2ControllerRow_of_isLawfulBelow (isLawfulBelow_one_of_two hQl)]
  rcases Scheme.LadderBaseData.stateExtOf_cases Q _ t with h | h | ⟨e, h⟩ <;> rw [h]
  · exact .inl rfl
  · refine .inr (.inr (by_cases (fun hkey ↦ .inl ?_) fun hkey ↦ .inr hkey))
    obtain ⟨e, he0, hek⟩ := hkey
    have h1 : visibilityReplace 2 2 (1 : Label.{u}) = gridPoint 2 0 :=
      visibilityReplace_one_eq_gridPoint le_rfl
    exact (isOrbitKey_congr hek).mp (isOrbitKey_of_natural' hQc he0 (hek.trans h1))
  · exact isReadableAt_apply Q e

/-- **The decoded row** (as `Seed.ALvl.Good.exists_decodedRow_next`): for a state `W` of the
attachment lawful below `(univ, 2)`, with values self-visible at the grade one and admitted at the
grade two, and a cap `h` self-visible and short at the grade two other than `⊥` at which `W` agrees
with a state `R` of the catalogue, the orbit decoder of `W` at `h` applied to the row of the orbit
code of `W` is lawful on the grade-two scheme, reads `W` on the attachment cells, and agrees with
the row of `R` capped at `h` at every cell: on the ladder by readability and the capped agreement
of the extensions (`Scheme.LadderBaseData.min_stateExtOf_eq`), on the controllers by the capped
agreement of the agreement heights (`Label.min_agreementHeight_eq_of_isShort`). -/
theorem k2_exists_decodedRow {W : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hWl : k2AttachmentBase.{u}.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 2) fun d ↦ W d)
    (hWv : ∀ d, IsSelfVisible 1 (W d)) (hWA : IsAdmitted k2Tops 2 2 fun x ↦ W (attField x))
    {h : Label.{u}} (hh : IsSelfVisible 2 h) (hs : IsShort 2 h) (hb : h ≠ ⊥)
    {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hR : R ∈ k2Cat2)
    (hWR : ∀ d, min (W d) h = min (R d) h) :
    ∃ r : Fin k2Grade2.{u}.card → Label.{u}, k2Grade2.{u}.rows.IsLawful r ∧
      (∀ d, r (k2Att d) = W d) ∧ ∀ z, min (r z) h = min (k2Phi R z) h := by
  obtain ⟨hRB, hRl, -, hRc, -⟩ := mem_k2Cat2.mp hR
  have hPC : orbitCode 2 W ∈ k2Cat2 := mem_k2Cat2.mpr ⟨fun e ↦ orbitMap_mem_codeGrid (by decide) _,
    hWl.orbitCode fun d ↦ d.2.2, fun e ↦ isSelfVisible_one_orbitCode (by decide) (hWv e),
    orbitCode_orbitCode,
    (isAdmitted_iff_of_le_iff (fun _ _ ↦ orbitCode_le_iff) fun _ ↦ orbitCode_eq_bot_iff).mpr hWA⟩
  obtain ⟨hPB, hPl, -, -, -⟩ := mem_k2Cat2.mp hPC
  have hPR : ∀ d, min (orbitCode 2 W d) h = min (R d) h := min_orbitCode_eq hh hs hRc hWR
  have hPW : ∀ d, min (orbitCode 2 W d) h = min (W d) h := fun d ↦ (hPR d).trans (hWR d).symm
  refine ⟨fun z ↦ orbitDecoder 2 W h (k2Phi (orbitCode 2 W) z),
    (isLawful_k2Phi hPC).map_of_apply_eq_bot k2Grade2_grade_le (isWitness_orbitDecoder hh hb)
      (fun _ ↦ eq_bot_of_orbitDecoder_eq_bot hb), fun d ↦ ?_, fun z ↦ ?_⟩
  · change orbitDecoder 2 W h (k2Phi (orbitCode 2 W) (k2Att d)) = W d
    rw [k2Phi_att hPC]
    exact orbitDecoder_orbitCode hPW d
  · change min (orbitDecoder 2 W h (k2Phi (orbitCode 2 W) z)) h = min (k2Phi R z) h
    induction z using Fin.addCases with
    | left t =>
      rw [k2Phi_castAdd, k2Phi_castAdd,
        min_orbitDecoder_eq_of_isReadableAt hh hPW (isReadableAt_k2ControllerRow hPC t),
        k2ControllerRow_of_isLawfulBelow (isLawfulBelow_one_of_two hPl),
        k2ControllerRow_of_isLawfulBelow (isLawfulBelow_one_of_two hRl)]
      exact Scheme.LadderBaseData.min_stateExtOf_eq (B := k2AttachmentBase) k2_card_le hb
        (hh.mono (by decide)) (isLawfulBelow_one_of_two hRl) (isLawfulBelow_one_of_two hPl) hPR t
    | right i =>
      rw [k2Phi_natAdd, k2Phi_natAdd, min_orbitDecoder_eq
        (isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1)]
      exact min_agreementHeight_eq_of_isShort hh hs (fun e ↦ ⟨hPB e, hRB e⟩) hPR _

/-! ### The short lifts at the controllers, and legality -/

/-- A member of a code grid is not the formal top. -/
theorem ne_top_of_mem_codeGrid' {k B : ℕ} {x : Label.{u}} (hx : x ∈ codeGrid k B) : x ≠ ⊤ := by
  rcases mem_codeGrid.mp hx with rfl | ⟨b, -, f, -, rfl⟩
  · exact bot_ne_top
  · exact fun h ↦ WithTop.coe_ne_top (WithBot.coe_injective h)

/-- **The short lift at a grade-two controller** from a side: from `(sideFace b, 2)` to
`(univ, 2)`, at the ambient given by the row of a grade-two controller, at every cap self-visible
and short at the grade two other than `⊥`: the prescription on the side, carried to the attachment,
gives an attachment state agreeing with the controller state capped at the cap
(`ProcessRank.k2_exists_attState`), whose decoded row lifts it
(`ProcessRank.k2_exists_decodedRow`). -/
theorem k2Grade2_cappedLiftAtShort (b : Bool) {v : Fin k2Grade2.{u}.card}
    (hv : k2Grade2.{u}.toCellScheme.gradedIndex v = ((univ : Finset (Fin 4)), 2)) :
    k2Grade2.{u}.rows.CappedLiftAtShort (X := (sideFace b, 2))
      (Y := ((univ : Finset (Fin 4)), 2)) ⟨subset_univ _, le_rfl⟩
      (k2Grade2.{u}.rows.rowBelow v hv) := by
  intro h hh hs hb f hf _ hfS
  obtain ⟨-, i, rfl⟩ := exists_natAdd_of_gradedIndex hv le_rfl
  have hR := (k2Cat2.equivFin.symm i).2
  have hS (e : k2Grade2.{u}.toCellScheme.below ((univ : Finset (Fin 4)), 2)) :
      k2Grade2.{u}.rows.rowBelow (Fin.natAdd _ i) hv e = k2Phi (k2Cat2.equivFin.symm i).1 e.1 :=
    Scheme.appendFullCells_row_natAdd i _
  have hF : sideFace b ≠ univ := by cases b <;> decide
  have hpre := isSourcePrefix_k2Att_k2Grade2.{u} hF 2
  have hs' : k2AttachmentBase.{u}.S.rows.IsLawfulBelow (sideFace b, 2)
      (f ∘ hpre.belowEquiv le_rfl) := by
    have := (hpre.isLawfulBelow_iff (R := k2Grade2.{u}.rows) (X := (sideFace b, 2)) le_rfl).mpr hf
    rwa [show k2Grade2.{u}.rows.comap hpre.isLowerEmbedding = k2AttachmentBase.{u}.S.rows from
      comap_rows_k2Att_k2Grade2] at this
  set V := CellScheme.Rows.extendBot (sideFace b, 2) (f ∘ hpre.belowEquiv le_rfl) with hVdef
  have hV : k2AttachmentBase.{u}.S.rows.IsLawfulBelow (sideFace b, 2) fun d ↦ V d :=
    CellScheme.Rows.isLawfulBelow_extendBot.mpr hs'
  have hmem (j : Fin testScheme.{u}.card) :
      attSide b j ∈ k2AttachmentBase.{u}.S.toCellScheme.below (sideFace b, 2) := by
    rw [← image_attSide]
    exact ⟨j, ⟨subset_univ _, (by decide : ∀ i : Fin 4, testGrade i ≤ 2) j⟩, rfl⟩
  have hVR (j : Fin testScheme.{u}.card) :
      min (V (attSide b j)) h = min ((k2Cat2.equivFin.symm i).1 (attSide b j)) h := by
    rw [hVdef, CellScheme.Rows.extendBot_of_mem _ (hmem j)]
    change min (f (hpre.belowEquiv le_rfl ⟨attSide b j, hmem j⟩)) h = _
    rw [hfS, hS]
    exact congrArg (min · h) (k2Phi_att hR (attSide b j))
  obtain ⟨W, hWl, hWv, hWA, hWV, hWR⟩ := k2_exists_attState b hR hh hV hVR
  obtain ⟨r, hrl, hrW, hrR⟩ := k2_exists_decodedRow hWl hWv hWA hh hs hb.ne' hR hWR
  refine ⟨fun z ↦ r z, hrl.isLawfulBelow _, fun e ↦ ?_, fun d ↦ by rw [hS d]; exact hrR d⟩
  obtain ⟨t, rfl⟩ :=
    (hpre.belowEquiv
      (le_rfl : ((sideFace b, 2) : Finset (Fin 4) × ℕ) ≤ (sideFace b, 2))).surjective e
  obtain ⟨j, -, hj⟩ : t.1 ∈ attSide b '' testScheme.{u}.toCellScheme.below
      ((univ : Finset (Fin 2)), 2) := by
    rw [image_attSide]
    exact t.2
  change r (k2Att t.1) = f (hpre.belowEquiv le_rfl t)
  rw [hrW, ← hj, hWV j, hj, hVdef, CellScheme.Rows.extendBot_of_mem _ t.2]
  rfl

/-- **Owner-capped lifts at every positive cap** of the grade two from a side
(`CellScheme.Rows.hasOwnerCappedLifts_of_rows_short`): the rows of the grade-two controllers are
lawful, short at the grade two and never the formal top, and lift at the short caps. -/
theorem k2Grade2_hasOwnerCappedLifts_pos (b : Bool) {c : Label.{u}} (hcb : ⊥ < c)
    (hc : IsSelfVisible 2 c) :
    k2Grade2.{u}.rows.HasOwnerCappedLifts (subset_univ (sideFace b)) 1 c := by
  refine CellScheme.Rows.hasOwnerCappedLifts_of_rows_short (subset_univ _) hcb hc
    ⟨k2SepCell, k2SepCell_spec.1⟩ fun u hu ↦ ?_
  obtain ⟨-, i, rfl⟩ := exists_natAdd_of_gradedIndex hu le_rfl
  have hS (d : k2Grade2.{u}.toCellScheme.below ((univ : Finset (Fin 4)), 1 + 1)) :
      k2Grade2.{u}.rows.rowBelow (Fin.natAdd _ i) hu d = k2Phi (k2Cat2.equivFin.symm i).1 d.1 :=
    Scheme.appendFullCells_row_natAdd i _
  refine ⟨isConsistent_k2Grade2 _, fun d ↦ ?_, fun d ↦ ?_, k2Grade2_cappedLiftAtShort b hu⟩
  · rw [hS]
    exact isShort_of_mem_codeGrid (k2Phi_mem_codeGrid (k2Cat2.equivFin.symm i).2 _)
  · rw [hS]
    exact ne_top_of_mem_codeGrid' (k2Phi_mem_codeGrid (k2Cat2.equivFin.symm i).2 _)

/-- **The side lifts at the grade two of the grade-two scheme.** -/
theorem k2GradeTwoSideLifts : K2GradeTwoSideLifts.{u} :=
  ⟨k2Grade2_cappedLift_two_of (.inl rfl) fun _ hc hcb ↦
      k2Grade2_hasOwnerCappedLifts_pos false hcb hc,
    k2Grade2_cappedLift_two_of (.inr rfl) fun _ hc hcb ↦
      k2Grade2_hasOwnerCappedLifts_pos true hcb hc⟩

/-- **The mirrored grade-four scheme of the test with `K = 2` is legal.** -/
theorem k2Mirror4_isLegal : k2Mirror4.{u}.IsLegal :=
  k2Mirror4_isLegal_of_gradeTwoSideLifts k2GradeTwoSideLifts

end VaughtConjecture.ProcessRank
