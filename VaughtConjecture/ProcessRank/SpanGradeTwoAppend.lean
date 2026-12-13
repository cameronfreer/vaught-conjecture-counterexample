/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanControllerRow

/-!
# The grade-two controllers, for an arbitrary ladder

Process rank `ω₁`, toward the span of mutual forcing: the capped agreement of profile rows and the
grade-two controllers appended to an arbitrary ladder base, one cell at `(univ, 2)` for each state
of a finite set of states of the grade-two catalogue (`ProcessRank.spanCatalogue`).

* **Capped agreement** (`ProcessRank.min_profileRow_eq`): for members whose profiles are the rank
  vectors of two states agreeing capped at a label `y ≠ ⊥` self-visible at the grade one, the
  profile rows agree capped at `y` on every cell of the ladder.  The two locality results of the
  four-point tests are its specializations (`ProcessRank.min_k1ControllerRow_eq_of_profileRow`,
  `ProcessRank.min_k2ControllerRow_eq_of_profileRow`).
* **The rows** (`ProcessRank.controllerPhi`): for a set `C` of states and a member `sel R` chosen
  for each state `R` of `C`, the controller of `R` reads an old cell of the ladder as the profile
  row of `R` for `sel R`, and the controller of a state `R'` of `C` as the agreement height
  `agreementHeight (grid 2 B) R R'`.  The appended scheme is `ProcessRank.controllerAppend`, its
  row equations `ProcessRank.controllerAppend_rowAt_natAdd_castAdd`, at an old cell of grade at
  most two, and `ProcessRank.controllerAppend_rowAt_natAdd_natAdd`.
* **Lawfulness below `(univ, 2)` and consistency** (`ProcessRank.isLawfulBelow_controllerPhi`,
  `ProcessRank.isConsistent_controllerAppend`): when `C` lies in the catalogue at the grade two and
  the member of each state has the rank vector of the state as profile, every row is lawful below
  `(univ, 2)` on the appended scheme, and its rows are consistent
  (`Scheme.isConsistent_appendFullCells_of_lawfulBelow`), with no grade bound on the base scheme.
  When every cell of the base scheme has grade at most two, every row is a lawful section
  (`ProcessRank.isLawful_controllerPhi`).
* **The two four-point tests** (`ProcessRank.k1Grade2_eq_controllerAppend`,
  `ProcessRank.k2Grade2_eq_controllerAppend`): the grade-two schemes of the tests are the appended
  schemes over their catalogues, with the members of `ProcessRank.k1ControllerRow_eq_profileRow`
  and `ProcessRank.k2ControllerRow_eq_profileRow`.
-/

universe u

/-! ### Consistency from lawfulness below the new cells -/

namespace VaughtConjecture.Scheme

/-- **Consistency after appending cells, from lawfulness below `(univ, k)`**: the old rows are
those of `S`, and each new row need only be lawful below the graded index `(univ, k)` of its
cell.  `Scheme.isConsistent_appendFullCells` is the case of lawful new rows. -/
theorem isConsistent_appendFullCells_of_lawfulBelow {n k M : ℕ} {S : Scheme.{u} n}
    {r : Fin M → Fin (S.card + M) → Label.{u}}
    {h : ∀ d, ¬ ((Finset.univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}
    (hS : S.rows.IsConsistent)
    (hr : ∀ i, (S.appendFullCells k M r h).rows.IsLawfulBelow ((Finset.univ : Finset (Fin n)), k)
      fun t ↦ r i t.1) :
    (S.appendFullCells k M r h).rows.IsConsistent := by
  intro s
  induction s using Fin.addCases with
  | right i =>
    rw [appendFullCells_row_natAdd_eq]
    have hg : (S.appendFullCells k M r h).toCellScheme.gradedIndex (Fin.natAdd S.card i) =
        (Finset.univ, k) := appendFullCellsScheme_gradedIndex_natAdd S k M i
    generalize (S.appendFullCells k M r h).toCellScheme.gradedIndex (Fin.natAdd S.card i) = G
      at hg ⊢
    subst hg
    exact hr i
  | left s =>
    have hφ := isLowerEmbedding_castAdd k M r h
    refine (CellScheme.Rows.isLawfulBelow_comap_iff hφ (hφ.image_below_gradedIndex s)).mp ?_
    rw [comap_rows_castAdd]
    convert hS s using 1
    funext t
    exact congrArg (fun R : S.toCellScheme.Rows ↦ R.row s t) comap_rows_castAdd

end VaughtConjecture.Scheme

namespace VaughtConjecture.ProcessRank

open Label Finset Scheme

/-! ### Capped agreement of profile rows -/

section Agreement

variable {n H : ℕ} {S : Scheme.{u} n} {Q : Type} [Fintype Q]

/-- **Capped agreement of profile rows**: for members `a`, `a'` whose profiles are the rank vectors
of states `R`, `R'` agreeing capped at a label `y ≠ ⊥` self-visible at the grade one, the profile
rows agree capped at `y` on every cell of the ladder.  On the cells of the scheme the rows are the
states; on the ladder points the ranks of the two states agree up to the low count of `y`
(`Label.rankAgree_of_min_eq`), hence so do the base indices (`Scheme.baseIndex_agree`), and the
positive tables agree capped at `y` there (`Label.min_posTable_eq`). -/
theorem min_profileRow_eq (prof : Q → Fin S.card → ℕ) (hprof : ∀ a d, prof a d ≤ H)
    {R R' : Fin S.card → Label.{u}} {a a' : Q} (hr : ∀ d, prof a d = rankVector R d)
    (hr' : ∀ d, prof a' d = rankVector R' d) {y : Label.{u}} (hy0 : y ≠ ⊥)
    (hy1 : IsSelfVisible 1 y) (hag : ∀ e, min (R' e) y = min (R e) y)
    (t : Fin (S.card + ladderCard S Q H)) :
    min (profileRow (H := H) prof a' R' t) y = min (profileRow (H := H) prof a R t) y := by
  unfold profileRow
  induction t using Fin.addCases with
  | left e => rw [Fin.append_left, Fin.append_left]; exact hag e
  | right j =>
    rw [Fin.append_right, Fin.append_right]
    set L := lowCount R y
    have hag' : RankAgree (prof a') (prof a) (L + 1) := by
      rw [show prof a' = rankVector R' from funext hr', show prof a = rankVector R from funext hr]
      exact rankAgree_of_min_eq hag hy0
    have hcut := Scheme.baseIndex_agree (H := H) (prof := prof) a' a (Fin.natAdd _ j)
    refine min_posTable_eq hag (one_le_of_isSelfVisible hy1 hy0) ?_
    rcases le_or_gt (L + 1) H with hLH | hLH
    · have hc : L + 1 ≤ rankCut H (prof a') (prof a) := le_rankCut hLH hag'
      have e := congrArg (min · (L + 1)) hcut
      simp only [min_assoc, min_eq_right hc] at e
      exact e
    · have hc : H ≤ rankCut H (prof a') (prof a) := le_rankCut le_rfl (hag'.mono hLH.le)
      rw [min_eq_left ((Scheme.baseIndex_le hprof a' _).trans hc),
        min_eq_left ((Scheme.baseIndex_le hprof a _).trans hc)] at hcut
      rw [hcut]

end Agreement

/-- **Locality of the controller rows of the test with `K = 1`**, as capped agreement of profile
rows (`ProcessRank.min_profileRow_eq`). -/
theorem min_k1ControllerRow_eq_of_profileRow {R Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ k1Cat2) (hQ : Q ∈ k1Cat2) {y : Label.{u}} (hy0 : y ≠ ⊥) (hy1 : IsSelfVisible 1 y)
    (hag : ∀ e, min (Q e) y = min (R e) y) (t : Fin k1Ladder.{u}.card) :
    min (k1ControllerRow Q t) y = min (k1ControllerRow R t) y := by
  rw [k1ControllerRow_eq_profileRow hQ, k1ControllerRow_eq_profileRow hR]
  exact min_profileRow_eq k1Prof k1Prof_le (k1Prof_ofState _ _) (k1Prof_ofState _ _) hy0 hy1 hag t

/-- **Locality of the controller rows of the test with `K = 2`**, as capped agreement of profile
rows (`ProcessRank.min_profileRow_eq`). -/
theorem min_k2ControllerRow_eq_of_profileRow {R Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ k2Cat2) (hQ : Q ∈ k2Cat2) {y : Label.{u}} (hy0 : y ≠ ⊥) (hy1 : IsSelfVisible 1 y)
    (hag : ∀ e, min (Q e) y = min (R e) y) (t : Fin k2Ladder.{u}.card) :
    min (k2ControllerRow Q t) y = min (k2ControllerRow R t) y := by
  rw [k2ControllerRow_eq_profileRow hQ, k2ControllerRow_eq_profileRow hR]
  exact min_profileRow_eq _ (rankProf_le _ _) (rankProf_ofLawfulBelowOne _ _ _)
    (rankProf_ofLawfulBelowOne _ _ _) hy0 hy1 hag t

/-! ### The appended controllers -/

section Append

variable {n : ℕ} {S : Scheme.{u} n} {Q : Type} [Fintype Q]

/-- **The row of the controller of a state** `R` of a set `C` of states, with a member `sel R`
chosen for each state: the profile row of `R` for `sel R` on the old cells of the ladder, the
agreement heights in `grid 2 B` with the states of `C` on the new cells. -/
noncomputable def controllerPhi (H : ℕ) (prof : Q → Fin S.card → ℕ) (B : ℕ)
    (C : Finset (Fin S.card → Label.{u})) (sel : C → Q) (R : C) :
    Fin (S.card + ladderCard S Q H + C.card) → Label.{u} :=
  Fin.append (profileRow (H := H) prof (sel R) R.1) fun i ↦
    agreementHeight (grid 2 B) R.1 (C.equivFin.symm i).1

variable {H : ℕ} {prof : Q → Fin S.card → ℕ} {B : ℕ} {C : Finset (Fin S.card → Label.{u})}
  {sel : C → Q}

theorem controllerPhi_castAdd (R : C) (z : Fin (S.card + ladderCard S Q H)) :
    controllerPhi H prof B C sel R (Fin.castAdd _ z) = profileRow (H := H) prof (sel R) R.1 z :=
  Fin.append_left _ _ z

theorem controllerPhi_natAdd (R : C) (i : Fin C.card) :
    controllerPhi H prof B C sel R (Fin.natAdd _ i) =
      agreementHeight (grid 2 B) R.1 (C.equivFin.symm i).1 :=
  Fin.append_right _ _ i

/-- **No cell of the ladder lies above `(univ, 2)`**, when no cell of the base scheme does: the
ladder points grade one. -/
theorem ladderBase_not_le {hS : S.NoFullOne}
    (hS2 : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d)
    (z : Fin (Scheme.ladderBase H prof hS).card) :
    ¬ ((univ : Finset (Fin n)), 2) ≤ (Scheme.ladderBase H prof hS).toCellScheme.gradedIndex z := by
  induction z using Fin.addCases with
  | left e =>
    erw [Scheme.appendFullCellsScheme_gradedIndex_castAdd]
    exact hS2 e
  | right j =>
    erw [Scheme.appendFullCellsScheme_gradedIndex_natAdd]
    exact fun h ↦ Nat.not_succ_le_self 1 h.2

variable (H prof) in
/-- **The grade-two controllers appended to the ladder**: the ladder base with one controller at
`(univ, 2)` for each state `R` of `C`, its row `controllerPhi` of `R`. -/
noncomputable abbrev controllerAppend (hS : S.NoFullOne)
    (hS2 : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d) (B : ℕ)
    (C : Finset (Fin S.card → Label.{u})) (sel : C → Q) : Scheme.{u} n :=
  (Scheme.ladderBase H prof hS).appendFullCells 2 C.card
    (fun i ↦ controllerPhi H prof B C sel (C.equivFin.symm i)) (ladderBase_not_le hS2)

variable {hS : S.NoFullOne}
  {hS2 : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}

/-- Every cell of the ladder has grade at most two, when every cell of the base scheme does. -/
theorem ladderBase_grade_le (hgr : ∀ d, S.toCellScheme.grade d ≤ 2)
    (z : Fin (Scheme.ladderBase H prof hS).card) :
    (Scheme.ladderBase H prof hS).toCellScheme.grade z ≤ 2 :=
  grade_appendFullCells_le hgr (by decide) z

/-- Every cell of the appended scheme lies below `(univ, 2)`. -/
theorem controllerAppend_mem_below (hgr : ∀ d, S.toCellScheme.grade d ≤ 2)
    (z : Fin (controllerAppend H prof hS hS2 B C sel).card) :
    z ∈ (controllerAppend H prof hS hS2 B C sel).toCellScheme.below
      ((univ : Finset (Fin n)), 2) :=
  ⟨subset_univ _, (grade_appendFullCells_le
    (r := fun i ↦ controllerPhi H prof B C sel (C.equivFin.symm i)) (h := ladderBase_not_le hS2)
    (ladderBase_grade_le hgr) le_rfl z :)⟩

/-- **The row of a state of the catalogue is lawful below `(univ, 2)` on the appended scheme**,
when `C` lies in the catalogue at the grade two and the chosen members have the rank vectors of the
states as profiles; no grade bound on the base scheme is needed.  An old cell below `(univ, 2)`
lies below its own graded index, which is not above `(univ, 2)`
(`ProcessRank.ladderBase_not_le`), where the row is the profile row, lawful below `(univ, 2)` on the
ladder (`ProcessRank.profileRow_lawfulBelow`).  At the controller of a state `R'` the witness is
the identity with the suppressor equal to the agreement height `κ` of the two states, the profile
rows agreeing capped at `κ` (`ProcessRank.min_profileRow_eq`) and the agreement heights comparing
by `Label.agreementHeight_tri`; availability at a new cell is witnessed by the controller of the
state itself, which reads the top of the grid. -/
theorem isLawfulBelow_controllerPhi {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K : ℕ}
    (hwf : S.IsWellFormed) (hH : 0 < H) (hprof : ∀ a d, prof a d ≤ H)
    (hC : C ⊆ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d) (R : C) :
    (controllerAppend H prof hS hS2 B C sel).rows.IsLawfulBelow ((univ : Finset (Fin n)), 2)
      fun z ↦ controllerPhi H prof B C sel R z := by
  obtain ⟨hRB, hRl, hRv, -, -⟩ := (mem_spanCatalogue ..).mp (hC R.2)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, C.equivFin.symm i₀ = R := ⟨C.equivFin R, by simp⟩
  have hold := profileRow_lawfulBelow (hS := hS) prof hwf hH hprof (sel R) (hsel R)
    (k := 2) (by decide) hRl hRv
  have hpart (e : Fin (Scheme.ladderBase H prof hS).card)
      (he : (Scheme.ladderBase H prof hS).toCellScheme.gradedIndex e ≤
        ((univ : Finset (Fin n)), 2)) :
      (controllerAppend H prof hS hS2 B C sel).rows.IsLawfulBelow
        ((Scheme.ladderBase H prof hS).toCellScheme.gradedIndex e)
        fun z ↦ controllerPhi H prof B C sel R z := by
    refine (Scheme.isLawfulBelow_appendFullCells_iff (ladderBase_not_le hS2 e)).mpr ?_
    exact (CellScheme.Rows.isLawfulBelow_congr
      (w := fun d ↦ profileRow (H := H) prof (sel R) R.1 d)
      (w' := fun d ↦ controllerPhi H prof B C sel R (Fin.castAdd _ d))
      fun d _ ↦ (controllerPhi_castAdd R d).symm).mp (hold.mono he)
  have hcell {e : Fin (Scheme.ladderBase H prof hS).card}
      (he : Fin.castAdd C.card e ∈ (controllerAppend H prof hS hS2 B C sel).toCellScheme.below
        ((univ : Finset (Fin n)), 2)) :
      (Scheme.ladderBase H prof hS).toCellScheme.gradedIndex e ≤ ((univ : Finset (Fin n)), 2) ∧
        Fin.castAdd C.card e ∈ (controllerAppend H prof hS hS2 B C sel).toCellScheme.below
          ((Scheme.ladderBase H prof hS).toCellScheme.gradedIndex e) := by
    have hg : (controllerAppend H prof hS hS2 B C sel).toCellScheme.gradedIndex
        (Fin.castAdd C.card e) = (Scheme.ladderBase H prof hS).toCellScheme.gradedIndex e :=
      Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e
    rw [CellScheme.mem_below, hg] at he
    exact ⟨he, by rw [CellScheme.mem_below, hg]⟩
  refine CellScheme.Rows.isLawfulBelow_iff_forall.mpr
    ⟨fun z hz ↦ ?_, fun s hs ↦ ?_, fun s t ht hst hg ↦ ?_⟩
  · induction z using Fin.addCases with
    | left e =>
      obtain ⟨he, hm⟩ := hcell hz
      exact (CellScheme.Rows.isLawfulBelow_iff_forall.mp (hpart e he)).1 _ hm
    | right i =>
      rw [Scheme.appendFullCellsScheme_grade_natAdd, controllerPhi_natAdd]
      exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1
  · induction s using Fin.addCases with
    | left e =>
      obtain ⟨he, hm⟩ := hcell hs
      exact (CellScheme.Rows.isLawfulBelow_iff_forall.mp (hpart e he)).2.1 _ hm
    | right i =>
      set R' := C.equivFin.symm i
      set κ := agreementHeight (grid 2 B) R.1 R'.1 with hκ
      have hκm : κ ∈ grid 2 B := (agreementHeight_spec (bot_mem_grid _ _) _ _).1
      have hκv : IsSelfVisible 2 κ := isSelfVisible_of_mem_grid hκm
      refine ⟨constStepSuppressor 2 κ, id, ⟨antitone_constStepSuppressor _ _,
        isSelfVisible_constStepSuppressor hκv, rfl, monotone_id, fun _ _ _ _ _ ↦ rfl⟩,
        fun t ↦ ?_⟩
      have htk : (controllerAppend H prof hS hS2 B C sel).toCellScheme.grade t ≤ 2 := by
        exact t.2.2.trans
          (congrArg Prod.snd (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i)).le
      rw [Scheme.appendFullCells_row_natAdd, constStepSuppressor_of_le _ htk, id,
        controllerPhi_natAdd, ← hκ]
      obtain ⟨t, -⟩ := t
      dsimp only
      induction t using Fin.addCases with
      | left z =>
        rw [controllerPhi_castAdd, controllerPhi_castAdd]
        by_cases hκ0 : κ = ⊥
        · rw [hκ0, min_bot_right, min_bot_right]
        exact min_profileRow_eq prof hprof (hsel R') (hsel R) hκ0 (hκv.mono (by decide))
          (agreementHeight_spec (bot_mem_grid _ _) R.1 R'.1).2 z
      | right i' =>
        rw [controllerPhi_natAdd, controllerPhi_natAdd]
        exact agreementHeight_tri (bot_mem_grid _ _) _ _ _
  · induction t using Fin.addCases with
    | left e =>
      obtain ⟨he, hm⟩ := hcell ht
      exact (CellScheme.Rows.isLawfulBelow_iff_forall.mp (hpart e he)).2.2 s _ hm hst hg
    | right i =>
      refine ⟨Fin.natAdd _ i₀, by
        rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd,
          Scheme.appendFullCellsScheme_gradedIndex_natAdd], ?_⟩
      rw [Scheme.appendFullCellsScheme_grade_natAdd] at hg
      rw [controllerPhi_natAdd, hi₀, agreementHeight_self (gridPoint_mem_grid le_rfl)
        (fun _ hx ↦ le_gridPoint_of_mem_grid hx)]
      induction s using Fin.addCases with
      | left z =>
        rw [Scheme.appendFullCellsScheme_grade_castAdd] at hg
        rw [controllerPhi_castAdd]
        induction z using Fin.addCases with
        | left d =>
          unfold profileRow
          rw [Fin.append_left]
          exact le_gridPoint_of_mem_codeGrid (hRB d)
        | right j =>
          rw [Scheme.appendFullCellsScheme_grade_natAdd] at hg
          exact absurd hg (by decide)
      | right _ =>
        rw [controllerPhi_natAdd]
        exact le_gridPoint_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1

/-- **The row of a state of the catalogue is a lawful section of the appended scheme**, when
every cell of the base scheme has grade at most two, so that every cell of the appended scheme
lies below `(univ, 2)` (`ProcessRank.isLawfulBelow_controllerPhi`). -/
theorem isLawful_controllerPhi {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K : ℕ}
    (hwf : S.IsWellFormed) (hH : 0 < H) (hprof : ∀ a d, prof a d ≤ H)
    (hgr : ∀ d, S.toCellScheme.grade d ≤ 2) (hC : C ⊆ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d) (R : C) :
    (controllerAppend H prof hS hS2 B C sel).rows.IsLawful (controllerPhi H prof B C sel R) :=
  (isLawfulBelow_controllerPhi hwf hH hprof hC hsel R).isLawful (controllerAppend_mem_below hgr)

/-- **The appended scheme has consistent rows**, with no grade bound on the base scheme
(`Scheme.isConsistent_appendFullCells_of_lawfulBelow`), over a consistent ladder base
(`Scheme.isConsistent_ladderBase`). -/
theorem isConsistent_controllerAppend {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K : ℕ}
    (hwf : S.IsWellFormed) (hcons : S.rows.IsConsistent) (hH : 0 < H)
    (hprof : ∀ a d, prof a d ≤ H) (hrank : RankTablesLawful S H prof)
    (hC : C ⊆ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d) :
    (controllerAppend H prof hS hS2 B C sel).rows.IsConsistent :=
  Scheme.isConsistent_appendFullCells_of_lawfulBelow
    (Scheme.isConsistent_ladderBase hwf hcons hH hprof hrank)
    fun i ↦ isLawfulBelow_controllerPhi (hS2 := hS2) hwf hH hprof hC hsel (C.equivFin.symm i)

/-! ### The row equations -/

/-- **The row of a controller**: the controller of the `i`-th state reads every cell of grade at
most two of the appended scheme through the row of that state. -/
theorem controllerAppend_rowAt_natAdd (i : Fin C.card)
    (z : Fin (controllerAppend H prof hS hS2 B C sel).card)
    (hz : (controllerAppend H prof hS hS2 B C sel).toCellScheme.grade z ≤ 2) :
    (controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i) z =
      controllerPhi H prof B C sel (C.equivFin.symm i) z := by
  have hz' : z ∈ (controllerAppend H prof hS hS2 B C sel).toCellScheme.below
      ((controllerAppend H prof hS hS2 B C sel).toCellScheme.gradedIndex (Fin.natAdd _ i)) := by
    rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_natAdd]
    exact ⟨subset_univ _, hz⟩
  rw [Scheme.rowAt_of_mem hz', Scheme.appendFullCells_row_natAdd]

/-- **The old-cell equation**: a controller reads an old cell of the ladder of grade at most two
through the profile row of its state for its chosen member. -/
theorem controllerAppend_rowAt_natAdd_castAdd (i : Fin C.card)
    (z : Fin (S.card + ladderCard S Q H))
    (hz : (Scheme.ladderBase H prof hS).toCellScheme.grade z ≤ 2) :
    (controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i) (Fin.castAdd _ z) =
      profileRow (H := H) prof (sel (C.equivFin.symm i)) (C.equivFin.symm i).1 z := by
  rw [controllerAppend_rowAt_natAdd i _ (by rwa [Scheme.appendFullCellsScheme_grade_castAdd]),
    controllerPhi_castAdd]

/-- **The new-controller equation**: a controller reads another controller as the agreement
height of their states. -/
theorem controllerAppend_rowAt_natAdd_natAdd (i i' : Fin C.card) :
    (controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i) (Fin.natAdd _ i') =
      agreementHeight (grid 2 B) (C.equivFin.symm i).1 (C.equivFin.symm i').1 := by
  rw [controllerAppend_rowAt_natAdd i _ (by rw [Scheme.appendFullCellsScheme_grade_natAdd]),
    controllerPhi_natAdd]

/-- **The row of a controller, for a base scheme of grades at most two**: every cell of the
appended scheme is read through the row of the state. -/
theorem controllerAppend_rowAt_natAdd_of_grade_le (hgr : ∀ d, S.toCellScheme.grade d ≤ 2)
    (i : Fin C.card) (z : Fin (controllerAppend H prof hS hS2 B C sel).card) :
    (controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i) z =
      controllerPhi H prof B C sel (C.equivFin.symm i) z :=
  controllerAppend_rowAt_natAdd i z (controllerAppend_mem_below hgr z).2

/-- **The old-cell equation, for a base scheme of grades at most two**: every old cell is read
through the profile row. -/
theorem controllerAppend_rowAt_natAdd_castAdd_of_grade_le (hgr : ∀ d, S.toCellScheme.grade d ≤ 2)
    (i : Fin C.card) (z : Fin (S.card + ladderCard S Q H)) :
    (controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i) (Fin.castAdd _ z) =
      profileRow (H := H) prof (sel (C.equivFin.symm i)) (C.equivFin.symm i).1 z :=
  controllerAppend_rowAt_natAdd_castAdd i z (ladderBase_grade_le hgr z)

end Append

/-! ### The two four-point tests -/

/-- The member of a state of the grade-two catalogue of the test with `K = 1`. -/
noncomputable def k1Sel (R : k1Cat2.{u}) : K1Member.{u} :=
  K1Member.ofState (k1Cat2_hyps R.2).1 (k1Cat2_hyps R.2).2

/-- The member of a state of the grade-two catalogue of the test with `K = 2`. -/
noncomputable def k2Sel (R : k2Cat2.{u}) : RankMember k2AttachmentBase.{u}.S 8 :=
  RankMember.ofLawfulBelowOne (H := 8) k2AttachmentBase.wf k2_card_le
    (isLawfulBelow_one_of_two (mem_k2Cat2.mp R.2).2.1)

/-- **The grade-two scheme of the test with `K = 1` is the appended scheme** over its catalogue,
with the restricted members of the states. -/
theorem k1Grade2_eq_controllerAppend :
    k1Grade2.{u} = controllerAppend 8 k1Prof k2AttachmentBase.noFull attachment_not_le 16 k1Cat2
      k1Sel := by
  have e : (fun i ↦ k1Phi (k1Cat2.equivFin.symm i).1) = fun i ↦
      controllerPhi 8 k1Prof 16 k1Cat2 k1Sel (k1Cat2.equivFin.symm i) := by
    funext i
    unfold k1Phi controllerPhi
    rw [k1ControllerRow_eq_profileRow (k1Cat2.equivFin.symm i).2]
    rfl
  unfold controllerAppend k1Grade2
  rw [e]

/-- **The grade-two scheme of the test with `K = 2` is the appended scheme** over its catalogue,
with the rank members of the states read from the grade one. -/
theorem k2Grade2_eq_controllerAppend :
    k2Grade2.{u} = controllerAppend 8 (rankProf k2AttachmentBase.S 8) k2AttachmentBase.noFull
      attachment_not_le 16 k2Cat2 k2Sel := by
  have e : (fun i ↦ k2Phi (k2Cat2.equivFin.symm i).1) = fun i ↦
      controllerPhi 8 (rankProf k2AttachmentBase.S 8) 16 k2Cat2 k2Sel (k2Cat2.equivFin.symm i) := by
    funext i
    unfold k2Phi controllerPhi
    rw [k2ControllerRow_eq_profileRow (k2Cat2.equivFin.symm i).2]
    rfl
  unfold controllerAppend k2Grade2
  rw [e]

/-- **The test with `K = 1` satisfies the hypotheses of the appended scheme**: its catalogue is the
catalogue at the grade two, its members have the rank vectors of the states as profiles, and the
cells of the attachment have grade at most two. -/
theorem k1Grade2_controllerHyps :
    k1Cat2.{u} ⊆ spanCatalogue k2AttachmentBase.{u}.S attField k1Tops 1 16 2 ∧
      (∀ (R : k1Cat2.{u}) d, k1Prof (k1Sel R) d = rankVector R.1 d) ∧
      ∀ d, k2AttachmentBase.{u}.S.toCellScheme.grade d ≤ 2 :=
  ⟨spanCatalogue_k1_two.ge, fun _ ↦ k1Prof_ofState _ _,
    fun e ↦ (by decide : ∀ e : Fin 8, attGrade e ≤ 2) e⟩

/-- **The test with `K = 2` satisfies the hypotheses of the appended scheme.** -/
theorem k2Grade2_controllerHyps :
    k2Cat2.{u} ⊆ spanCatalogue k2AttachmentBase.{u}.S attField k2Tops 2 16 2 ∧
      (∀ (R : k2Cat2.{u}) d, rankProf k2AttachmentBase.S 8 (k2Sel R) d = rankVector R.1 d) ∧
      ∀ d, k2AttachmentBase.{u}.S.toCellScheme.grade d ≤ 2 :=
  ⟨spanCatalogue_k2_two.ge, fun _ ↦ rankProf_ofLawfulBelowOne _ _ _,
    fun e ↦ (by decide : ∀ e : Fin 8, attGrade e ≤ 2) e⟩

end VaughtConjecture.ProcessRank
