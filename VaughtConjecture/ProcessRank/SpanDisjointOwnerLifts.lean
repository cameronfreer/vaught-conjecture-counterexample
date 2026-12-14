/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanDisjointAdmittedSide

/-!
# The owner-capped lifts from a side of the disjoint attachment

Process rank `ω₁`, toward the span of mutual forcing: the owner-capped lifts from `(side b, j + 1)`
into `(univ, j + 1)` on a level of the tower over the disjoint attachment at the grade `j + 1`,
the premise of the one-grade reduction `ProcessRank.DisjointAtt.cappedLift_side_succ`.

* **The cap `⊥`** (`ProcessRank.DisjointAtt.hasOwnerCappedLifts_bot`): the prescription, capped at
  the label of its owner, on the side `b`, and `⊥` on the other side, glue to a state of the
  attachment lawful below `(univ, j + 1)`.  It is admitted: a top cell has its copy on the other
  side at `⊥`, so the state is not separated, and with no top cell admission is empty.  The section
  of the level reads it literally and lawfully (`ProcessRank.SpanLvl.Good.lawful`,
  `ProcessRank.SpanLvl.Good.literal`).
* **The positive caps** (`ProcessRank.DisjointAtt.cappedLiftAtShort_of_rowState`,
  `ProcessRank.DisjointAtt.hasOwnerCappedLifts_of_rowState`): when every cell at `(univ, j + 1)`
  reads, as its row, a row labelling `Γ` at a state of the catalogue at the grade `j + 1`, with
  `Γ` lawful, literal on the attachment, readable, in the code grid, and keeping capped agreement
  at the short caps, a prescription on the side agreeing capped with the row of such a cell
  extends: the one-sided state lift on the scheme (`ProcessRank.oneSidedStateLift`) gives an
  admissible state reading the prescription on the side and agreeing capped with the state of the
  cell, and the orbit decoder of that state applied to `Γ` at its orbit code is the lift, as for the
  four-point tests (`ProcessRank.k1Grade2_cappedLiftAtShort`).  The state lift is stated for top
  cells of grade at most the threshold `K`; this bound is the explicit premise `hTK`.
* **The two kinds of levels**: the initial level, with `Γ` the rows of the grade-two controllers
  (`ProcessRank.DisjointAtt.initLvl_hown`), and a next level, with `Γ` the row labelling of the
  level below, readable by the readability of that level
  (`ProcessRank.DisjointAtt.next_hown`).
-/

universe u

namespace VaughtConjecture.ProcessRank.DisjointAtt

open Finset Label

variable {n : ℕ} {S : Scheme.{u} n} {Q : Type} [Fintype Q] {H : ℕ}
  {prof : Q → Fin (disjointScheme S).card → ℕ} {hD : (disjointScheme S).NoFullOne}
  {T : Set (Fin S.card)} {K B : ℕ}

/-- A cell of the attachment below the other side is not below the side. -/
theorem not_subset_side_of_subset_not (hwf : S.IsWellFormed) (b : Bool)
    {d : Fin (disjointScheme S).card}
    (hd : (disjointScheme S).toCellScheme.scope d ⊆ side n (!b)) :
    ¬ (disjointScheme S).toCellScheme.scope d ⊆ side n b := fun h ↦ by
  have h' := subset_inter h hd
  rw [side_inter_side_not] at h'
  obtain ⟨x, hx⟩ := scope_nonempty (isWellFormed hwf) d
  exact notMem_empty x (h' hx)

/-- **The constant state `⊥` is admissible** at every grade: lawful, self-visible, and admitted,
its two copies of every cell being equal. -/
theorem spanAdm_bot (j : ℕ) :
    SpanAdm (disjointScheme S) (dField S) T K j fun _ ↦ (⊥ : Label.{u}) :=
  ⟨CellScheme.Rows.isLawfulBelow_const_bot _, fun _ ↦ isSelfVisible_bot 1, fun _ _ _ _ ↦ rfl⟩

/-! ### The cap `⊥` -/

/-- **Owner-capped lifts at the cap `⊥` from a side**, on a good embedded level at the grade
`j + 1`.  For a prescription `p` lawful below `(side b, j + 1)` with an owner `o`, the state of the
attachment reading `p` capped at the label of `o` on the side and `⊥` elsewhere is lawful below
`(univ, j + 1)`, glued from the two sides.  It is admissible at the grade `j + 1`: the copy on the
other side of a top cell reads `⊥`, so the state is not separated.  Its section is lawful below
`(univ, j + 1)` and reads it on the attachment. -/
theorem hasOwnerCappedLifts_bot (hwf : S.IsWellFormed) (hn : 0 < n) {j : ℕ}
    {M : SpanLvl (disjointScheme S) H prof hD (j + 1)} (hM : M.Good (dField S) T K B)
    (hE : M.Embedded) (b : Bool) :
    M.sch.rows.HasOwnerCappedLifts (subset_univ (side n b)) j ⊥ := by
  intro p q hp _ _ o ho _ _
  have hwfD := isWellFormed hwf
  have hpre := hE.isSourcePrefix (X := (side n b, j + 1)) (side_ne_univ hn b)
  have hs : (disjointScheme S).rows.IsLawfulBelow (side n b, j + 1)
      (p ∘ hpre.belowEquiv le_rfl) := by
    have := (hpre.isLawfulBelow_iff (R := M.sch.rows) (X := (side n b, j + 1)) le_rfl).mpr hp
    rwa [hE.comap_rows_attEmb] at this
  have hc : IsSelfVisible (j + 1) (p o) := hp.isSelfVisible_of_gradedIndex_eq ho
  have hs' := hs.min_const_of_isSelfVisible hc
  set P : Fin (disjointScheme S).card → Label.{u} := CellScheme.Rows.extendBot (side n b, j + 1)
    (fun d ↦ min ((p ∘ hpre.belowEquiv le_rfl) d) (p o)) with hPdef
  have hPF : (disjointScheme S).rows.IsLawfulBelow (side n b, j + 1) fun d ↦ P d :=
    CellScheme.Rows.isLawfulBelow_extendBot.mpr hs'
  have hPbot (d : Fin (disjointScheme S).card)
      (hd : d ∉ (disjointScheme S).toCellScheme.below (side n b, j + 1)) : P d = ⊥ := by
    rw [hPdef]
    unfold CellScheme.Rows.extendBot
    exact dite_eq_right fun h ↦ hd h
  have hPG : (disjointScheme S).rows.IsLawfulBelow (side n (!b), j + 1) fun d ↦ P d :=
    (CellScheme.Rows.isLawfulBelow_congr (w := fun d ↦ P d) (w' := fun _ ↦ ⊥)
      fun d hd ↦ hPbot d fun h ↦ not_subset_side_of_subset_not hwf b hd.1 h.1).mpr
        (CellScheme.Rows.isLawfulBelow_const_bot _)
  have hP : (disjointScheme S).rows.IsLawfulBelow ((univ : Finset (Fin (n + n))), j + 1)
      fun d ↦ P d :=
    hPF.glue hPG fun d hd ↦ (scope_subset_side d b).imp (fun h ↦ ⟨h, hd.2⟩) fun h ↦ ⟨h, hd.2⟩
  have hadm : SpanAdm (disjointScheme S) (dField S) T K (j + 1) P := by
    refine ⟨hP, fun e ↦ ?_, fun _ hsep d hd ↦ ?_⟩
    · by_cases he : e ∈ (disjointScheme S).toCellScheme.below
        ((univ : Finset (Fin (n + n))), j + 1)
      · exact ((CellScheme.Rows.isLawfulBelow_iff_forall.mp hP).1 e he).mono
          (hwfD.isWellFormed.grade_pos e)
      · rw [hPbot e fun h ↦ he ⟨subset_univ _, h.2⟩]
        exact isSelfVisible_bot 1
    · exfalso
      have h1 := (hsep (sideField (!b) d) (by cases b <;> exact hd)).1
      change ⊥ < P (sideCopy S (!b) d) at h1
      rw [hPbot _ fun h ↦ not_subset_side_of_subset_not hwf b (scope_sideCopy_subset (!b) d)
        h.1] at h1
      exact lt_irrefl _ h1
  refine ⟨fun d ↦ M.σ P d, hM.lawful P hadm, fun e ↦ ?_,
    fun d ↦ by rw [min_bot_right, min_bot_right]⟩
  obtain ⟨t, rfl⟩ := (hpre.belowEquiv (le_rfl : ((side n b, j + 1) : Finset (Fin (n + n)) × ℕ) ≤
    (side n b, j + 1))).surjective e
  change M.σ P (M.attEmb t.1) = min (p (hpre.belowEquiv le_rfl t)) (p o)
  rw [hM.literal P hadm, hPdef, CellScheme.Rows.extendBot_of_mem _ t.2]
  rfl

/-! ### The positive caps, from the row labelling of the cells at the full face -/

section RowState

variable {j : ℕ} {M : SpanLvl (disjointScheme S) H prof hD (j + 1)}
  (Γ : (Fin (disjointScheme S).card → Label.{u}) → Fin M.sch.card → Label.{u})

/-- **The lift at a short cap below the row of a cell reading a state.**  Let the row of a cell
`u` at `(univ, j + 1)` be `Γ` at a state `R` of the catalogue at the grade `j + 1`, with `Γ`
lawful below `(univ, j + 1)`, literal on the attachment, readable and keeping capped agreement at
the states of the catalogue.  A prescription `f` lawful below `(side b, j + 1)` agreeing with that
row capped at a cap `h` (self-visible and short at the grade `j + 1`, not `⊥`) extends: the
one-sided state lift on the scheme gives an admissible state `W` equal to `f` on the side and
agreeing with `R` capped at `h`, and the orbit decoder of `W` at `h` applied to `Γ` at the orbit
code of `W` is lawful, reads `W` on the attachment, and agrees with `Γ R` capped at `h`. -/
theorem cappedLiftAtShort_of_rowState (hS : S.IsLegal) (hTK : ∀ d ∈ T, S.toCellScheme.grade d ≤ K)
    (hB : 2 * (disjointScheme S).card ≤ B) (hj : j + 1 ≤ n) (hE : M.Embedded)
    (hΓl : ∀ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B (j + 1),
      M.sch.rows.IsLawfulBelow ((univ : Finset (Fin (n + n))), j + 1) fun z ↦ Γ R z)
    (hΓa : ∀ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B (j + 1), ∀ e,
      Γ R (M.attEmb e) = R e)
    (hΓr : ∀ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B (j + 1), ∀ z,
      IsReadableAt (j + 1) R (Γ R z))
    (hΓc : ∀ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B (j + 1),
      ∀ R' ∈ spanCatalogue (disjointScheme S) (dField S) T K B (j + 1), ∀ h : Label.{u},
      IsSelfVisible (j + 1) h → IsShort (j + 1) h → (∀ d, min (R d) h = min (R' d) h) →
        ∀ z, min (Γ R z) h = min (Γ R' z) h)
    (b : Bool) {R : Fin (disjointScheme S).card → Label.{u}}
    (hR : R ∈ spanCatalogue (disjointScheme S) (dField S) T K B (j + 1)) {u : Fin M.sch.card}
    (hu : M.sch.toCellScheme.gradedIndex u = ((univ : Finset (Fin (n + n))), j + 1))
    (hrow : ∀ z, M.sch.rows.rowBelow u hu z = Γ R z.1) :
    M.sch.rows.CappedLiftAtShort (X := (side n b, j + 1))
      (Y := ((univ : Finset (Fin (n + n))), j + 1)) ⟨subset_univ _, le_rfl⟩
      (M.sch.rows.rowBelow u hu) := by
  intro h hh hs hb f hf _ hfS
  have hwf := hS.isWellFormed
  have hn : 0 < n := by omega
  obtain ⟨-, hRl, hRv, hRc, hRA⟩ := (mem_spanCatalogue ..).mp hR
  have hpre := hE.isSourcePrefix (X := (side n b, j + 1)) (side_ne_univ hn b)
  have hs' : (disjointScheme S).rows.IsLawfulBelow (side n b, j + 1)
      (f ∘ hpre.belowEquiv le_rfl) := by
    have := (hpre.isLawfulBelow_iff (R := M.sch.rows) (X := (side n b, j + 1)) le_rfl).mpr hf
    rwa [hE.comap_rows_attEmb] at this
  set V := CellScheme.Rows.extendBot (side n b, j + 1) (f ∘ hpre.belowEquiv le_rfl) with hVdef
  have hV : (disjointScheme S).rows.IsLawfulBelow (side n b, j + 1) fun d ↦ V d :=
    CellScheme.Rows.isLawfulBelow_extendBot.mpr hs'
  have hVR (t : (disjointScheme S).toCellScheme.below (side n b, j + 1)) :
      min (V t) h = min (R t) h := by
    rw [hVdef, CellScheme.Rows.extendBot_of_mem _ t.2]
    change min (f (hpre.belowEquiv le_rfl t)) h = _
    rw [hfS, hrow]
    exact congrArg (min · h) (hΓa R hR t.1)
  have hmem (d : S.toCellScheme.below ((univ : Finset (Fin n)), j + 1)) :
      sideCopy S b d.1 ∈ (disjointScheme S).toCellScheme.below (side n b, j + 1) :=
    image_sideCopy_below hwf b (j + 1) ▸ ⟨d.1, d.2, rfl⟩
  -- the one-sided state lift on the scheme
  have hXS : ((univ : Finset (Fin n)), j + 1) ∈ S.toCellScheme.gradedFaces :=
    ⟨hwf.univ_mem_faces, Nat.succ_pos j, by rw [card_univ, Fintype.card_fin]; exact hj⟩
  have hPl : IsStateLawfulAt S (j + 1) (R ∘ dField S) := fun b' ↦
    (isLawfulBelow_side_iff hwf b' (j + 1) R).mpr
      (hRl.mono (X := (side n b', j + 1)) ⟨subset_univ _, le_rfl⟩)
  obtain ⟨P', hP'l, hP'v, hP'A, hP'r, hP'c⟩ := oneSidedStateLift S hS T K (j + 1) hTK b _ hXS
    le_rfl h (R ∘ dField S) (fun i ↦ V (sideCopy S b i.1)) hh hPl (fun _ ↦ hRv _) hRA
    ((isLawfulBelow_side_iff hwf b (j + 1) V).mpr hV) fun d ↦ (hVR ⟨_, hmem d⟩).symm
  -- the state of the attachment
  set W : Fin (disjointScheme S).card → Label.{u} := fun z ↦ P' (finSumFinEquiv.symm z) with hWdef
  have hWs (b' : Bool) (d : Fin S.card) : W (sideCopy S b' d) = P' (sideField b' d) := by
    cases b'
    · exact congrArg P' (finSumFinEquiv_symm_apply_castAdd d)
    · exact congrArg P' (finSumFinEquiv_symm_apply_natAdd d)
  have hWφ : W ∘ dField S = P' := funext fun x ↦ by
    cases x with
    | inl d => exact hWs false d
    | inr d => exact hWs true d
  have hWside (b' : Bool) :
      (disjointScheme S).rows.IsLawfulBelow (side n b', j + 1) fun z ↦ W z := by
    refine (isLawfulBelow_side_iff hwf b' (j + 1) W).mp ?_
    have e : (fun i : S.toCellScheme.below ((univ : Finset (Fin n)), j + 1) ↦
        W (sideCopy S b' i.1)) = fun i ↦ P' (sideField b' i.1) := funext fun i ↦ hWs b' i.1
    rw [e]
    exact hP'l b'
  have hWadm : SpanAdm (disjointScheme S) (dField S) T K (j + 1) W := by
    refine ⟨(hWside b).glue (hWside (!b)) fun d hd ↦
      (scope_subset_side d b).imp (fun h ↦ ⟨h, hd.2⟩) fun h ↦ ⟨h, hd.2⟩, fun e ↦ ?_, ?_⟩
    · obtain ⟨b', d, rfl⟩ := exists_sideCopy e
      rw [hWs]
      exact hP'v _
    · rw [hWφ]
      exact hP'A
  have hWR (e : Fin (disjointScheme S).card) : min (W e) h = min (R e) h := by
    obtain ⟨b', d, rfl⟩ := exists_sideCopy e
    rw [hWs]
    exact hP'c _
  -- the decoded row
  have hPC := code_mem_of_spanAdm (Nat.succ_pos j) hB hWadm
  have hPR : ∀ d, min (orbitCode (j + 1) W d) h = min (R d) h := min_orbitCode_eq hh hs hRc hWR
  have hPW : ∀ d, min (orbitCode (j + 1) W d) h = min (W d) h :=
    fun d ↦ (hPR d).trans (hWR d).symm
  refine ⟨fun z ↦ orbitDecoder (j + 1) W h (Γ (orbitCode (j + 1) W) z.1),
    (hΓl _ hPC).map_of_apply_eq_bot (fun z ↦ z.2.2) (isWitness_orbitDecoder hh hb.ne')
      (fun _ ↦ eq_bot_of_orbitDecoder_eq_bot hb.ne'), fun e ↦ ?_, fun d ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := (hpre.belowEquiv (le_rfl : ((side n b, j + 1) : Finset (Fin (n + n)) × ℕ) ≤
      (side n b, j + 1))).surjective e
    change orbitDecoder (j + 1) W h (Γ (orbitCode (j + 1) W) (M.attEmb t.1)) =
      f (hpre.belowEquiv le_rfl t)
    rw [hΓa _ hPC, orbitDecoder_orbitCode hPW]
    obtain ⟨i, hi, hit⟩ : t.1 ∈ sideCopy S b '' S.toCellScheme.below
        ((univ : Finset (Fin n)), j + 1) := (image_sideCopy_below hwf b (j + 1)).symm ▸ t.2
    rw [← hit, hWs, hP'r ⟨i, hi⟩]
    change V (sideCopy S b i) = _
    rw [hit, hVdef, CellScheme.Rows.extendBot_of_mem _ t.2]
    rfl
  · rw [hrow]
    exact (min_orbitDecoder_eq_of_isReadableAt hh hPW (hΓr _ hPC d.1)).trans
      (hΓc _ hPC R hR h hh hs hPR d.1)

/-- **The owner-capped lifts from a side at every cap**, on a good embedded level at the grade
`j + 1` whose cells at `(univ, j + 1)` read `Γ` at states of the catalogue: at the cap `⊥` by
`ProcessRank.DisjointAtt.hasOwnerCappedLifts_bot`; at a positive cap by
`CellScheme.Rows.hasOwnerCappedLifts_of_rows_short`, the rows being lawful, short and not `⊤`
(in the code grid), and lifting at the short caps
(`ProcessRank.DisjointAtt.cappedLiftAtShort_of_rowState`).  Some cell lies at `(univ, j + 1)`. -/
theorem hasOwnerCappedLifts_of_rowState (hS : S.IsLegal)
    (hTK : ∀ d ∈ T, S.toCellScheme.grade d ≤ K) (hB : 2 * (disjointScheme S).card ≤ B)
    (hj : j + 1 ≤ n) (hM : M.Good (dField S) T K B) (hE : M.Embedded)
    (hΓl : ∀ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B (j + 1),
      M.sch.rows.IsLawfulBelow ((univ : Finset (Fin (n + n))), j + 1) fun z ↦ Γ R z)
    (hΓa : ∀ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B (j + 1), ∀ e,
      Γ R (M.attEmb e) = R e)
    (hΓr : ∀ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B (j + 1), ∀ z,
      IsReadableAt (j + 1) R (Γ R z))
    (hΓc : ∀ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B (j + 1),
      ∀ R' ∈ spanCatalogue (disjointScheme S) (dField S) T K B (j + 1), ∀ h : Label.{u},
      IsSelfVisible (j + 1) h → IsShort (j + 1) h → (∀ d, min (R d) h = min (R' d) h) →
        ∀ z, min (Γ R z) h = min (Γ R' z) h)
    (hΓg : ∀ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B (j + 1), ∀ z,
      Γ R z ∈ codeGrid (j + 1) B)
    (hrows : ∀ u (hu : M.sch.toCellScheme.gradedIndex u = ((univ : Finset (Fin (n + n))), j + 1)),
      ∃ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B (j + 1),
        ∀ z, M.sch.rows.rowBelow u hu z = Γ R z.1)
    (hY : ∃ t, M.sch.toCellScheme.gradedIndex t = ((univ : Finset (Fin (n + n))), j + 1))
    (b : Bool) :
    ∀ c : Label.{u}, IsSelfVisible (j + 1) c →
      M.sch.rows.HasOwnerCappedLifts (subset_univ (side n b)) j c := by
  intro c hc
  rcases eq_bot_or_bot_lt c with rfl | hcb
  · exact hasOwnerCappedLifts_bot hS.isWellFormed (by omega) hM hE b
  refine CellScheme.Rows.hasOwnerCappedLifts_of_rows_short (subset_univ _) hcb hc hY
    fun u hu ↦ ?_
  obtain ⟨R, hR, hrow⟩ := hrows u hu
  refine ⟨hM.consistent u, fun d ↦ ?_, fun d ↦ ?_,
    cappedLiftAtShort_of_rowState Γ hS hTK hB hj hE hΓl hΓa hΓr hΓc b hR hu hrow⟩
  · rw [hrow]
    exact isShort_of_mem_codeGrid (hΓg R hR _)
  · rw [hrow]
    exact ne_top_of_mem_codeGrid' (hΓg R hR _)

end RowState

/-! ### The two kinds of levels -/

section Levels

variable {hD2 : ∀ d, ¬ ((univ : Finset (Fin (n + n))), 2) ≤
    (disjointScheme S).toCellScheme.gradedIndex d}
  {C : Finset (Fin (disjointScheme S).card → Label.{u})} {sel : C → Q}

/-- **The rows of the grade-two controllers are readable** for their state, canonical at the grade
two: on the attachment they read the state, on the ladder points `⊥`, `1` or a value of the state,
and at the controllers a point of the grid. -/
theorem isReadableAt_controllerRow {R : Fin (disjointScheme S).card → Label.{u}} (hR : R ∈ C)
    (hRc : orbitCode 2 R = R)
    (z : Fin ((disjointScheme S).card + Scheme.ladderCard (disjointScheme S) Q H + C.card)) :
    IsReadableAt 2 R (controllerRow H prof B C sel R z) := by
  rw [controllerRow_of_mem hR]
  induction z using Fin.addCases with
  | left t =>
    rw [controllerPhi_castAdd]
    unfold profileRow
    induction t using Fin.addCases with
    | left e => rw [Fin.append_left]; exact isReadableAt_apply R e
    | right i =>
      rw [Fin.append_right]
      rcases posTable_eq (Z := R) (Scheme.baseIndex H prof (sel ⟨R, hR⟩) (Fin.natAdd _ i))
        with h | h | ⟨e, h⟩ <;> rw [h]
      · exact .inl rfl
      · refine .inr (.inr (by_cases (fun hkey ↦ .inl ?_) fun hkey ↦ .inr hkey))
        obtain ⟨e, he0, hek⟩ := hkey
        have h1 : visibilityReplace 2 2 (1 : Label.{u}) = gridPoint 2 0 :=
          visibilityReplace_one_eq_gridPoint le_rfl
        exact (isOrbitKey_congr hek).mp (isOrbitKey_of_natural' hRc he0 (hek.trans h1))
      · exact isReadableAt_apply R e
  | right i =>
    rw [controllerPhi_natAdd]
    exact .inr (.inl (isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1))

/-- **The owner-capped lifts from a side on the initial level**, at every cap self-visible at the
grade two: the cells at `(univ, 2)` are the grade-two controllers, reading the rows
`ProcessRank.controllerRow` at the states of the catalogue at the grade two. -/
theorem initLvl_hown (hS : S.IsLegal) (hTK : ∀ d ∈ T, S.toCellScheme.grade d ≤ K)
    (hB : 2 * (disjointScheme S).card ≤ B) (hn : 2 ≤ n) (hH : 0 < H)
    (hprof : ∀ a d, prof a d ≤ H)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d)
    (hL : (initLvl H prof hD hD2 B C sel).Good (dField S) T K B) (b : Bool) :
    ∀ c : Label.{u}, IsSelfVisible 2 c →
      (initLvl H prof hD hD2 B C sel).sch.rows.HasOwnerCappedLifts (subset_univ (side n b)) 1 c :=
  have hCs : C ⊆ spanCatalogue (disjointScheme S) (dField S) T K B 2 := fun R hR ↦ (hC R).mp hR
  hasOwnerCappedLifts_of_rowState (j := 1) (M := initLvl H prof hD hD2 B C sel)
    (controllerRow H prof B C sel) hS hTK hB hn hL initLvl_embedded
    (fun R hR ↦ by
      rw [controllerRow_of_mem ((hC R).mpr hR)]
      exact isLawfulBelow_controllerPhi (hS := hD) (hS2 := hD2) (isWellFormed hS.isWellFormed)
        hH hprof hCs hsel ⟨R, _⟩)
    (fun R hR e ↦ by
      change controllerRow H prof B C sel R (Fin.castAdd _ (Fin.castAdd _ e)) = R e
      rw [controllerRow_of_mem ((hC R).mpr hR), controllerPhi_castAdd]
      unfold profileRow
      rw [Fin.append_left])
    (fun R hR z ↦
      isReadableAt_controllerRow ((hC R).mpr hR) ((mem_spanCatalogue ..).mp hR).2.2.2.1 z)
    (fun R hR R' hR' _ hv hs ha z ↦
      min_controllerRow_eq hprof hCs hsel ((hC R).mpr hR) ((hC R').mpr hR') hv hs ha z)
    (fun R hR z ↦ controllerRow_mem_codeGrid hCs ((hC R).mpr hR) z)
    (fun u hu ↦ by
      induction u using Fin.addCases with
      | left z =>
        exact absurd ((Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ z).symm.trans hu).ge
          (ladderBase_not_le hD2 z)
      | right i =>
        exact ⟨(C.equivFin.symm i).1, (hC _).mp (C.equivFin.symm i).2, fun z ↦
          (Scheme.appendFullCells_row_natAdd (S := Scheme.ladderBase H prof hD) (k := 2)
            (M := C.card) (r := fun i ↦ controllerPhi H prof B C sel (C.equivFin.symm i))
            (h := ladderBase_not_le hD2) i _).trans
              (by rw [controllerRow_of_mem (C.equivFin.symm i).2])⟩)
    ⟨Fin.natAdd _ (C.equivFin ⟨_, (hC _).mpr (code_mem_of_spanAdm (by decide) hB
      (spanAdm_bot (S := S) (T := T) (K := K) 2))⟩),
      Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ _⟩ b

/-- **The owner-capped lifts from a side on a next level**, at every cap self-visible at its grade
`j + 1`: the cells at `(univ, j + 1)` are the new controllers, reading the row labelling
`ProcessRank.SpanLvl.Φ` of the level below at the states of the catalogue, readable by the
readability of that level. -/
theorem next_hown (hS : S.IsLegal) (hTK : ∀ d ∈ T, S.toCellScheme.grade d ≤ K)
    (hB : 2 * (disjointScheme S).card ≤ B) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 ≤ n)
    {N : SpanLvl (disjointScheme S) H prof hD j} (hN : N.Good (dField S) T K B)
    (hNr : N.Readable (dField S) T K B) (hNE : N.Embedded)
    {C' : Finset (Fin (disjointScheme S).card → Label.{u})}
    (hC' : ∀ R, R ∈ C' ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B (j + 1))
    (b : Bool) :
    ∀ c : Label.{u}, IsSelfVisible (j + 1) c →
      (N.next B C').sch.rows.HasOwnerCappedLifts (subset_univ (side n b)) j c :=
  hasOwnerCappedLifts_of_rowState (M := N.next B C') (N.Φ B C') hS hTK hB hj
    (hN.next hB (by omega) hC') (hNE.next hj1 B C')
    (fun R hR ↦ hN.isLawfulBelow_Φ (fun R hR ↦ (hC' R).mp hR) ((hC' R).mpr hR))
    (fun R hR e ↦ by
      change N.Φ B C' R (Fin.castAdd _ (N.attEmb e)) = R e
      rw [SpanLvl.Φ_castAdd]
      exact hN.literal R ((spanAdm_of_mem hR).mono (Nat.le_succ j)) e)
    (fun R hR z ↦ by
      obtain ⟨hRB, -, -, hRc, -⟩ := (mem_spanCatalogue ..).mp hR
      induction z using Fin.addCases with
      | left z =>
        rw [SpanLvl.Φ_castAdd]
        exact hNr R ((spanAdm_of_mem hR).mono (Nat.le_succ j)) hRc hRB z
      | right i =>
        rw [SpanLvl.Φ_natAdd]
        exact .inr (.inl (isSelfVisible_of_mem_grid
          (agreementHeight_spec (bot_mem_grid _ _) _ _).1)))
    (fun R hR R' hR' h hv hs ha z ↦ by
      have hRB := ((mem_spanCatalogue ..).mp hR).1
      have hR'B := ((mem_spanCatalogue ..).mp hR').1
      induction z using Fin.addCases with
      | left z =>
        rw [SpanLvl.Φ_castAdd, SpanLvl.Φ_castAdd]
        exact hN.capAgree R R' ((spanAdm_of_mem hR).mono (Nat.le_succ j))
          ((spanAdm_of_mem hR').mono (Nat.le_succ j)) hRB h hv hs ha z
      | right i =>
        rw [SpanLvl.Φ_natAdd, SpanLvl.Φ_natAdd]
        exact min_agreementHeight_eq_of_isShort hv hs (fun e ↦ ⟨hRB e, hR'B e⟩) ha _)
    (fun R hR z ↦ hN.Φ_mem_codeGrid C' hR z)
    (fun u hu ↦ by
      induction u using Fin.addCases with
      | left z =>
        exact absurd ((Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ z).symm.trans hu).ge
          (N.not_le z)
      | right i =>
        exact ⟨(C'.equivFin.symm i).1, (hC' _).mp (C'.equivFin.symm i).2, fun z ↦
          Scheme.appendFullCells_row_natAdd (S := N.sch) (k := j + 1) (M := C'.card)
            (r := fun i ↦ N.Φ B C' (C'.equivFin.symm i).1) (h := N.not_le) i _⟩)
    ⟨Fin.natAdd _ (C'.equivFin ⟨_, (hC' _).mpr (code_mem_of_spanAdm (by omega) hB
      (spanAdm_bot (S := S) (T := T) (K := K) (j + 1)))⟩),
      Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ _⟩ b

end Levels

end VaughtConjecture.ProcessRank.DisjointAtt
