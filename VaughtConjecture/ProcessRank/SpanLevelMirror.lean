/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanLevelStructure

/-!
# The controllers of the tower and the lift from a mixed face of its mirror

Process rank `ω₁`, toward the span of mutual forcing: the facts about the controllers of the tower
of levels from the initial level (`ProcessRank.initTower`) asked by the lift from a mixed face of a
mirrored scheme (`ProcessRank.MirrorAttachment.cappedLift_mirror_mixed`), at every level and every
grade of the attachment.

* **The member reading of the sections** (`ProcessRank.initTower_σ_readMember`): at a state
  admissible at the grade of the level, the section reads the ladder points and the attachment
  through one member and one monotone table with `⊥` at `0`; no value other than `⊥` is asked of
  the state.  The table is propagated through the successive upper decoders.
* **The member reading of the controllers** (`ProcessRank.initTower_hreadMember`), the controllers
  at every grade (`ProcessRank.initTower_hexist`, from a state admissible at the grade of the
  level).
* **Shadows** (`ProcessRank.initTower_σ_shadow`, `ProcessRank.initTower_hshadow`) at every pair of
  grades, through the shadow point of the state of the lower controller and the capped agreement
  of the sections at the agreement height.
* **Twins** (`ProcessRank.initTower_σ_twin`, `ProcessRank.initTower_htwinAbove`) at every attachment
  grade: the controller of the orbit code at the top grade, decoded below; the codes lie in the code
  grid, so the block bound is asked only at least twice the number of cells.
* **The lift** (`ProcessRank.initTower_cappedLift_mirror_mixed`): the levels of the tower meet the
  hypotheses of `ProcessRank.MirrorAttachment.cappedLift_mirror_mixed` other than the geometry of
  the attachment and the mixed faces and the placement of the copies.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Label Finset Scheme

variable {n : ℕ} {Q : Type} [Fintype Q] {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ}
  {hS : S.NoFullOne} {hS2 : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}
  {B : ℕ} {C : Finset (Fin S.card → Label.{u})} {sel : C → Q}
  {Cs : ℕ → Finset (Fin S.card → Label.{u})}

set_option quotPrecheck false in
/-- The index of a ladder point for a member. -/
local notation "idx" => ladderIndex H prof Prod.fst (ladderCeil prof)

/-! ### The next level: rows and graded indices -/

namespace SpanLvl

variable {j : ℕ}

/-- **A new controller reads an old cell of grade at most its own through the section at its
state.** -/
theorem nextSch_rowAt_natAdd_castAdd (N : SpanLvl S H prof hS j) (B : ℕ)
    (C : Finset (Fin S.card → Label.{u})) (i : Fin C.card) (t : Fin N.sch.card)
    (ht : N.sch.toCellScheme.grade t ≤ j + 1) :
    (N.nextSch B C).rowAt (Fin.natAdd _ i) (Fin.castAdd _ t) = N.σ (C.equivFin.symm i).1 t := by
  have hm : Fin.castAdd C.card t ∈ (N.nextSch B C).toCellScheme.below
      ((N.nextSch B C).toCellScheme.gradedIndex (Fin.natAdd _ i)) := by
    rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_natAdd,
      Scheme.appendFullCellsScheme_gradedIndex_castAdd]
    exact ⟨subset_univ _, ht⟩
  rw [Scheme.rowAt_of_mem hm, Scheme.appendFullCells_row_natAdd]
  exact Φ_castAdd N C _ t

/-- **A new controller reads another as the agreement height of their states.** -/
theorem nextSch_rowAt_natAdd_natAdd (N : SpanLvl S H prof hS j) (B : ℕ)
    (C : Finset (Fin S.card → Label.{u})) (i i' : Fin C.card) :
    (N.nextSch B C).rowAt (Fin.natAdd _ i) (Fin.natAdd _ i') =
      agreementHeight (grid (j + 1) B) (C.equivFin.symm i).1 (C.equivFin.symm i').1 := by
  have hm : Fin.natAdd N.sch.card i' ∈ (N.nextSch B C).toCellScheme.below
      ((N.nextSch B C).toCellScheme.gradedIndex (Fin.natAdd _ i)) := by
    rw [CellScheme.mem_below, Scheme.appendFullCellsScheme_gradedIndex_natAdd,
      Scheme.appendFullCellsScheme_gradedIndex_natAdd]
  rw [Scheme.rowAt_of_mem hm, Scheme.appendFullCells_row_natAdd]
  exact Φ_natAdd N C _ i'

end SpanLvl

/-! ### The tower from the initial level -/

variable (H prof hS hS2 B C sel Cs) in
/-- **The tower from the initial level**: the level at the grade `k + 2`. -/
noncomputable abbrev initTower (k : ℕ) : SpanLvl S H prof hS (k + 2) :=
  spanTower (initLvl H prof hS hS2 B C sel) B Cs k

theorem initTower_succ (k : ℕ) :
    initTower H prof hS hS2 B C sel Cs (k + 1) =
      (initTower H prof hS hS2 B C sel Cs k).next B (Cs (k + 3)) := rfl

/-- The section of the next level at an old cell: the upper decoder of the state at the section
of its orbit code. -/
theorem initTower_σ_castAdd (k : ℕ) (P : Fin S.card → Label.{u})
    (z : Fin (initTower H prof hS hS2 B C sel Cs k).sch.card) :
    (initTower H prof hS hS2 B C sel Cs (k + 1)).σ P (Fin.castAdd (Cs (k + 3)).card z) =
      upperDecoderAt (k + 3) (k + 4) B P
        ((initTower H prof hS hS2 B C sel Cs k).σ (orbitCode (k + 3) P) z) := by
  change upperDecoderAt (k + 2 + 1) (k + 2 + 1 + 1) B P
    ((initTower H prof hS hS2 B C sel Cs k).Φ B (Cs (k + 3)) (orbitCode (k + 2 + 1) P)
      (Fin.castAdd _ z)) = _
  rw [SpanLvl.Φ_castAdd]

/-- The section of the next level at a new cell: the upper decoder of the state at the agreement
height of its orbit code with the state of the cell. -/
theorem initTower_σ_natAdd (k : ℕ) (P : Fin S.card → Label.{u}) (i : Fin (Cs (k + 3)).card) :
    (initTower H prof hS hS2 B C sel Cs (k + 1)).σ P
        (Fin.natAdd (initTower H prof hS hS2 B C sel Cs k).sch.card i) =
      upperDecoderAt (k + 3) (k + 4) B P (agreementHeight (grid (k + 3) B) (orbitCode (k + 3) P)
        ((Cs (k + 3)).equivFin.symm i).1) := by
  change upperDecoderAt (k + 2 + 1) (k + 2 + 1 + 1) B P
    ((initTower H prof hS hS2 B C sel Cs k).Φ B (Cs (k + 3)) (orbitCode (k + 2 + 1) P)
      (Fin.natAdd _ i)) = _
  rw [SpanLvl.Φ_natAdd]

/-- **The sections read the attachment literally** at a state admissible at the grade of the
level. -/
theorem initTower_σ_attEmb (hB : 2 * S.card ≤ B) {ι : Type*} {φ : ι ⊕ ι → Fin S.card}
    {T : Set ι} {K : ℕ} (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B 2) :
    ∀ (k : ℕ) (P : Fin S.card → Label.{u}), SpanAdm S φ T K (k + 2) P → ∀ e,
      (initTower H prof hS hS2 B C sel Cs k).σ P
        ((initTower H prof hS hS2 B C sel Cs k).attEmb e) = P e
  | 0, P, hP, e => gradeThreeSection_att ((hC _).mpr (code_mem_of_spanAdm (by decide) hB hP)) e
  | k + 1, P, hP, e => by
    have hc := (spanAdm_of_mem (code_mem_of_spanAdm (by omega) hB hP)).mono (Nat.le_succ _)
    change (initTower H prof hS hS2 B C sel Cs (k + 1)).σ P
      (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).attEmb e)) = P e
    rw [initTower_σ_castAdd, initTower_σ_attEmb hB hC k _ hc e]
    exact upperDecoderAt_orbitCode e

/-- **The member reading of the sections**: at a state admissible at the grade `k + 2` of the
level, the section reads the ladder points through one member, whose profile is the rank vector of
the state, and one monotone table with `⊥` at `0`, and the table reads the state at the ranks of the
member.  No value other than `⊥` is asked of the state: the table is the positive table of the
grade-two code, carried through the successive upper decoders. -/
theorem initTower_σ_readMember (hB : 2 * S.card ≤ B) {ι : Type*} {φ : ι ⊕ ι → Fin S.card}
    {T : Set ι} {K : ℕ} (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d) :
    ∀ (k : ℕ) (P : Fin S.card → Label.{u}), SpanAdm S φ T K (k + 2) P →
      ∃ (b : Q) (Ψ : ℕ → Label.{u}), (∀ e, prof b e = rankVector P e) ∧ Monotone Ψ ∧
        Ψ 0 = ⊥ ∧ (∀ v, (initTower H prof hS hS2 B C sel Cs k).σ P
          ((initTower H prof hS hS2 B C sel Cs k).lad v) = Ψ (idx b v)) ∧
        ∀ e, P e = Ψ (prof b e)
  | 0, P, hP => by
    have hc : orbitCode 2 P ∈ C := (hC _).mpr (code_mem_of_spanAdm (by decide) hB hP)
    have hv := (spanAdm_of_mem ((hC _).mp hc)).2.1
    have hW := isWitness_upperDecoderAt (w := P) (B := B) (k := 2) (K := 3) (by decide)
    refine ⟨sel ⟨_, hc⟩, fun i ↦ upperDecoderAt 2 3 B P (posTable (orbitCode 2 P) i),
      fun e ↦ (hsel _ e).trans (rankVector_orbitCode e), hW.monotone.comp monotone_posTable,
      by simp only [posTable_zero, upperDecoderAt_bot], fun v ↦ ?_, fun e ↦ ?_⟩
    · change upperDecoderAt 2 (2 + 1) B P (controllerRow H prof B C sel (orbitCode 2 P)
        (Fin.castAdd _ (Fin.natAdd _ (ladderEquiv S Q H v)))) = _
      rw [controllerRow_of_mem hc, controllerPhi_castAdd]
      unfold profileRow
      rw [Fin.append_right, baseIndex_natAdd, Equiv.symm_apply_apply]
    · dsimp only
      rw [hsel]
      dsimp only
      rw [posTable_rankVector hv, upperDecoderAt_orbitCode]
  | k + 1, P, hP => by
    have hc := (spanAdm_of_mem (code_mem_of_spanAdm (by omega) hB hP)).mono (Nat.le_succ _)
    obtain ⟨b, Ψ, hb, hΨ, hΨ0, hl, ha⟩ := initTower_σ_readMember hB hC hsel k _ hc
    have hW := isWitness_upperDecoderAt (w := P) (B := B) (k := k + 3) (K := k + 4) (by omega)
    refine ⟨b, fun i ↦ upperDecoderAt (k + 3) (k + 4) B P (Ψ i),
      fun e ↦ (hb e).trans (rankVector_orbitCode e), hW.monotone.comp hΨ,
      by simp only [hΨ0, upperDecoderAt_bot], fun v ↦ ?_, fun e ↦ ?_⟩
    · change (initTower H prof hS hS2 B C sel Cs (k + 1)).σ P
        (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).lad v)) = _
      rw [initTower_σ_castAdd, hl]
    · dsimp only
      rw [← ha e, upperDecoderAt_orbitCode]

/-! ### The cells of full scope of the levels -/

/-- **The cells of full scope at a grade at least two of the initial level** are its controllers,
at the grade two. -/
theorem initTower_zero_cell (f : Fin (initTower H prof hS hS2 B C sel Cs 0).sch.card) {K : ℕ}
    (hf : (initTower H prof hS hS2 B C sel Cs 0).sch.toCellScheme.gradedIndex f =
      ((univ : Finset (Fin n)), K)) (hK : 2 ≤ K) :
    K = 2 ∧ ∃ i : Fin C.card, f = Fin.natAdd _ i := by
  change Fin ((Scheme.ladderBase H prof hS).card + C.card) at f
  induction f using Fin.addCases with
  | left z =>
    exfalso
    have hg : (controllerAppend H prof hS hS2 B C sel).toCellScheme.gradedIndex
        (Fin.castAdd _ z) = (Scheme.ladderBase H prof hS).toCellScheme.gradedIndex z :=
      Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ z
    have hz := hg.symm.trans hf
    induction z using Fin.addCases with
    | left e =>
      have he : S.toCellScheme.gradedIndex e = ((univ : Finset (Fin n)), K) :=
        (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e).symm.trans hz
      exact hS e (he ▸ ⟨subset_rfl, by omega⟩)
    | right j =>
      have h1 := congrArg Prod.snd
        ((Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ j).symm.trans hz)
      simp only at h1
      omega
  | right i =>
    have h2 := congrArg Prod.snd
      ((Scheme.appendFullCellsScheme_gradedIndex_natAdd (Scheme.ladderBase H prof hS) 2 C.card
        i).symm.trans hf)
    simp only at h2
    exact ⟨h2.symm, i, rfl⟩

/-- The graded index of an old cell of the next level of the tower. -/
theorem initTower_gradedIndex_castAdd (k : ℕ)
    (z : Fin (initTower H prof hS hS2 B C sel Cs k).sch.card) :
    (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.toCellScheme.gradedIndex
      (Fin.castAdd (Cs (k + 3)).card z) =
      (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.gradedIndex z :=
  Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ z

/-- The graded index of a new cell of the next level of the tower. -/
theorem initTower_gradedIndex_natAdd (k : ℕ) (i : Fin (Cs (k + 3)).card) :
    (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.toCellScheme.gradedIndex
      (Fin.natAdd (initTower H prof hS hS2 B C sel Cs k).sch.card i) =
      ((univ : Finset (Fin n)), k + 3) :=
  Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i

/-- Old cells of the next level of the tower read old cells as in the level. -/
theorem initTower_rowAt_castAdd (k : ℕ)
    (a t : Fin (initTower H prof hS hS2 B C sel Cs k).sch.card) :
    (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.castAdd (Cs (k + 3)).card a)
      (Fin.castAdd (Cs (k + 3)).card t) = (initTower H prof hS hS2 B C sel Cs k).sch.rowAt a t :=
  Scheme.rowAt_appendFullCells_castAdd (S := (initTower H prof hS hS2 B C sel Cs k).sch)
    (k := k + 2 + 1) (M' := (Cs (k + 3)).card)
    (r' := fun i ↦ (initTower H prof hS hS2 B C sel Cs k).Φ B (Cs (k + 3))
      ((Cs (k + 3)).equivFin.symm i).1) (h := (initTower H prof hS hS2 B C sel Cs k).not_le) a t

/-- The grade of a ladder point of a level of the tower. -/
theorem initTower_grade_lad (k : ℕ) (v : LadderPt S Q H) :
    (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.grade
      ((initTower H prof hS hS2 B C sel Cs k).lad v) = 1 :=
  congrArg Prod.snd ((spanTower_embedded initLvl_embedded B Cs k).gradedIndex_lad v)

/-- The grade of an attachment cell of a level of the tower. -/
theorem initTower_grade_attEmb (k : ℕ) (e : Fin S.card) :
    (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.grade
      ((initTower H prof hS hS2 B C sel Cs k).attEmb e) = S.toCellScheme.grade e :=
  congrArg Prod.snd ((spanTower_embedded initLvl_embedded B Cs k).gradedIndex_attEmb e)

/-! ### The member reading of the controllers -/

/-- **A controller reads the ladder and the attachment through one member** (`hreadMember` of
`ProcessRank.MirrorAttachment.cappedLift_mirror_mixed`): a cell of full scope at a grade `K ≥ 2`
of a level of the tower reads the ladder points through one member and one monotone table with
`⊥` at `0`, and the attachment cells of grade at most `K` through the same table at the ranks of
the member.  At the grade two it is the positive table of the state for its chosen member; above,
the member reading of the section of the level below at the state
(`ProcessRank.initTower_σ_readMember`), with no value other than `⊥` asked of the state. -/
theorem initTower_hreadMember (hB : 2 * S.card ≤ B) {ι : Type*} {φ : ι ⊕ ι → Fin S.card}
    {T : Set ι} {K : ℕ} (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue S φ T K B k) :
    ∀ (k : ℕ) (f : Fin (initTower H prof hS hS2 B C sel Cs k).sch.card) (G : ℕ),
      (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.gradedIndex f =
        ((univ : Finset (Fin n)), G) → 2 ≤ G →
      ∃ (b : Q) (Ψ : ℕ → Label.{u}), Monotone Ψ ∧ Ψ 0 = ⊥ ∧
        (∀ v, (initTower H prof hS hS2 B C sel Cs k).sch.rowAt f
          ((initTower H prof hS hS2 B C sel Cs k).lad v) = Ψ (idx b v)) ∧
        ∀ e, S.toCellScheme.grade e ≤ G → (initTower H prof hS hS2 B C sel Cs k).sch.rowAt f
          ((initTower H prof hS hS2 B C sel Cs k).attEmb e) = Ψ (prof b e)
  | 0, f, G, hf, hG => by
    obtain ⟨rfl, i, rfl⟩ := initTower_zero_cell f hf hG
    set R := C.equivFin.symm i with hR
    have hv := (spanAdm_of_mem ((hC _).mp R.2)).2.1
    refine ⟨sel R, posTable R.1, monotone_posTable, posTable_zero, fun v ↦ ?_, fun e he ↦ ?_⟩
    · change (controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i)
        (Fin.castAdd _ (Fin.natAdd _ (ladderEquiv S Q H v))) = _
      rw [controllerAppend_rowAt_natAdd_castAdd i _ (by
        rw [Scheme.appendFullCellsScheme_grade_natAdd]; decide)]
      unfold profileRow
      rw [Fin.append_right, baseIndex_natAdd, Equiv.symm_apply_apply]
    · change (controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i)
        (Fin.castAdd _ (Fin.castAdd _ e)) = _
      rw [controllerAppend_rowAt_natAdd_castAdd i _ (by
        rw [Scheme.appendFullCellsScheme_grade_castAdd]; exact he)]
      unfold profileRow
      rw [Fin.append_left, hsel, posTable_rankVector hv]
  | k + 1, f, G, hf, hG => by
    change Fin ((initTower H prof hS hS2 B C sel Cs k).sch.card + (Cs (k + 3)).card) at f
    induction f using Fin.addCases with
    | left f' =>
      obtain ⟨b, Ψ, hΨ, hΨ0, hl, ha⟩ := initTower_hreadMember hB hC hsel hCs k f' G
        ((initTower_gradedIndex_castAdd k f').symm.trans hf) hG
      refine ⟨b, Ψ, hΨ, hΨ0, fun v ↦ ?_, fun e he ↦ ?_⟩
      · exact (initTower_rowAt_castAdd k f' _).trans (hl v)
      · exact (initTower_rowAt_castAdd k f' _).trans (ha e he)
    | right i =>
      have hGk : G = k + 3 := by
        have := congrArg Prod.snd ((initTower_gradedIndex_natAdd k i).symm.trans hf)
        simp only at this
        omega
      subst hGk
      set R := ((Cs (k + 3)).equivFin.symm i).1 with hR
      have hRa : SpanAdm S φ T K (k + 2) R :=
        (spanAdm_of_mem ((hCs _ _).mp ((Cs (k + 3)).equivFin.symm i).2)).mono (Nat.le_succ _)
      obtain ⟨b, Ψ, -, hΨ, hΨ0, hl, ha⟩ := initTower_σ_readMember hB hC hsel k R hRa
      refine ⟨b, Ψ, hΨ, hΨ0, fun v ↦ ?_, fun e he ↦ ?_⟩
      · change ((initTower H prof hS hS2 B C sel Cs k).nextSch B (Cs (k + 3))).rowAt
          (Fin.natAdd _ i) (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).lad v)) = _
        rw [SpanLvl.nextSch_rowAt_natAdd_castAdd _ _ _ _ _ (by rw [initTower_grade_lad]; omega)]
        exact hl v
      · change ((initTower H prof hS hS2 B C sel Cs k).nextSch B (Cs (k + 3))).rowAt
          (Fin.natAdd _ i) (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).attEmb e)) = _
        rw [SpanLvl.nextSch_rowAt_natAdd_castAdd _ _ _ _ _
          (by rw [initTower_grade_attEmb]; exact he), ← hR, initTower_σ_attEmb hB hC k R hRa e]
        exact ha e

/-- **Controllers at every grade** (`hexist`): from a state admissible at the grade `k + 2` of a
level, its orbit codes give a controller at every grade from `2` to `k + 2`. -/
theorem initTower_hexist (hB : 2 * S.card ≤ B) {ι : Type*} {φ : ι ⊕ ι → Fin S.card}
    {T : Set ι} {K : ℕ} (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B 2)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue S φ T K B k) {W : Fin S.card → Label.{u}} :
    ∀ (k : ℕ), SpanAdm S φ T K (k + 2) W → ∀ m, 2 ≤ m → m ≤ k + 2 →
      ∃ f, (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.gradedIndex f =
        ((univ : Finset (Fin n)), m)
  | 0, hW, m, h2, hm => by
    obtain rfl : m = 2 := by omega
    have hc : orbitCode 2 W ∈ C := (hC _).mpr (code_mem_of_spanAdm (by decide) hB hW)
    exact ⟨Fin.natAdd _ (C.equivFin ⟨_, hc⟩),
      Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ _⟩
  | k + 1, hW, m, h2, hm => by
    rcases Nat.lt_or_ge m (k + 3) with hlt | hge
    · obtain ⟨f, hf⟩ := initTower_hexist hB hC hCs k (hW.mono (Nat.le_succ _)) m h2 (by omega)
      exact ⟨Fin.castAdd _ f, (initTower_gradedIndex_castAdd k f).trans hf⟩
    · obtain rfl : m = k + 3 := by omega
      have hc : orbitCode (k + 3) W ∈ Cs (k + 3) :=
        (hCs _ _).mpr (code_mem_of_spanAdm (by omega) hB hW)
      exact ⟨Fin.natAdd _ ((Cs (k + 3)).equivFin ⟨_, hc⟩), initTower_gradedIndex_natAdd k _⟩

/-! ### Readings of the grade-two row labelling -/

omit [Fintype Q] in
/-- **The positive table at a shadow**: for a member whose profile is the rank vector of a state,
the positive table of the state at the ladder index of the ladder point of the member over a cell
is the value of the state there. -/
theorem posTable_shadow (hprof : ∀ a d, prof a d ≤ H) {R : Fin S.card → Label.{u}} {b : Q}
    (hb : ∀ e, prof b e = rankVector R e) (hv : ∀ e, IsSelfVisible 1 (R e)) (e : Fin S.card) :
    posTable R (idx b ((b, Sum.inr e) : LadderPt S Q H)) = R e := by
  refine (congrArg (posTable R)
    (ladderIndex_parent (H := H) (prof := prof) (parent := Prod.fst) (ceil := ladderCeil prof)
      (ladderCeil_le hprof) ((b, Sum.inr e) : LadderPt S Q H))).trans ?_
  change posTable R (prof b e) = R e
  rw [hb]
  exact posTable_rankVector hv e

theorem controllerRow_lad (R : C) (v : LadderPt S Q H) :
    controllerRow H prof B C sel R.1 (Fin.castAdd _ (Fin.natAdd _ (ladderEquiv S Q H v))) =
      posTable R.1 (idx (sel R) v) := by
  rw [controllerRow_of_mem R.2, controllerPhi_castAdd]
  unfold profileRow
  rw [Fin.append_right, baseIndex_natAdd, Equiv.symm_apply_apply]

theorem controllerRow_natAdd {R : Fin S.card → Label.{u}} (hR : R ∈ C) (i : Fin C.card) :
    controllerRow H prof B C sel R (Fin.natAdd _ i) =
      agreementHeight (grid 2 B) R (C.equivFin.symm i).1 := by
  rw [controllerRow_of_mem hR, controllerPhi_natAdd]

/-- **The shadow point of the grade-two row labelling**: at the ladder point of the chosen member
over an attachment cell, the row labelling of a state reads the state there. -/
theorem controllerRow_shadow (hprof : ∀ a d, prof a d ≤ H)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d) (R : C)
    (hv : ∀ e, IsSelfVisible 1 (R.1 e)) (e : Fin S.card) :
    controllerRow H prof B C sel R.1
        (Fin.castAdd _ (Fin.natAdd _ (ladderEquiv S Q H (sel R, Sum.inr e)))) = R.1 e := by
  rw [controllerRow_lad R]
  exact posTable_shadow hprof (hsel R) hv e

/-- **The shadow point of the sections**: at a state admissible at the grade of the level, some
member reads every attachment cell at its ladder point over it as the state there. -/
theorem initTower_σ_shadowPt (hprof : ∀ a d, prof a d ≤ H) (hB : 2 * S.card ≤ B) {ι : Type*}
    {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K : ℕ}
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d) (k : ℕ)
    {P : Fin S.card → Label.{u}} (hP : SpanAdm S φ T K (k + 2) P) :
    ∃ b : Q, ∀ e, (initTower H prof hS hS2 B C sel Cs k).σ P
      ((initTower H prof hS hS2 B C sel Cs k).lad (b, Sum.inr e)) = P e := by
  obtain ⟨b, Ψ, -, -, -, hl, ha⟩ := initTower_σ_readMember (Cs := Cs) hB hC hsel k P hP
  refine ⟨b, fun e ↦ ?_⟩
  rw [hl]
  refine (congrArg Ψ
    (ladderIndex_parent (H := H) (prof := prof) (parent := Prod.fst) (ceil := ladderCeil prof)
      (ladderCeil_le hprof) ((b, Sum.inr e) : LadderPt S Q H))).trans ?_
  exact (ha e).symm

/-! ### Shadows -/

/-- **The shadow agreement of the sections** (with a lawful initial level): at a state admissible
at the grade `k + 2` of a level within the arity, for a cell `u` of full scope at a grade `g ≥ 2`
and an attachment cell `e` of grade at most `g`, some ladder point `v` is read by `u` as `e`, and
the section agrees at `v` and at `e` capped at its value at `u`. -/
theorem initTower_σ_shadow {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K : ℕ}
    (hL : (initLvl H prof hS hS2 B C sel).Good φ T K B) (hprof : ∀ a d, prof a d ≤ H)
    (hB : 2 * S.card ≤ B) (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue S φ T K B k) :
    ∀ (k : ℕ), k + 2 ≤ n → ∀ (P : Fin S.card → Label.{u}), SpanAdm S φ T K (k + 2) P →
      ∀ (u : Fin (initTower H prof hS hS2 B C sel Cs k).sch.card) (g : ℕ),
        (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.gradedIndex u =
          ((univ : Finset (Fin n)), g) → 2 ≤ g →
      ∀ e, S.toCellScheme.grade e ≤ g → ∃ v,
        (initTower H prof hS hS2 B C sel Cs k).sch.rowAt u
            ((initTower H prof hS hS2 B C sel Cs k).lad v) =
          (initTower H prof hS hS2 B C sel Cs k).sch.rowAt u
            ((initTower H prof hS hS2 B C sel Cs k).attEmb e) ∧
        min ((initTower H prof hS hS2 B C sel Cs k).σ P
            ((initTower H prof hS hS2 B C sel Cs k).lad v))
            ((initTower H prof hS hS2 B C sel Cs k).σ P u) =
          min (P e) ((initTower H prof hS hS2 B C sel Cs k).σ P u)
  | 0, _, P, hP, u, g, hu, hg, e, he => by
    obtain ⟨rfl, i, rfl⟩ := initTower_zero_cell u hu hg
    have hCs2 : C ⊆ spanCatalogue S φ T K B 2 := fun R hR ↦ (hC R).mp hR
    set R := C.equivFin.symm i with hR
    have hRv := (spanAdm_of_mem (hCs2 R.2)).2.1
    have hc : orbitCode 2 P ∈ C := (hC _).mpr (code_mem_of_spanAdm (by decide) hB hP)
    have hW := isWitness_upperDecoderAt (w := P) (B := B) (k := 2) (K := 3) (by decide)
    refine ⟨(sel R, Sum.inr e), ?_, ?_⟩
    · change (controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i)
        (Fin.castAdd _ (Fin.natAdd _ (ladderEquiv S Q H (sel R, Sum.inr e)))) =
        (controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i)
        (Fin.castAdd _ (Fin.castAdd _ e))
      rw [controllerAppend_rowAt_natAdd_castAdd i _ (by
        rw [Scheme.appendFullCellsScheme_grade_natAdd]; decide),
        controllerAppend_rowAt_natAdd_castAdd i _ (by
          rw [Scheme.appendFullCellsScheme_grade_castAdd]; exact he)]
      unfold profileRow
      rw [Fin.append_left, Fin.append_right, baseIndex_natAdd, Equiv.symm_apply_apply]
      exact posTable_shadow hprof (hsel R) hRv e
    · set κ := agreementHeight (grid 2 B) (orbitCode 2 P) R.1 with hκ
      have hspec := agreementHeight_spec (bot_mem_grid 2 B) (orbitCode 2 P) R.1
      change min (upperDecoderAt 2 (2 + 1) B P (controllerRow H prof B C sel (orbitCode 2 P)
          (Fin.castAdd _ (Fin.natAdd _ (ladderEquiv S Q H (sel R, Sum.inr e))))))
        (upperDecoderAt 2 (2 + 1) B P (controllerRow H prof B C sel (orbitCode 2 P)
          (Fin.natAdd _ i))) = min (P e) (upperDecoderAt 2 (2 + 1) B P
            (controllerRow H prof B C sel (orbitCode 2 P) (Fin.natAdd _ i)))
      rw [controllerRow_natAdd hc, ← hR, ← hκ, ← hW.monotone.map_min,
        min_controllerRow_eq hprof hCs2 hsel hc R.2 (isSelfVisible_of_mem_grid hspec.1)
          (Label.isShort_of_mem_grid hspec.1) hspec.2,
        controllerRow_shadow hprof hsel R hRv e, ← hspec.2 e, hW.monotone.map_min,
        upperDecoderAt_orbitCode]
  | k + 1, hk, P, hP, u, g, hu, hg, e, he => by
    have hP' := (spanAdm_of_mem (code_mem_of_spanAdm (by omega) hB hP)).mono (Nat.le_succ _)
    have hW := isWitness_upperDecoderAt (w := P) (B := B) (k := k + 3) (K := k + 4) (by omega)
    change Fin ((initTower H prof hS hS2 B C sel Cs k).sch.card + (Cs (k + 3)).card) at u
    induction u using Fin.addCases with
    | left u' =>
      obtain ⟨v, hrv, hmin⟩ := initTower_σ_shadow hL hprof hB hC hsel hCs k (by omega) _ hP' u' g
        ((initTower_gradedIndex_castAdd k u').symm.trans hu) hg e he
      refine ⟨v, ?_, ?_⟩
      · change (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.castAdd _ u')
          (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).lad v)) =
          (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.castAdd _ u')
          (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).attEmb e))
        rw [initTower_rowAt_castAdd, initTower_rowAt_castAdd]
        exact hrv
      · change min ((initTower H prof hS hS2 B C sel Cs (k + 1)).σ P
            (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).lad v)))
          ((initTower H prof hS hS2 B C sel Cs (k + 1)).σ P (Fin.castAdd _ u')) =
          min (P e) ((initTower H prof hS hS2 B C sel Cs (k + 1)).σ P (Fin.castAdd _ u'))
        rw [initTower_σ_castAdd, initTower_σ_castAdd, ← hW.monotone.map_min, hmin,
          hW.monotone.map_min, upperDecoderAt_orbitCode]
    | right i =>
      have hgk : g = k + 3 := by
        have := congrArg Prod.snd ((initTower_gradedIndex_natAdd k i).symm.trans hu)
        simp only at this
        omega
      subst hgk
      have hgood := spanTower_good hL hB hCs k (by omega)
      set R := ((Cs (k + 3)).equivFin.symm i).1 with hR
      have hRc : R ∈ spanCatalogue S φ T K B (k + 3) :=
        (hCs _ _).mp ((Cs (k + 3)).equivFin.symm i).2
      have hRa := (spanAdm_of_mem hRc).mono (Nat.le_succ (k + 2))
      obtain ⟨b, hb⟩ := initTower_σ_shadowPt (Cs := Cs) hprof hB hC hsel k hRa
      have hcB : 2 * Fintype.card (Fin S.card) ≤ B := by simpa using hB
      refine ⟨(b, Sum.inr e), ?_, ?_⟩
      · change ((initTower H prof hS hS2 B C sel Cs k).nextSch B (Cs (k + 3))).rowAt
          (Fin.natAdd _ i) (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).lad
            (b, Sum.inr e))) =
          ((initTower H prof hS hS2 B C sel Cs k).nextSch B (Cs (k + 3))).rowAt
          (Fin.natAdd _ i) (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).attEmb e))
        rw [SpanLvl.nextSch_rowAt_natAdd_castAdd _ _ _ _ _ (by rw [initTower_grade_lad]; omega),
          SpanLvl.nextSch_rowAt_natAdd_castAdd _ _ _ _ _
            (by rw [initTower_grade_attEmb]; exact he), ← hR, hb e,
          initTower_σ_attEmb hB hC k R hRa e]
      · set P' := orbitCode (k + 3) P with hP'def
        set κ := agreementHeight (grid (k + 3) B) P' R with hκ
        have hspec := agreementHeight_spec (bot_mem_grid (k + 3) B) P' R
        have hcap := hgood.capAgree P' R hP' hRa (fun d ↦ orbitMap_mem_codeGrid hcB _) κ
          (isSelfVisible_of_mem_grid hspec.1) (Label.isShort_of_mem_grid hspec.1) hspec.2
          ((initTower H prof hS hS2 B C sel Cs k).lad (b, Sum.inr e))
        change min ((initTower H prof hS hS2 B C sel Cs (k + 1)).σ P
            (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).lad (b, Sum.inr e))))
          ((initTower H prof hS hS2 B C sel Cs (k + 1)).σ P (Fin.natAdd _ i)) =
          min (P e) ((initTower H prof hS hS2 B C sel Cs (k + 1)).σ P (Fin.natAdd _ i))
        rw [initTower_σ_castAdd, initTower_σ_natAdd, ← hR, ← hP'def, ← hκ,
          ← hW.monotone.map_min, hcap, hb e, ← hspec.2 e, hW.monotone.map_min,
          upperDecoderAt_orbitCode]

/-- **The shadow agreement of the controllers** (`hshadow` of
`ProcessRank.MirrorAttachment.cappedLift_mirror_mixed`), at every pair of grades `2 ≤ g ≤ G`: for
controllers `f` at the grade `G` and `u` at the grade `g` and an attachment cell `e` of grade `g`,
some ladder point `v` is read by `u` as `e`, and `f` reads `v` and `e` alike capped at its reading
of `u`.  For `u` below `f`, the shadow agreement of the section of the level below at the state of
`f` (`ProcessRank.initTower_σ_shadow`); for `u` at the grade of `f`, the shadow point of the state
of `u` and the capped agreement of the sections at the agreement height. -/
theorem initTower_hshadow {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K : ℕ}
    (hL : (initLvl H prof hS hS2 B C sel).Good φ T K B) (hprof : ∀ a d, prof a d ≤ H)
    (hB : 2 * S.card ≤ B) (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue S φ T K B k) :
    ∀ (k : ℕ), k + 2 ≤ n → ∀ (f u : Fin (initTower H prof hS hS2 B C sel Cs k).sch.card) (G g : ℕ),
      (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.gradedIndex f =
        ((univ : Finset (Fin n)), G) →
      (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.gradedIndex u =
        ((univ : Finset (Fin n)), g) → 2 ≤ g → g ≤ G →
      ∀ e, S.toCellScheme.grade e = g → ∃ v,
        (initTower H prof hS hS2 B C sel Cs k).sch.rowAt u
            ((initTower H prof hS hS2 B C sel Cs k).lad v) =
          (initTower H prof hS hS2 B C sel Cs k).sch.rowAt u
            ((initTower H prof hS hS2 B C sel Cs k).attEmb e) ∧
        min ((initTower H prof hS hS2 B C sel Cs k).sch.rowAt f
            ((initTower H prof hS hS2 B C sel Cs k).lad v))
            ((initTower H prof hS hS2 B C sel Cs k).sch.rowAt f u) =
          min ((initTower H prof hS hS2 B C sel Cs k).sch.rowAt f
            ((initTower H prof hS hS2 B C sel Cs k).attEmb e))
            ((initTower H prof hS hS2 B C sel Cs k).sch.rowAt f u)
  | 0, _, f, u, G, g, hf, hu, hg, hgG, e, he => by
    obtain ⟨rfl, i', rfl⟩ := initTower_zero_cell u hu hg
    obtain ⟨rfl, i, rfl⟩ := initTower_zero_cell f hf (hg.trans hgG)
    have hCs2 : C ⊆ spanCatalogue S φ T K B 2 := fun R hR ↦ (hC R).mp hR
    set R := C.equivFin.symm i with hR
    set R' := C.equivFin.symm i' with hR'
    have hR'v := (spanAdm_of_mem (hCs2 R'.2)).2.1
    have hrow (i₀ : Fin C.card) (t : Fin (Scheme.ladderBase H prof hS).card)
        (ht : (Scheme.ladderBase H prof hS).toCellScheme.grade t ≤ 2) :
        (controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i₀) (Fin.castAdd _ t) =
          controllerRow H prof B C sel (C.equivFin.symm i₀).1 (Fin.castAdd _ t) := by
      rw [controllerAppend_rowAt_natAdd_castAdd i₀ _ ht, controllerRow_of_mem
        (C.equivFin.symm i₀).2, controllerPhi_castAdd]
    have hgl : (Scheme.ladderBase H prof hS).toCellScheme.grade
        (Fin.natAdd _ (ladderEquiv S Q H (sel R', Sum.inr e))) ≤ 2 := by
      rw [Scheme.appendFullCellsScheme_grade_natAdd]; decide
    have hge : (Scheme.ladderBase H prof hS).toCellScheme.grade (Fin.castAdd _ e) ≤ 2 := by
      rw [Scheme.appendFullCellsScheme_grade_castAdd, he]
    refine ⟨(sel R', Sum.inr e), ?_, ?_⟩
    · change (controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i')
        (Fin.castAdd _ (Fin.natAdd _ (ladderEquiv S Q H (sel R', Sum.inr e)))) =
        (controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i')
        (Fin.castAdd _ (Fin.castAdd _ e))
      rw [hrow i' _ hgl, hrow i' _ hge, ← hR', controllerRow_shadow hprof hsel R' hR'v e,
        controllerRow_of_mem R'.2, controllerPhi_castAdd]
      unfold profileRow
      rw [Fin.append_left]
    · change min ((controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i)
          (Fin.castAdd _ (Fin.natAdd _ (ladderEquiv S Q H (sel R', Sum.inr e)))))
          ((controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i) (Fin.natAdd _ i')) =
        min ((controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i)
          (Fin.castAdd _ (Fin.castAdd _ e)))
          ((controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i) (Fin.natAdd _ i'))
      rw [controllerAppend_rowAt_natAdd_natAdd i i', hrow i _ hgl, hrow i _ hge, ← hR, ← hR']
      have hspec := agreementHeight_spec (bot_mem_grid 2 B) R.1 R'.1
      rw [min_controllerRow_eq hprof hCs2 hsel R.2 R'.2 (isSelfVisible_of_mem_grid hspec.1)
        (Label.isShort_of_mem_grid hspec.1) hspec.2, controllerRow_shadow hprof hsel R' hR'v e,
        controllerRow_of_mem R.2, controllerPhi_castAdd]
      unfold profileRow
      rw [Fin.append_left, hspec.2 e]
  | k + 1, hk, f, u, G, g, hf, hu, hg, hgG, e, he => by
    have hgood := spanTower_good hL hB hCs k (by omega)
    have hcB : 2 * Fintype.card (Fin S.card) ≤ B := by simpa using hB
    change Fin ((initTower H prof hS hS2 B C sel Cs k).sch.card + (Cs (k + 3)).card) at f u
    induction f using Fin.addCases with
    | left f' =>
      have hf' := (initTower_gradedIndex_castAdd k f').symm.trans hf
      have hG : G ≤ k + 2 := by
        rcases (initTower H prof hS hS2 B C sel Cs k).inv f' with h | h
        · rw [show (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.grade f' = G from
            congrArg Prod.snd hf'] at h; exact h
        · exact absurd (congrArg Prod.fst hf') h
      induction u using Fin.addCases with
      | left u' =>
        obtain ⟨v, h1, h2⟩ := initTower_hshadow hL hprof hB hC hsel hCs k (by omega) f' u' G g hf'
          ((initTower_gradedIndex_castAdd k u').symm.trans hu) hg hgG e he
        refine ⟨v, ?_, ?_⟩
        · change (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.castAdd _ u')
            (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).lad v)) =
            (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.castAdd _ u')
            (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).attEmb e))
          rw [initTower_rowAt_castAdd, initTower_rowAt_castAdd]
          exact h1
        · change min ((initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.castAdd _ f')
              (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).lad v)))
              ((initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.castAdd _ f')
              (Fin.castAdd _ u')) =
            min ((initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.castAdd _ f')
              (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).attEmb e)))
              ((initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.castAdd _ f')
              (Fin.castAdd _ u'))
          rw [initTower_rowAt_castAdd, initTower_rowAt_castAdd, initTower_rowAt_castAdd]
          exact h2
      | right i' =>
        exfalso
        have := congrArg Prod.snd ((initTower_gradedIndex_natAdd k i').symm.trans hu)
        simp only at this
        omega
    | right i =>
      have hGk : G = k + 3 := by
        have := congrArg Prod.snd ((initTower_gradedIndex_natAdd k i).symm.trans hf)
        simp only at this
        omega
      subst hGk
      set R := ((Cs (k + 3)).equivFin.symm i).1 with hR
      have hRc : R ∈ spanCatalogue S φ T K B (k + 3) :=
        (hCs _ _).mp ((Cs (k + 3)).equivFin.symm i).2
      have hRa := (spanAdm_of_mem hRc).mono (Nat.le_succ (k + 2))
      have hrowf (t : Fin (initTower H prof hS hS2 B C sel Cs k).sch.card)
          (ht : (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.grade t ≤ k + 3) :
          (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
            (Fin.castAdd _ t) = (initTower H prof hS hS2 B C sel Cs k).σ R t :=
        SpanLvl.nextSch_rowAt_natAdd_castAdd _ _ _ _ _ ht
      have hgl (v : LadderPt S Q H) : (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.grade
          ((initTower H prof hS hS2 B C sel Cs k).lad v) ≤ k + 3 := by
        rw [initTower_grade_lad]; omega
      have hge : (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.grade
          ((initTower H prof hS hS2 B C sel Cs k).attEmb e) ≤ k + 3 := by
        rw [initTower_grade_attEmb, he]; exact hgG
      induction u using Fin.addCases with
      | left u' =>
        have hu' := (initTower_gradedIndex_castAdd k u').symm.trans hu
        have hgu : (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.grade u' ≤ k + 3 := by
          rw [show (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.grade u' = g from
            congrArg Prod.snd hu']; exact hgG
        obtain ⟨v, h1, h2⟩ := initTower_σ_shadow hL hprof hB hC hsel hCs k (by omega) R hRa u' g
          hu' hg e he.le
        refine ⟨v, ?_, ?_⟩
        · change (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.castAdd _ u')
            (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).lad v)) =
            (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.castAdd _ u')
            (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).attEmb e))
          rw [initTower_rowAt_castAdd, initTower_rowAt_castAdd]
          exact h1
        · change min ((initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
              (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).lad v)))
              ((initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
              (Fin.castAdd _ u')) =
            min ((initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
              (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).attEmb e)))
              ((initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
              (Fin.castAdd _ u'))
          rw [hrowf _ (hgl v), hrowf _ hgu, hrowf _ hge, initTower_σ_attEmb hB hC k R hRa e]
          exact h2
      | right i' =>
        set R' := ((Cs (k + 3)).equivFin.symm i').1 with hR'
        have hR'c : R' ∈ spanCatalogue S φ T K B (k + 3) :=
          (hCs _ _).mp ((Cs (k + 3)).equivFin.symm i').2
        have hR'a := (spanAdm_of_mem hR'c).mono (Nat.le_succ (k + 2))
        obtain ⟨b, hb⟩ := initTower_σ_shadowPt (Cs := Cs) hprof hB hC hsel k hR'a
        have hrowu (t : Fin (initTower H prof hS hS2 B C sel Cs k).sch.card)
            (ht : (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.grade t ≤ k + 3) :
            (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i')
              (Fin.castAdd _ t) = (initTower H prof hS hS2 B C sel Cs k).σ R' t :=
          SpanLvl.nextSch_rowAt_natAdd_castAdd _ _ _ _ _ ht
        refine ⟨(b, Sum.inr e), ?_, ?_⟩
        · change (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i')
            (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).lad (b, Sum.inr e))) =
            (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i')
            (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).attEmb e))
          rw [hrowu _ (hgl _), hrowu _ hge, hb e, initTower_σ_attEmb hB hC k R' hR'a e]
        · have hnn : (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
              (Fin.natAdd _ i') = agreementHeight (grid (k + 3) B) R R' :=
            SpanLvl.nextSch_rowAt_natAdd_natAdd _ _ _ _ _
          have hspec := agreementHeight_spec (bot_mem_grid (k + 3) B) R R'
          have hcap := hgood.capAgree R R' hRa hR'a ((mem_spanCatalogue ..).mp hRc).1 _
            (isSelfVisible_of_mem_grid hspec.1) (Label.isShort_of_mem_grid hspec.1) hspec.2
            ((initTower H prof hS hS2 B C sel Cs k).lad (b, Sum.inr e))
          change min ((initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
              (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).lad (b, Sum.inr e))))
              ((initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
              (Fin.natAdd _ i')) =
            min ((initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
              (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).attEmb e)))
              ((initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
              (Fin.natAdd _ i'))
          rw [hnn, hrowf _ (hgl _), hrowf _ hge, hcap, hb e, initTower_σ_attEmb hB hC k R hRa e,
            hspec.2 e]

/-! ### Twins -/

/-- **Twins of the sections at every grade**: at a state admissible at the grade `k + 2` of a
level, at every grade `2 ≤ g ≤ k + 2` some cell of full scope carries a value of the section at
least every value of the state: the controller of the orbit code of the state at the top grade
(read at the top of the grid, and the code lies in the code grid), and below, the twin of the orbit
code, decoded.  The block bound is asked only at least twice the number of cells. -/
theorem initTower_σ_twin (hB : 2 * S.card ≤ B) {ι : Type*} {φ : ι ⊕ ι → Fin S.card}
    {T : Set ι} {K : ℕ} (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B 2)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue S φ T K B k) :
    ∀ (k : ℕ) (P : Fin S.card → Label.{u}), SpanAdm S φ T K (k + 2) P →
      ∀ g, 2 ≤ g → g ≤ k + 2 → ∃ et : Fin (initTower H prof hS hS2 B C sel Cs k).sch.card,
        (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.gradedIndex et =
          ((univ : Finset (Fin n)), g) ∧
        ∀ e, P e ≤ (initTower H prof hS hS2 B C sel Cs k).σ P et
  | 0, P, hP, g, h2, hg => by
    obtain rfl : g = 2 := by omega
    have hcB : 2 * Fintype.card (Fin S.card) ≤ B := by simpa using hB
    have hc : orbitCode 2 P ∈ C := (hC _).mpr (code_mem_of_spanAdm (by decide) hB hP)
    have hW := isWitness_upperDecoderAt (w := P) (B := B) (k := 2) (K := 3) (by decide)
    refine ⟨Fin.natAdd _ (C.equivFin ⟨_, hc⟩),
      Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ _, fun e ↦ ?_⟩
    change P e ≤ upperDecoderAt 2 (2 + 1) B P
      (controllerRow H prof B C sel (orbitCode 2 P) (Fin.natAdd _ (C.equivFin ⟨_, hc⟩)))
    rw [controllerRow_natAdd hc, Equiv.symm_apply_apply]
    dsimp only
    rw [agreementHeight_self (gridPoint_mem_grid le_rfl) (fun _ hx ↦ le_gridPoint_of_mem_grid hx),
      ← upperDecoderAt_orbitCode (k := 2) (K := 2 + 1) (B := B) (w := P) e]
    exact hW.monotone (le_gridPoint_of_mem_codeGrid (orbitMap_mem_codeGrid hcB _))
  | k + 1, P, hP, g, h2, hg => by
    have hcB : 2 * Fintype.card (Fin S.card) ≤ B := by simpa using hB
    have hW := isWitness_upperDecoderAt (w := P) (B := B) (k := k + 3) (K := k + 4) (by omega)
    have hcode := code_mem_of_spanAdm (by omega) hB hP
    have hP' := (spanAdm_of_mem hcode).mono (Nat.le_succ _)
    rcases Nat.lt_or_ge g (k + 3) with hlt | hge
    · obtain ⟨et, het, hle⟩ := initTower_σ_twin hB hC hCs k _ hP' g h2 (by omega)
      refine ⟨Fin.castAdd _ et, (initTower_gradedIndex_castAdd k et).trans het, fun e ↦ ?_⟩
      rw [initTower_σ_castAdd, ← upperDecoderAt_orbitCode (k := k + 3) (K := k + 4) (B := B)
        (w := P) e]
      exact hW.monotone (hle e)
    · obtain rfl : g = k + 3 := by omega
      have hc : orbitCode (k + 3) P ∈ Cs (k + 3) := (hCs _ _).mpr hcode
      refine ⟨Fin.natAdd _ ((Cs (k + 3)).equivFin ⟨_, hc⟩), initTower_gradedIndex_natAdd k _,
        fun e ↦ ?_⟩
      rw [initTower_σ_natAdd, Equiv.symm_apply_apply]
      dsimp only
      rw [agreementHeight_self (gridPoint_mem_grid le_rfl) (fun _ hx ↦ le_gridPoint_of_mem_grid hx),
        ← upperDecoderAt_orbitCode (k := k + 3) (K := k + 4) (B := B) (w := P) e]
      exact hW.monotone (le_gridPoint_of_mem_codeGrid (orbitMap_mem_codeGrid hcB _))

/-- **Twins of the controllers at every attachment grade** (`htwinAbove` of
`ProcessRank.MirrorAttachment.cappedLift_mirror_mixed`): a controller `f` at the grade `G` reads an
attachment cell of grade `2 ≤ g ≤ G` at most as high as some cell of full scope at the grade `g`:
itself at `g = G` (read at the top of the grid), and below the twin of the section of the level
below at its state (`ProcessRank.initTower_σ_twin`).  No grade bound on the attachment is used. -/
theorem initTower_htwinAbove (hB : 2 * S.card ≤ B) {ι : Type*} {φ : ι ⊕ ι → Fin S.card}
    {T : Set ι} {K : ℕ} (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B 2)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue S φ T K B k) :
    ∀ (k : ℕ) (f : Fin (initTower H prof hS hS2 B C sel Cs k).sch.card) (G g : ℕ),
      (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.gradedIndex f =
        ((univ : Finset (Fin n)), G) → 2 ≤ g → g ≤ G →
      ∀ e, S.toCellScheme.grade e = g →
      ∃ et, (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.gradedIndex et =
          ((univ : Finset (Fin n)), g) ∧
        (initTower H prof hS hS2 B C sel Cs k).sch.rowAt f
          ((initTower H prof hS hS2 B C sel Cs k).attEmb e) ≤
          (initTower H prof hS hS2 B C sel Cs k).sch.rowAt f et
  | 0, f, G, g, hf, h2, hgG, e, he => by
    obtain ⟨rfl, i, rfl⟩ := initTower_zero_cell f hf (h2.trans hgG)
    obtain rfl : g = 2 := by omega
    set R := C.equivFin.symm i with hR
    have hRB := ((mem_spanCatalogue ..).mp ((hC _).mp R.2)).1
    refine ⟨Fin.natAdd _ i, hf, ?_⟩
    change (controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i)
        (Fin.castAdd _ (Fin.castAdd _ e)) ≤
      (controllerAppend H prof hS hS2 B C sel).rowAt (Fin.natAdd _ i) (Fin.natAdd _ i)
    rw [controllerAppend_rowAt_natAdd_natAdd, controllerAppend_rowAt_natAdd_castAdd i _ (by
      rw [Scheme.appendFullCellsScheme_grade_castAdd, he]),
      agreementHeight_self (gridPoint_mem_grid le_rfl) (fun _ hx ↦ le_gridPoint_of_mem_grid hx)]
    unfold profileRow
    rw [Fin.append_left]
    exact le_gridPoint_of_mem_codeGrid (hRB e)
  | k + 1, f, G, g, hf, h2, hgG, e, he => by
    change Fin ((initTower H prof hS hS2 B C sel Cs k).sch.card + (Cs (k + 3)).card) at f
    induction f using Fin.addCases with
    | left f' =>
      obtain ⟨et, het, hle⟩ := initTower_htwinAbove hB hC hCs k f' G g
        ((initTower_gradedIndex_castAdd k f').symm.trans hf) h2 hgG e he
      refine ⟨Fin.castAdd _ et, (initTower_gradedIndex_castAdd k et).trans het, ?_⟩
      change (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.castAdd _ f')
          (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).attEmb e)) ≤
        (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.castAdd _ f') (Fin.castAdd _ et)
      rw [initTower_rowAt_castAdd, initTower_rowAt_castAdd]
      exact hle
    | right i =>
      have hGk : G = k + 3 := by
        have := congrArg Prod.snd ((initTower_gradedIndex_natAdd k i).symm.trans hf)
        simp only at this
        omega
      subst hGk
      set R := ((Cs (k + 3)).equivFin.symm i).1 with hR
      have hRc : R ∈ spanCatalogue S φ T K B (k + 3) :=
        (hCs _ _).mp ((Cs (k + 3)).equivFin.symm i).2
      have hRa := (spanAdm_of_mem hRc).mono (Nat.le_succ (k + 2))
      have hge : (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.grade
          ((initTower H prof hS hS2 B C sel Cs k).attEmb e) ≤ k + 3 := by
        rw [initTower_grade_attEmb, he]; exact hgG
      have hrowf (t : Fin (initTower H prof hS hS2 B C sel Cs k).sch.card)
          (ht : (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.grade t ≤ k + 3) :
          (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
            (Fin.castAdd _ t) = (initTower H prof hS hS2 B C sel Cs k).σ R t :=
        SpanLvl.nextSch_rowAt_natAdd_castAdd _ _ _ _ _ ht
      have hatt : (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
          (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).attEmb e)) = R e :=
        (hrowf _ hge).trans (initTower_σ_attEmb hB hC k R hRa e)
      rcases Nat.lt_or_ge g (k + 3) with hlt | hge'
      · obtain ⟨et, het, hle⟩ := initTower_σ_twin (H := H) (prof := prof) (hS := hS) (hS2 := hS2)
          (sel := sel) hB hC hCs k R hRa g h2 (by omega)
        have hget : (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.grade et ≤ k + 3 := by
          rw [show (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.grade et = g from
            congrArg Prod.snd het]; omega
        refine ⟨Fin.castAdd _ et, (initTower_gradedIndex_castAdd k et).trans het, ?_⟩
        change (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
            (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).attEmb e)) ≤
          (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
            (Fin.castAdd _ et)
        rw [hatt, hrowf _ hget]
        exact hle e
      · obtain rfl : g = k + 3 := by omega
        refine ⟨Fin.natAdd _ i, hf, ?_⟩
        change (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
            (Fin.castAdd _ ((initTower H prof hS hS2 B C sel Cs k).attEmb e)) ≤
          (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
            (Fin.natAdd _ i)
        have hnn : (initTower H prof hS hS2 B C sel Cs (k + 1)).sch.rowAt (Fin.natAdd _ i)
            (Fin.natAdd _ i) = agreementHeight (grid (k + 3) B) R R :=
          SpanLvl.nextSch_rowAt_natAdd_natAdd _ _ _ _ _
        rw [hatt, hnn,
          agreementHeight_self (gridPoint_mem_grid le_rfl) (fun _ hx ↦ le_gridPoint_of_mem_grid hx)]
        exact le_gridPoint_of_mem_codeGrid (((mem_spanCatalogue ..).mp hRc).1 e)

/-! ### The lift from a mixed face of the mirror of a level of the tower -/

/-- **The lift from a mixed face into a larger face of the mirror of a level of the tower**
(`ProcessRank.MirrorAttachment.cappedLift_mirror_mixed`).  The level facts are those of the tower:
consistency and positive grades (`ProcessRank.spanTower_good`), the attachment and the ladder
(`ProcessRank.SpanLvl.Embedded`), the member reading (`ProcessRank.initTower_hreadMember`), the
shadows (`ProcessRank.initTower_hshadow`), the twins (`ProcessRank.initTower_htwinAbove`), and the
controllers at every grade up to `j` from a state admissible at the grade of the level
(`ProcessRank.initTower_hexist`).  The geometry of the attachment and of the mixed faces (`hMFc`,
`hAtt`, `hFA`, `hFB`, `hMFA`, `hmix`) and the placement of the copies (`τ`, `hτo`, `hτg`) stay
hypotheses. -/
theorem initTower_cappedLift_mirror_mixed [Nonempty Q] {ι : Type*} {φ : ι ⊕ ι → Fin S.card}
    {T : Set ι} {K : ℕ} (hL : (initLvl H prof hS hS2 B C sel).Good φ T K B)
    (hwf : S.IsWellFormed) (hH : 0 < H) (hprof : ∀ a d, prof a d ≤ H) (hB : 2 * S.card ≤ B)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue S φ T K B k) (k : ℕ) (hk : k + 2 ≤ n)
    {MF : Finset (Finset (Fin n))} {FA FB : Finset (Fin n)}
    (hMFc : ∀ U ∈ MF, 1 ≤ #U ∧ U ≠ univ)
    (hAtt : ∀ e, S.toCellScheme.scope e ⊆ FA ∨ S.toCellScheme.scope e ⊆ FB)
    (hFA : FA ≠ univ) (hFB : FB ≠ univ) (hMFA : ∀ U ∈ MF, ¬ U ⊆ FA ∧ ¬ U ⊆ FB)
    {hmix : ∀ c, (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.scope c ≠ univ →
      ∀ U ∈ MF, ¬ U ⊆ (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.scope c}
    {U : Finset (Fin n)} (hU : U ∈ MF) {W : Finset (Fin n)} (hUW : U ⊆ W)
    (τ : Fin (initTower H prof hS hS2 B C sel Cs k).sch.card → Fin (Scheme.mirror hmix).card)
    (hτo : ∀ v, (initTower H prof hS hS2 B C sel Cs k).sch.mirrorOrig MF (τ v) = v) {j : ℕ}
    (hτg : ∀ v g, (initTower H prof hS hS2 B C sel Cs k).sch.toCellScheme.gradedIndex v =
      ((univ : Finset (Fin n)), g) → g ≤ j → (Scheme.mirror hmix).toCellScheme.gradedIndex (τ v) =
        (W, g))
    {Wst : Fin S.card → Label.{u}} (hWst : SpanAdm S φ T K (k + 2) Wst) (hjk : j ≤ k + 2)
    (hj1 : 1 ≤ j) (hjU : j ≤ #U) :
    (Scheme.mirror hmix).rows.CappedLift (X := (U, j)) (Y := (W, j)) ⟨hUW, le_rfl⟩ := by
  have hgood := spanTower_good hL hB hCs k hk
  have hE := spanTower_embedded (initLvl_embedded (hS := hS) (hS2 := hS2) (B := B) (C := C)
    (sel := sel) (H := H) (prof := prof)) B Cs k
  exact MirrorAttachment.cappedLift_mirror_mixed (Att := S) (Pf := Q) (prof := prof)
    (att := (initTower H prof hS hS2 B C sel Cs k).attEmb)
    (lad := (initTower H prof hS hS2 B C sel Cs k).lad) hMFc hprof hH hgood.consistent
    (fun d ↦ hgood.wf.isWellFormed.grade_pos d) hE.gradedIndex_attEmb
    (fun x hx ↦ hE.exists_attEmb_of_scope_ne hx) hAtt hFA hFB hMFA hE.gradedIndex_lad
    (hE.rowAt_lad_lad hwf) (fun p e he ↦ hE.rowAt_lad_attEmb hwf hprof p he)
    (fun x hx ↦ hE.exists_lad_of_gradedIndex hx) (initTower_hreadMember hB hC hsel hCs k)
    (initTower_hshadow hL hprof hB hC hsel hCs k hk) (initTower_htwinAbove hB hC hCs k) hU hUW τ
    hτo hτg (fun m h2 hm ↦ initTower_hexist hB hC hCs k hWst m h2 (hm.trans hjk)) hj1 hjU

end VaughtConjecture.ProcessRank
