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

end VaughtConjecture.ProcessRank
