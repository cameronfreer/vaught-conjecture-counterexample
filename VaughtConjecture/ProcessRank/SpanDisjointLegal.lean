/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanDisjointBountiful

/-!
# Legality of the mirrored top level over the disjoint attachment

Process rank `ω₁`, toward the span of mutual forcing: the mirrored level of the tower over the
disjoint attachment (`ProcessRank.DisjointAtt.towerMirror`) is legal once bountiful, and the
sections of the level at the prescribed state give lawful labels at the stage.

* **The stage bound of the upper decoder** (`ProcessRank.DisjointAtt.atStage_upperDecoderAt_of_le`):
  at a limit stage `α` with `ω ^ 2 ≤ α`, for a labelling at the stage, the upper decoder sends a
  label below `ω ^ 2` to a label at the stage, as at the stage `ω ^ 2`
  (`ProcessRank.atStage_upperDecoderAt`).  The grid points it may reach lie below `ω ^ 2`.
* **The mirror premise** (`ProcessRank.DisjointAtt.initTower_hmix`): no mixed face lies inside the
  scope of a cell of proper scope of a level, such a cell being an attachment cell inside a side
  (`ProcessRank.MirrorAttachment.hmix_of_sides`).
* **Coding** (`ProcessRank.DisjointAtt.initTower_isCoded`): the levels are coded, the rows of the
  controllers taking values in the code grids.
* **Completeness** (`ProcessRank.DisjointAtt.towerMirror_isComplete`): a graded face inside a side
  is that of an attachment cell, the scheme being complete; the ground set carries a ladder point
  at the grade one and controllers above (`ProcessRank.DisjointAtt.initTower_exists_full`); a
  mixed face carries their copies.
* **Legality** (`ProcessRank.DisjointAtt.towerMirror_isLegal`): with well-formedness, coding and
  consistency, from bountifulness.
* **The labels** (`ProcessRank.DisjointAtt.towerLabel`): the section of the level at a state, read
  at the original of the cell.  At an admissible state they are lawful
  (`ProcessRank.DisjointAtt.isLawful_towerLabel`), at a limit stage `α ≥ ω ^ 2` for a state at
  the stage they are at the stage (`ProcessRank.DisjointAtt.atStage_towerLabel`: the sections are
  upper decoders of the state at points of the code grid,
  `ProcessRank.DisjointAtt.initTower_σ_upper`), and on the attachment cells they are the state
  (`ProcessRank.DisjointAtt.towerLabel_attEmb`).
-/

universe u

namespace VaughtConjecture.ProcessRank.DisjointAtt

open Finset Label MirrorAttachment
open scoped Ordinal

variable {n : ℕ} {S : Scheme.{u} n} {Q : Type} [Fintype Q] {H : ℕ}
  {prof : Q → Fin (disjointScheme S).card → ℕ} {hD : (disjointScheme S).NoFullOne}
  {hD2 : ∀ d, ¬ ((univ : Finset (Fin (n + n))), 2) ≤
    (disjointScheme S).toCellScheme.gradedIndex d}
  {T : Set (Fin S.card)} {K B : ℕ} {C : Finset (Fin (disjointScheme S).card → Label.{u})}
  {sel : C → Q} {Cs : ℕ → Finset (Fin (disjointScheme S).card → Label.{u})}

/-! ### The stage bound of the upper decoder at a limit stage above `ω ^ 2` -/

/-- The block move to a label at a limit stage at least `ω ^ 2` keeps the stage. -/
theorem atStage_moveToBlock_of_le {α : Ordinal.{u}} (hα : Order.IsSuccPrelimit α)
    (hα2 : ω ^ 2 ≤ α) {y x : Label.{u}} (hy : AtStage α y) : AtStage α (moveToBlock y x) := by
  have hα0 : (0 : Ordinal.{u}) < α :=
    (pow_pos Ordinal.omega0_pos 2).trans_le hα2
  induction x using recBotCoeTop with
  | bot => exact atStage_bot
  | top => exact .inr rfl
  | coe o =>
    change AtStage _ ((ω * blockIndex y + o % ω : Ordinal.{u}) : Label.{u})
    refine atStage_coe.mpr ((Ordinal.lt_iff_omega0_mul_div_lt_of_isSuccPrelimit hα _).mpr ?_)
    rw [Label.omega0_mul_add_div (Ordinal.mod_lt o Ordinal.omega0_ne_zero)]
    induction y using recBotCoeTop with
    | bot => simpa [blockIndex] using hα0
    | top =>
      change ω * ((0 : Ordinal.{u}) / ω) < α
      simpa using hα0
    | coe o' => exact (Ordinal.mul_div_le o' ω).trans_lt (atStage_coe.mp hy)

/-- Visibility replacement keeps a limit stage. -/
theorem atStage_visibilityReplace_of_isSuccPrelimit {α : Ordinal.{u}}
    (hα : Order.IsSuccPrelimit α) (k i : ℕ) {y : Label.{u}} (hy : AtStage α y) :
    AtStage α (visibilityReplace k i y) := by
  rcases hy with h | rfl
  · exact .inl ((Label.visibilityReplace_lt_iff hα).mpr h)
  · exact .inr rfl

/-- **The stage bound of the upper decoder at a limit stage at least `ω ^ 2`**: for a labelling
at the stage, the upper decoder sends a label below `ω ^ 2` to a label at the stage.  The grid
points it may reach lie below `ω ^ 2`. -/
theorem atStage_upperDecoderAt_of_le {α : Ordinal.{u}} (hα : Order.IsSuccPrelimit α)
    (hα2 : ω ^ 2 ≤ α) {ι : Type*} [Fintype ι] {k K B : ℕ} {w : ι → Label.{u}}
    (hw : ∀ d, AtStage α (w d)) {x : Label.{u}}
    (hx : x < ((ω ^ 2 : Ordinal.{u}) : Label.{u})) :
    AtStage α (upperDecoderAt k K B w x) := by
  classical
  have hω2 : ((ω ^ 2 : Ordinal.{u}) : Label.{u}) ≤ (α : Label.{u}) :=
    WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hα2)
  have h2 {y : Label.{u}} (hy : y < ((ω ^ 2 : Ordinal.{u}) : Label.{u})) : AtStage α y :=
    .inl (hy.trans_le hω2)
  refine atStage_max ?_ (atStage_of_le_lt (gapValueAt_le_gridPoint x)
    ((Label.gridPoint_lt_omega0_sq K B).trans_le hω2))
  refine atStage_max ((h2 hx).min (h2 (Label.gridPoint_lt_omega0_sq k 0))) ?_
  refine Finset.sup_induction atStage_bot (fun _ ha _ hb ↦ atStage_max ha hb) fun d _ ↦ ?_
  unfold cellReading
  split_ifs
  · exact atStage_bot
  · exact atStage_moveToBlock_of_le hα hα2 (hw d)
  · exact atStage_visibilityReplace_of_isSuccPrelimit hα k k (hw d)

/-! ### The mirror premise -/

theorem initTower_hmix (k : ℕ) :
    ∀ c, (initTower H prof hD hD2 B C sel Cs k).sch.toCellScheme.scope c ≠ univ →
      ∀ U ∈ mixedFacesIn (disjointPlan S.toCellScheme.faces) (leftSide n) (rightSide n),
        ¬ U ⊆ (initTower H prof hD hD2 B C sel Cs k).sch.toCellScheme.scope c :=
  have hE := spanTower_embedded (initLvl_embedded (H := H) (prof := prof) (hS := hD) (hS2 := hD2)
    (B := B) (C := C) (sel := sel)) B Cs k
  hmix_of_sides hE.gradedIndex_attEmb (fun _ h ↦ hE.exists_attEmb_of_scope_ne h)
    scope_subset_sides

variable (H prof hD hD2 B C sel Cs) in
/-- **The mirrored level `k` of the tower over the disjoint attachment**, at the mixed faces of
the disjoint plan. -/
noncomputable abbrev towerMirror (k : ℕ) : Scheme.{u} (n + n) :=
  Scheme.mirror (initTower_hmix (H := H) (prof := prof) (hD := hD) (hD2 := hD2) (B := B) (C := C)
    (sel := sel) (Cs := Cs) k)

/-! ### Coding -/

/-- **The levels of the tower are coded** up to the arity: the attachment and the ladder are
coded, and the rows of the controllers take values in the code grids. -/
theorem initTower_isCoded (hc : S.IsCoded) (hB : 2 * (disjointScheme S).card ≤ B)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B 2)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B k)
    (hL : (initLvl H prof hD hD2 B C sel).Good (dField S) T K B) :
    ∀ k, k + 2 ≤ n + n → (initTower H prof hD hD2 B C sel Cs k).sch.IsCoded
  | 0, _ => by
      change (controllerAppend H prof hD hD2 B C sel).IsCoded
      refine Scheme.isCoded_appendFullCells (Scheme.isCoded_ladderBase (isCoded hc)) fun i d ↦ ?_
      have h := controllerRow_mem_codeGrid (H := H) (prof := prof) (sel := sel)
        (fun R hR ↦ (hC R).mp hR) (C.equivFin.symm i).2 d
      rw [controllerRow_of_mem (C.equivFin.symm i).2] at h
      exact Label.lt_omega0_sq_of_mem_codeGrid h
  | k + 1, hk => Scheme.isCoded_appendFullCells (h := (initTower H prof hD hD2 B C sel Cs k).not_le)
      (initTower_isCoded hc hB hC hCs hL k (by omega))
      fun i d ↦ Label.lt_omega0_sq_of_mem_codeGrid
        ((spanTower_good hL hB hCs k (by omega)).Φ_mem_codeGrid _
          ((hCs _ _).mp ((Cs (k + 3)).equivFin.symm i).2) d)

/-! ### Completeness -/

/-- **A cell of full scope at every grade** of a level of the tower: a ladder point at the grade
one, a controller above (the codes of the bottom state). -/
theorem initTower_exists_full [Nonempty Q] (hH : 0 < H) (hB : 2 * (disjointScheme S).card ≤ B)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B 2)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B k)
    (k : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k + 2) :
    ∃ f, (initTower H prof hD hD2 B C sel Cs k).sch.toCellScheme.gradedIndex f =
      ((univ : Finset (Fin (n + n))), j) := by
  rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | hj2
  · have hE := spanTower_embedded (initLvl_embedded (H := H) (prof := prof) (hS := hD)
      (hS2 := hD2) (B := B) (C := C) (sel := sel)) B Cs k
    exact ⟨_, hE.gradedIndex_lad (Classical.arbitrary Q, Sum.inl ⟨0, hH⟩)⟩
  · exact initTower_hexist hB hC hCs k (spanAdm_bot (S := S) (T := T) (K := K) (k + 2)) j hj2 hjk

/-- **The mirrored top level is complete**: a graded face inside a side is that of an attachment
cell, the scheme being complete; the ground set has a cell of full scope at every grade; and a
mixed face has the copies of these. -/
theorem towerMirror_isComplete [Nonempty Q] (hS : S.IsLegal) (hH : 0 < H)
    (hB : 2 * (disjointScheme S).card ≤ B)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B 2)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B k)
    (k : ℕ) (hk : k + 2 = n + n) :
    (towerMirror H prof hD hD2 B C sel Cs k).toCellScheme.IsComplete := by
  have hwf := hS.isWellFormed
  have hE := spanTower_embedded (initLvl_embedded (H := H) (prof := prof) (hS := hD)
    (hS2 := hD2) (B := B) (C := C) (sel := sel)) B Cs k
  have hfM : (towerMirror H prof hD hD2 B C sel Cs k).toCellScheme.faces =
      disjointPlan S.toCellScheme.faces := initTower_faces k
  rintro ⟨X, j⟩ ⟨hX, hj0, hjX⟩
  have hX' : X ∈ disjointPlan S.toCellScheme.faces := hfM ▸ hX
  have hjX' : j ≤ #X := hjX
  have hjk : j ≤ k + 2 := hjX'.trans ((card_le_univ X).trans_eq (by rw [Fintype.card_fin, hk]))
  by_cases hXu : X = univ
  · subst hXu
    obtain ⟨f, hf⟩ := initTower_exists_full (prof := prof) (hD := hD) (hD2 := hD2) (sel := sel)
      hH hB hC hCs k hj0 hjk
    exact ⟨Fin.castAdd _ f, (Scheme.gradedIndex_mirror_castAdd _).trans hf⟩
  by_cases hside : ∃ b, X ⊆ side n b
  · obtain ⟨b, hb⟩ := hside
    obtain ⟨C', -, rfl⟩ := Finset.subset_map_iff.mp (side_eq_map b ▸ hb)
    have hC' : C' ∈ S.toCellScheme.faces := (map_sideEmb_mem_iff hwf b C').mp hX'
    obtain ⟨d, hd⟩ := hS.isComplete (C', j) ⟨hC', hj0, by rwa [card_map] at hjX'⟩
    refine ⟨Fin.castAdd _ ((initTower H prof hD hD2 B C sel Cs k).attEmb (sideCopy S b d)), ?_⟩
    rw [Scheme.gradedIndex_mirror_castAdd, hE.gradedIndex_attEmb, gradedIndex_sideCopy]
    have h1 : S.toCellScheme.scope d = C' := congrArg Prod.fst hd
    have h2 : S.toCellScheme.grade d = j := congrArg Prod.snd hd
    rw [h1, h2]
  · push Not at hside
    obtain ⟨f, hf⟩ := initTower_exists_full (prof := prof) (hD := hD) (hD2 := hD2) (sel := sel)
      hH hB hC hCs k hj0 hjk
    exact Scheme.exists_gradedIndex_mirror (mem_filter.mpr ⟨hX', hside false, hside true, hXu⟩)
      hjX' hf

/-! ### Legality -/

/-- **The mirrored top level is well formed**: the level is, and the mixed faces are faces of the
disjoint plan. -/
theorem towerMirror_isWellFormed (hB : 2 * (disjointScheme S).card ≤ B)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B k)
    (hL : (initLvl H prof hD hD2 B C sel).Good (dField S) T K B) (k : ℕ) (hk : k + 2 = n + n) :
    (towerMirror H prof hD hD2 B C sel Cs k).IsWellFormed :=
  Scheme.isWellFormed_mirror (spanTower_good hL hB hCs k hk.le).wf
    fun _ hU ↦ (initTower_faces (H := H) (prof := prof) (hD := hD) (hD2 := hD2) (B := B) (C := C)
      (sel := sel) (Cs := Cs) k).symm ▸ (mem_filter.mp hU).1

/-- **The mirrored top level is coded.** -/
theorem towerMirror_isCoded (hc : S.IsCoded) (hB : 2 * (disjointScheme S).card ≤ B)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B 2)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B k)
    (hL : (initLvl H prof hD hD2 B C sel).Good (dField S) T K B) (k : ℕ) (hk : k + 2 = n + n) :
    (towerMirror H prof hD hD2 B C sel Cs k).IsCoded :=
  Scheme.isCoded_mirror (initTower_isCoded hc hB hC hCs hL k hk.le)

/-- **The mirrored top level is legal**, given its bountifulness: well formed, the mixed faces
being faces of the disjoint plan; coded; consistent; and complete. -/
theorem towerMirror_isLegal [Nonempty Q] (hS : S.IsLegal) (hH : 0 < H)
    (hB : 2 * (disjointScheme S).card ≤ B)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B 2)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B k)
    (hL : (initLvl H prof hD hD2 B C sel).Good (dField S) T K B) (k : ℕ) (hk : k + 2 = n + n)
    (hbount : (towerMirror H prof hD hD2 B C sel Cs k).rows.IsBountiful) :
    (towerMirror H prof hD hD2 B C sel Cs k).IsLegal where
  isWellFormed := towerMirror_isWellFormed hB hCs hL k hk
  isCoded := towerMirror_isCoded hS.isCoded hB hC hCs hL k hk
  isConsistent := Scheme.isConsistent_mirror (spanTower_good hL hB hCs k hk.le).consistent
  isBountiful := hbount
  isComplete := towerMirror_isComplete hS hH hB hC hCs k hk

/-! ### The labels -/

/-- **The sections of the levels are upper decoders** of the state at a point of the code grid. -/
theorem initTower_σ_upper (hB : 2 * (disjointScheme S).card ≤ B)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B 2)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B k)
    (hL : (initLvl H prof hD hD2 B C sel).Good (dField S) T K B) :
    ∀ k, k + 2 ≤ n + n → ∀ P, SpanAdm (disjointScheme S) (dField S) T K (k + 2) P → ∀ z,
      ∃ x ∈ codeGrid (k + 2) B,
        (initTower H prof hD hD2 B C sel Cs k).σ P z = upperDecoderAt (k + 2) (k + 3) B P x
  | 0, _, P, hP, z => ⟨_, controllerRow_mem_codeGrid (H := H) (prof := prof) (sel := sel)
      (fun R hR ↦ (hC R).mp hR) ((hC _).mpr (code_mem_of_spanAdm (by decide) hB hP)) z, rfl⟩
  | k + 1, hk, P, hP, z => ⟨_, (spanTower_good hL hB hCs k (by omega)).Φ_mem_codeGrid _
      (code_mem_of_spanAdm (by omega) hB hP) z, rfl⟩

variable (H prof hD hD2 B C sel Cs) in
/-- **The labels of the mirrored level** at a state: the section of the level at the state, read
at the original of the cell. -/
noncomputable def towerLabel (k : ℕ) (P : Fin (disjointScheme S).card → Label.{u})
    (z : Fin (towerMirror H prof hD hD2 B C sel Cs k).card) : Label.{u} :=
  (initTower H prof hD hD2 B C sel Cs k).σ P ((initTower H prof hD hD2 B C sel Cs k).sch.mirrorOrig
    (mixedFacesIn (disjointPlan S.toCellScheme.faces) (leftSide n) (rightSide n)) z)

/-- **The labels of the mirrored top level are lawful** at an admissible state: the section is
lawful below the ground set at the grade of the level, above every cell, and the mirroring is
saturated. -/
theorem isLawful_towerLabel (hB : 2 * (disjointScheme S).card ≤ B)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B k)
    (hL : (initLvl H prof hD hD2 B C sel).Good (dField S) T K B) (k : ℕ) (hk : k + 2 = n + n)
    {P : Fin (disjointScheme S).card → Label.{u}}
    (hP : SpanAdm (disjointScheme S) (dField S) T K (k + 2) P) :
    (towerMirror H prof hD hD2 B C sel Cs k).rows.IsLawful
      (towerLabel H prof hD hD2 B C sel Cs k P) := by
  have hN := spanTower_good hL hB hCs k hk.le
  have hl : (initTower H prof hD hD2 B C sel Cs k).sch.rows.IsLawful
      ((initTower H prof hD hD2 B C sel Cs k).σ P) :=
    (hN.lawful P hP).isLawful fun d ↦ ⟨subset_univ _,
      (hN.wf.isWellFormed.gradedIndex_mem d).2.2.trans
        ((card_le_univ _).trans_eq (by rw [Fintype.card_fin, hk]))⟩
  exact (Scheme.mirrorData _).isLawful_comp hl (Scheme.saturated_mirrorData _)

/-- **The stage bound of the labels**: at a limit stage at least `ω ^ 2`, for an admissible state
at the stage. -/
theorem atStage_towerLabel {α : Ordinal.{u}} (hα : Order.IsSuccPrelimit α) (hα2 : ω ^ 2 ≤ α)
    (hB : 2 * (disjointScheme S).card ≤ B)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B 2)
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B k)
    (hL : (initLvl H prof hD hD2 B C sel).Good (dField S) T K B) (k : ℕ) (hk : k + 2 = n + n)
    {P : Fin (disjointScheme S).card → Label.{u}}
    (hP : SpanAdm (disjointScheme S) (dField S) T K (k + 2) P) (hPα : ∀ d, AtStage α (P d))
    (z : Fin (towerMirror H prof hD hD2 B C sel Cs k).card) :
    AtStage α (towerLabel H prof hD hD2 B C sel Cs k P z) := by
  obtain ⟨x, hx, he⟩ := initTower_σ_upper hB hC hCs hL k hk.le P hP
    ((initTower H prof hD hD2 B C sel Cs k).sch.mirrorOrig
      (mixedFacesIn (disjointPlan S.toCellScheme.faces) (leftSide n) (rightSide n)) z)
  unfold towerLabel
  rw [he]
  exact atStage_upperDecoderAt_of_le hα hα2 hPα (Label.lt_omega0_sq_of_mem_codeGrid hx)

/-- **On the attachment cells the labels are the state.** -/
theorem towerLabel_attEmb (hB : 2 * (disjointScheme S).card ≤ B)
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue (disjointScheme S) (dField S) T K B 2) (k : ℕ)
    {P : Fin (disjointScheme S).card → Label.{u}}
    (hP : SpanAdm (disjointScheme S) (dField S) T K (k + 2) P) (e : Fin (disjointScheme S).card) :
    towerLabel H prof hD hD2 B C sel Cs k P
      (Fin.castAdd _ ((initTower H prof hD hD2 B C sel Cs k).attEmb e)) = P e := by
  unfold towerLabel
  rw [Scheme.mirrorOrig_castAdd]
  exact initTower_σ_attEmb hB hC k P hP e

/-- The attachment cells of a level of the tower come in the order of the attachment. -/
theorem initTower_attEmb_strictMono :
    ∀ k, StrictMono (initTower H prof hD hD2 B C sel Cs k).attEmb
  | 0 => (Fin.strictMono_castAdd _).comp (Fin.strictMono_castAdd _)
  | k + 1 => (Fin.strictMono_castAdd _).comp (initTower_attEmb_strictMono k)

end VaughtConjecture.ProcessRank.DisjointAtt
