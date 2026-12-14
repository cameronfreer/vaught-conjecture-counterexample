/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanSuccessorSection

/-!
# The levels over an arbitrary attachment

Process rank `ω₁`, toward the span of mutual forcing: the levels of the controllers over an
arbitrary attachment `S` with its ladder base, at every grade, and the step from a level to the
next.

* **A level** at the grade `j` (`ProcessRank.SpanLvl`): a scheme, a **section** for every state
  of the attachment (a complete row labelling, read as a function, not through the rows of the
  scheme), and the embedding of the ladder base; every cell has grade at most `j` or proper scope.
* **Good levels** (`ProcessRank.SpanLvl.Good`), for the catalogues `ProcessRank.spanCatalogue` of
  the attachment: the scheme is well formed and consistent; below a pair of proper scope it is the
  attachment; and at the **admissible states** of the grade `j` (`ProcessRank.SpanAdm`: lawful below
  `(univ, j)`, self-visible at the grade one, admitted at the grade `j`) the section is lawful below
  `(univ, j)`, reads the state on the attachment, takes values in `codeGrid (j + 1) B`, and keeps
  capped agreement at the caps self-visible and short at the grade `j + 1`.
* **The initial level** (`ProcessRank.initLvl`) at the grade two: the grade-two controllers
  appended to the ladder (`ProcessRank.controllerAppend`) with the grade-three section; it is good
  (`ProcessRank.initLvl_good`).
* **The next level** (`ProcessRank.SpanLvl.next`) on a set `C` of states, at the grade `j + 1`:
  one controller of full scope at the grade `j + 1` for each state of `C`, its row the row
  labelling `ProcessRank.SpanLvl.Φ` (the section and the agreement heights in `grid (j + 1) B`),
  and the section of a state the successor section over that row labelling.  The section of a good
  level is lawful below `(univ, j + 1)` at the admissible states of the grade `j + 1`
  (`ProcessRank.SpanLvl.Good.isLawfulBelow_σ_succ`): a cell of grade `j + 1` has proper scope, and
  there the section reads the state.  The next level on the catalogue at the grade `j + 1` is good
  (`ProcessRank.SpanLvl.Good.next`).
* **The tower** (`ProcessRank.spanTower`, `ProcessRank.spanTower_good`): the levels at all grades
  from the initial level, good up to the arity.
* **The two four-point tests**: the grade-three and grade-four row labellings, sections and schemes
  of the tests are those of the levels over their initial levels (`ProcessRank.k1Grade3_eq`,
  `ProcessRank.k1Grade4_eq`, `ProcessRank.k2Grade3_eq`, `ProcessRank.k2Grade4_eq`).
-/

universe u

namespace VaughtConjecture.Scheme

/-- **Appending cells to equal schemes**: the appended schemes agree when the rows agree, read
across the equality of the schemes. -/
theorem appendFullCells_congr {n k M : ℕ} {S S' : Scheme.{u} n} (hSS : S = S')
    {r : Fin M → Fin (S.card + M) → Label.{u}} {r' : Fin M → Fin (S'.card + M) → Label.{u}}
    {h : ∀ d, ¬ ((Finset.univ : Finset (Fin n)), k) ≤ S.toCellScheme.gradedIndex d}
    {h' : ∀ d, ¬ ((Finset.univ : Finset (Fin n)), k) ≤ S'.toCellScheme.gradedIndex d}
    (hr : ∀ i z, r i z = r' i (Fin.cast (by rw [hSS]) z)) :
    S.appendFullCells k M r h = S'.appendFullCells k M r' h' := by
  subst hSS
  have : r = r' := funext fun i ↦ funext fun z ↦ (hr i z).trans rfl
  subst this
  rfl

end VaughtConjecture.Scheme

namespace VaughtConjecture.ProcessRank

open Label Finset Scheme

variable {n : ℕ} {Q : Type} [Fintype Q]

/-! ### Levels and admissible states -/

/-- **A level** at the grade `j` over the attachment `S` with its ladder base: a scheme, a section
for every state of the attachment, and the embedding of the ladder base; every cell has grade at
most `j` or proper scope. -/
structure SpanLvl (S : Scheme.{u} n) (H : ℕ) (prof : Q → Fin S.card → ℕ) (hS : S.NoFullOne)
    (j : ℕ) where
  /-- The scheme. -/
  sch : Scheme.{u} n
  /-- The section of a state. -/
  σ : (Fin S.card → Label.{u}) → Fin sch.card → Label.{u}
  /-- The cells of the ladder base. -/
  embed : Fin (Scheme.ladderBase H prof hS).card → Fin sch.card
  /-- Every cell has grade at most `j` or proper scope. -/
  inv : ∀ z, sch.toCellScheme.grade z ≤ j ∨ sch.toCellScheme.scope z ≠ univ

/-- **The admissible states at the grade `j`**: lawful below `(univ, j)` on the attachment, with
values self-visible at the grade one, and admitted at the grade `j`. -/
def SpanAdm {ι : Type*} (S : Scheme.{u} n) (φ : ι ⊕ ι → Fin S.card) (T : Set ι) (K j : ℕ)
    (P : Fin S.card → Label.{u}) : Prop :=
  S.rows.IsLawfulBelow ((univ : Finset (Fin n)), j) (fun e ↦ P e) ∧
    (∀ e, IsSelfVisible 1 (P e)) ∧ IsAdmitted T K j (P ∘ φ)

section Adm

variable {ι : Type*} {S : Scheme.{u} n} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K B : ℕ}

/-- Admissibility descends in the grade. -/
theorem SpanAdm.mono {j l : ℕ} {P : Fin S.card → Label.{u}} (h : SpanAdm S φ T K j P)
    (hl : l ≤ j) : SpanAdm S φ T K l P :=
  ⟨h.1.mono (X := ((univ : Finset (Fin n)), l)) ⟨subset_rfl, hl⟩, h.2.1, h.2.2.mono hl⟩

/-- The states of the catalogue at the grade `j` are admissible at `j`. -/
theorem spanAdm_of_mem {j : ℕ} {P : Fin S.card → Label.{u}}
    (hP : P ∈ spanCatalogue S φ T K B j) : SpanAdm S φ T K j P := by
  obtain ⟨-, hl, hv, -, ha⟩ := (mem_spanCatalogue ..).mp hP
  exact ⟨hl, hv, ha⟩

/-- The orbit code at the grade `j ≥ 1` of an admissible state lies in the catalogue at `j`. -/
theorem code_mem_of_spanAdm {j : ℕ} (hj : 1 ≤ j) (hB : 2 * S.card ≤ B)
    {P : Fin S.card → Label.{u}} (hP : SpanAdm S φ T K j P) :
    orbitCode j P ∈ spanCatalogue S φ T K B j :=
  code_mem_spanCatalogue S φ T K B hj hB hP.1 hP.2.1 hP.2.2

end Adm

namespace SpanLvl

variable {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ} {hS : S.NoFullOne} {j : ℕ}

/-- The cells of the attachment in a level. -/
noncomputable def attEmb (N : SpanLvl S H prof hS j) (d : Fin S.card) : Fin N.sch.card :=
  N.embed (Fin.castAdd _ d)

/-- No cell of a level at the grade `j` lies above `(univ, j + 1)`. -/
theorem not_le (N : SpanLvl S H prof hS j) (z : Fin N.sch.card) :
    ¬ ((univ : Finset (Fin n)), j + 1) ≤ N.sch.toCellScheme.gradedIndex z := fun h ↦ by
  rcases N.inv z with hz | hz
  · have := h.2; change j + 1 ≤ N.sch.toCellScheme.grade z at this; omega
  · exact hz (univ_subset_iff.mp h.1)

/-- **A good level** at the grade `j`, for the catalogues of the attachment with the fields `φ`,
the top cells `T`, the threshold grade `K` and the block bound `B`: the scheme is well formed and
consistent, below a pair of proper scope it is the attachment, and at the admissible states of the
grade `j` the section is lawful below `(univ, j)`, reads the state on the attachment, takes values
in `codeGrid (j + 1) B` (for a state with values there), and keeps capped agreement at the caps
self-visible and short at the grade `j + 1`. -/
structure Good {ι : Type*} (N : SpanLvl S H prof hS j) (φ : ι ⊕ ι → Fin S.card) (T : Set ι)
    (K B : ℕ) : Prop where
  wf : N.sch.IsWellFormed
  consistent : N.sch.rows.IsConsistent
  oldIff : ∀ X : Finset (Fin n) × ℕ, X.1 ≠ univ → ∀ w : Fin N.sch.card → Label.{u},
    (N.sch.rows.IsLawfulBelow X fun z ↦ w z) ↔ S.rows.IsLawfulBelow X fun e ↦ w (N.attEmb e)
  lawful : ∀ P, SpanAdm S φ T K j P →
    N.sch.rows.IsLawfulBelow ((univ : Finset (Fin n)), j) fun z ↦ N.σ P z
  literal : ∀ P, SpanAdm S φ T K j P → ∀ d, N.σ P (N.attEmb d) = P d
  mem : ∀ P, SpanAdm S φ T K j P → (∀ d, P d ∈ codeGrid (j + 1) B) →
    ∀ z, N.σ P z ∈ codeGrid (j + 1) B
  capAgree : ∀ P P', SpanAdm S φ T K j P → SpanAdm S φ T K j P' →
    (∀ d, P d ∈ codeGrid (j + 1) B) → ∀ y, IsSelfVisible (j + 1) y → IsShort (j + 1) y →
    (∀ d, min (P d) y = min (P' d) y) → ∀ z, min (N.σ P z) y = min (N.σ P' z) y

end SpanLvl

/-! ### The initial level -/

section Init

variable {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ} {B : ℕ}
  {C : Finset (Fin S.card → Label.{u})} {sel : C → Q}

/-- The row labelling of the grade-two controllers takes values in `codeGrid 2 B` at the states of
`C`, when `C` lies in the catalogue at the grade two. -/
theorem controllerRow_mem_codeGrid {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K : ℕ}
    (hC : C ⊆ spanCatalogue S φ T K B 2) {R : Fin S.card → Label.{u}} (hR : R ∈ C)
    (z : Fin (S.card + ladderCard S Q H + C.card)) :
    controllerRow H prof B C sel R z ∈ codeGrid 2 B := by
  have hRB := ((mem_spanCatalogue ..).mp (hC hR)).1
  rw [controllerRow_of_mem hR]
  induction z using Fin.addCases with
  | left t =>
    rw [controllerPhi_castAdd]
    unfold profileRow
    induction t using Fin.addCases with
    | left d => rw [Fin.append_left]; exact hRB d
    | right j =>
      rw [Fin.append_right]
      rcases posTable_eq (Z := R) (baseIndex H prof (sel ⟨R, hR⟩) (Fin.natAdd _ j))
        with h | h | ⟨d, h⟩ <;> rw [h]
      · exact mem_insert_self _ _
      · exact Seed.one_mem_codeGrid (by decide)
      · exact hRB d
  | right i =>
    rw [controllerPhi_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1

variable (H prof) in
/-- **The initial level** at the grade two: the grade-two controllers appended to the ladder,
with the grade-three section. -/
@[reducible] noncomputable def initLvl (hS : S.NoFullOne)
    (hS2 : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d) (B : ℕ)
    (C : Finset (Fin S.card → Label.{u})) (sel : C → Q) : SpanLvl S H prof hS 2 where
  sch := controllerAppend H prof hS hS2 B C sel
  σ := gradeThreeSection H prof B C sel
  embed := Fin.castAdd _
  inv z := by
    by_cases h : (controllerAppend H prof hS hS2 B C sel).toCellScheme.grade z ≤ 2
    · exact .inl h
    · exact .inr (controllerAppend_scope_ne_univ z h)

variable {hS : S.NoFullOne}
  {hS2 : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}

/-- **The initial level is good**, on the catalogue at the grade two with members having the rank
vectors of the states as profiles, at an arity at least two and a block bound at least twice the
number of cells. -/
theorem initLvl_good {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K : ℕ}
    (hwf : S.IsWellFormed) (hcons : S.rows.IsConsistent) (hH : 0 < H)
    (hprof : ∀ a d, prof a d ≤ H) (hrank : RankTablesLawful S H prof) (hn : 2 ≤ n)
    (hB : 2 * S.card ≤ B) (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d) :
    (initLvl H prof hS hS2 B C sel).Good φ T K B := by
  have hCs : C ⊆ spanCatalogue S φ T K B 2 := fun R hR ↦ (hC R).mp hR
  have hcode {P : Fin S.card → Label.{u}} (hP : SpanAdm S φ T K 2 P) : orbitCode 2 P ∈ C :=
    (hC _).mpr (code_mem_of_spanAdm (by decide) hB hP)
  refine
    { wf := ?_
      consistent := isConsistent_controllerAppend (hS2 := hS2) hwf hcons hH hprof hrank hCs hsel
      oldIff := fun X hX w ↦ ?_
      lawful := fun P hP ↦ ?_
      literal := fun P hP d ↦ gradeThreeSection_att (hcode hP) d
      mem := fun P hP hPB z ↦ upperDecoderAt_mem_codeGrid_of_mem (by decide) hPB
        (controllerRow_mem_codeGrid hCs (hcode hP) z)
      capAgree := fun P P' hP hP' hPB y hv hs ha z ↦ ?_ }
  · exact Scheme.isWellFormed_appendFullCells (M := C.card)
      (r := fun i ↦ controllerPhi H prof B C sel (C.equivFin.symm i)) (h := ladderBase_not_le hS2)
      (Scheme.isWellFormed_ladderBase hwf (by omega)) (by decide) hn
  · have hnot (k : ℕ) : ¬ ((univ : Finset (Fin n)), k) ≤ X :=
      fun h ↦ hX (univ_subset_iff.mp h.1)
    change ((controllerAppend H prof hS hS2 B C sel).rows.IsLawfulBelow X fun z ↦ w z) ↔
      S.rows.IsLawfulBelow X fun e ↦ w (Fin.castAdd _ (Fin.castAdd _ e))
    exact (Scheme.isLawfulBelow_appendFullCells_iff (hnot 2)).trans
      (Scheme.isLawfulBelow_appendFullCells_iff (S := S) (k := 1) (M := ladderCard S Q H)
        (r := baseRow H prof) (h := hS) (hnot 1) (v := fun d ↦ w (Fin.castAdd _ d)))
  · have h := (isLawfulBelow_controllerPhi (hS := hS) (hS2 := hS2) hwf hH hprof hCs hsel
      ⟨_, hcode hP⟩).map_of_apply_eq_bot (fun z ↦ z.2.2)
        (isWitness_upperDecoderAt (w := P) (B := B) (K := 3) (by decide : 2 ≤ 3))
        (fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot)
    change (controllerAppend H prof hS hS2 B C sel).rows.IsLawfulBelow _
      fun z ↦ gradeThreeSection H prof B C sel P z
    unfold gradeThreeSection successorSection
    rw [controllerRow_of_mem (hcode hP)]
    exact h
  · exact min_upperDecoderAt_comp_eq_of_codes (k := 2) (K := 3) (B := B) (by decide) hv hs
      (fun d ↦ le_gridPoint_of_mem_codeGrid (hPB d)) ha (controllerRow H prof B C sel)
      (fun _ hv' hs' ha' z' ↦ min_controllerRow_eq hprof hCs hsel (hcode hP) (hcode hP') hv' hs'
        ha' z') z

end Init

/-! ### The next level -/

namespace SpanLvl

variable {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ} {hS : S.NoFullOne} {j : ℕ}

variable (B) in
/-- **The row labelling of a state** over a level: the section of the level at the state, and the
agreement heights of the state with the states of `C` in `grid (j + 1) B`. -/
noncomputable def Φ (N : SpanLvl S H prof hS j) (C : Finset (Fin S.card → Label.{u}))
    (R : Fin S.card → Label.{u}) : Fin (N.sch.card + C.card) → Label.{u} :=
  Fin.append (N.σ R) fun i ↦ agreementHeight (grid (j + 1) B) R (C.equivFin.symm i).1

variable {B : ℕ}

theorem Φ_castAdd (N : SpanLvl S H prof hS j) (C : Finset (Fin S.card → Label.{u}))
    (R : Fin S.card → Label.{u}) (z : Fin N.sch.card) :
    N.Φ B C R (Fin.castAdd _ z) = N.σ R z := Fin.append_left _ _ z

theorem Φ_natAdd (N : SpanLvl S H prof hS j) (C : Finset (Fin S.card → Label.{u}))
    (R : Fin S.card → Label.{u}) (i : Fin C.card) :
    N.Φ B C R (Fin.natAdd _ i) = agreementHeight (grid (j + 1) B) R (C.equivFin.symm i).1 :=
  Fin.append_right _ _ i

variable (B) in
/-- The scheme of the next level: one controller at `(univ, j + 1)` for each state of `C`, its row
the row labelling of the state. -/
noncomputable abbrev nextSch (N : SpanLvl S H prof hS j) (C : Finset (Fin S.card → Label.{u})) :
    Scheme.{u} n :=
  N.sch.appendFullCells (j + 1) C.card (fun i ↦ N.Φ B C (C.equivFin.symm i).1) N.not_le

variable (B) in
/-- **The next level** on a set `C` of states, at the grade `j + 1`: one controller at
`(univ, j + 1)` for each state of `C`, its row the row labelling of the state; the section of a
state is the successor section over the row labelling. -/
@[reducible] noncomputable def next (N : SpanLvl S H prof hS j)
    (C : Finset (Fin S.card → Label.{u})) : SpanLvl S H prof hS (j + 1) where
  sch := N.nextSch B C
  σ := successorSection (j + 1) B (N.Φ B C)
  embed t := Fin.castAdd _ (N.embed t)
  inv z := by
    induction z using Fin.addCases with
    | left z =>
      rw [Scheme.appendFullCellsScheme_grade_castAdd, Scheme.appendFullCellsScheme_scope_castAdd]
      exact (N.inv z).imp_left fun h ↦ h.trans (Nat.le_succ j)
    | right i => exact .inl (Scheme.appendFullCellsScheme_grade_natAdd _ _ _ i).le

namespace Good

variable {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K : ℕ} {N : SpanLvl S H prof hS j}

/-- **The section of a good level is lawful below `(univ, j + 1)`** at the admissible states of the
grade `j + 1`: below `(univ, j)` it is lawful; a cell of grade `j + 1` has proper scope, below it
the level is the attachment, and there the section is the state. -/
theorem isLawfulBelow_σ_succ (hN : N.Good φ T K B) {P : Fin S.card → Label.{u}}
    (hP : SpanAdm S φ T K (j + 1) P) :
    N.sch.rows.IsLawfulBelow ((univ : Finset (Fin n)), j + 1) fun z ↦ N.σ P z := by
  have hcell (z : Fin N.sch.card)
      (hz : z ∈ N.sch.toCellScheme.below ((univ : Finset (Fin n)), j + 1)) :
      ∃ X, z ∈ N.sch.toCellScheme.below X ∧ N.sch.rows.IsLawfulBelow X fun z ↦ N.σ P z := by
    by_cases hg : N.sch.toCellScheme.grade z ≤ j
    · exact ⟨((univ : Finset (Fin n)), j), ⟨subset_univ _, hg⟩,
        hN.lawful P (hP.mono (Nat.le_succ j))⟩
    · refine ⟨_, CellScheme.mem_below_gradedIndex _ z,
        (hN.oldIff _ ((N.inv z).resolve_left hg) _).mpr ?_⟩
      exact (CellScheme.Rows.isLawfulBelow_congr (w := fun e ↦ P e)
        fun e _ ↦ (hN.literal P (hP.mono (Nat.le_succ j)) e).symm).mp (hP.1.mono hz)
  refine CellScheme.Rows.isLawfulBelow_iff_forall.mpr
    ⟨fun z hz ↦ ?_, fun s hs ↦ ?_, fun s t ht hst hg ↦ ?_⟩
  · obtain ⟨X, hzX, hX⟩ := hcell z hz
    exact (CellScheme.Rows.isLawfulBelow_iff_forall.mp hX).1 z hzX
  · obtain ⟨X, hsX, hX⟩ := hcell s hs
    exact (CellScheme.Rows.isLawfulBelow_iff_forall.mp hX).2.1 s hsX
  · obtain ⟨X, htX, hX⟩ := hcell t ht
    exact (CellScheme.Rows.isLawfulBelow_iff_forall.mp hX).2.2 s t htX hst hg

/-- The row labelling of a state of the catalogue at the grade `j + 1` takes values in
`codeGrid (j + 1) B`. -/
theorem Φ_mem_codeGrid (hN : N.Good φ T K B) (C : Finset (Fin S.card → Label.{u}))
    {R : Fin S.card → Label.{u}} (hR : R ∈ spanCatalogue S φ T K B (j + 1))
    (z : Fin (N.sch.card + C.card)) : N.Φ B C R z ∈ codeGrid (j + 1) B := by
  induction z using Fin.addCases with
  | left e =>
    rw [Φ_castAdd]
    exact hN.mem R ((spanAdm_of_mem hR).mono (Nat.le_succ j))
      ((mem_spanCatalogue ..).mp hR).1 e
  | right i =>
    rw [Φ_natAdd]
    exact grid_subset_codeGrid _ _ (agreementHeight_spec (bot_mem_grid _ _) _ _).1

/-- **The row labelling of a state of `C` is lawful below `(univ, j + 1)`** on the next level,
when `C` lies in the catalogue at the grade `j + 1`.  An old cell lies below its own graded index,
not above `(univ, j + 1)`, where the row labelling is the section, lawful below `(univ, j + 1)`
(`ProcessRank.SpanLvl.Good.isLawfulBelow_σ_succ`).  At the controller of a state `R'` the witness
is the identity with the suppressor equal to the agreement height `κ`, the sections agreeing capped
at `κ` (`ProcessRank.SpanLvl.Good.capAgree`) and the agreement heights comparing by
`Label.agreementHeight_tri`; availability at a new cell is witnessed by the controller of the state
itself, which reads the top of the grid. -/
theorem isLawfulBelow_Φ (hN : N.Good φ T K B) {C : Finset (Fin S.card → Label.{u})}
    (hC : C ⊆ spanCatalogue S φ T K B (j + 1)) {R : Fin S.card → Label.{u}} (hR : R ∈ C) :
    (N.nextSch B C).rows.IsLawfulBelow ((univ : Finset (Fin n)), j + 1)
      fun z ↦ N.Φ B C R z.1 := by
  have hRc := hC hR
  have hRB := ((mem_spanCatalogue ..).mp hRc).1
  have hold := hN.isLawfulBelow_σ_succ (spanAdm_of_mem hRc)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, (C.equivFin.symm i₀).1 = R := ⟨C.equivFin ⟨R, hR⟩, by simp⟩
  have hpart (e : Fin N.sch.card)
      (he : N.sch.toCellScheme.gradedIndex e ≤ ((univ : Finset (Fin n)), j + 1)) :
      (N.nextSch B C).rows.IsLawfulBelow (N.sch.toCellScheme.gradedIndex e)
        fun z ↦ N.Φ B C R z.1 := by
    refine (Scheme.isLawfulBelow_appendFullCells_iff (N.not_le e)).mpr ?_
    exact (CellScheme.Rows.isLawfulBelow_congr (w := fun d ↦ N.σ R d)
      (w' := fun d ↦ N.Φ B C R (Fin.castAdd _ d))
      fun d _ ↦ (Φ_castAdd N C R d).symm).mp (hold.mono he)
  have hcell {e : Fin N.sch.card}
      (he : Fin.castAdd C.card e ∈ (N.nextSch B C).toCellScheme.below
        ((univ : Finset (Fin n)), j + 1)) :
      N.sch.toCellScheme.gradedIndex e ≤ ((univ : Finset (Fin n)), j + 1) ∧
        Fin.castAdd C.card e ∈ (N.nextSch B C).toCellScheme.below
          (N.sch.toCellScheme.gradedIndex e) := by
    have hg : (N.nextSch B C).toCellScheme.gradedIndex (Fin.castAdd C.card e) =
        N.sch.toCellScheme.gradedIndex e :=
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
      rw [Scheme.appendFullCellsScheme_grade_natAdd, Φ_natAdd]
      exact isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid _ _) _ _).1
  · induction s using Fin.addCases with
    | left e =>
      obtain ⟨he, hm⟩ := hcell hs
      exact (CellScheme.Rows.isLawfulBelow_iff_forall.mp (hpart e he)).2.1 _ hm
    | right i =>
      set R' := (C.equivFin.symm i).1
      have hR'c : R' ∈ spanCatalogue S φ T K B (j + 1) := hC (C.equivFin.symm i).2
      set κ := agreementHeight (grid (j + 1) B) R R' with hκ
      have hκm : κ ∈ grid (j + 1) B := (agreementHeight_spec (bot_mem_grid _ _) _ _).1
      have hκv : IsSelfVisible (j + 1) κ := isSelfVisible_of_mem_grid hκm
      refine ⟨constStepSuppressor (j + 1) κ, id, ⟨antitone_constStepSuppressor _ _,
        isSelfVisible_constStepSuppressor hκv, rfl, monotone_id, fun _ _ _ _ _ ↦ rfl⟩,
        fun t ↦ ?_⟩
      have htk : (N.nextSch B C).toCellScheme.grade t ≤ j + 1 := t.2.2.trans
        (congrArg Prod.snd (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i)).le
      rw [Scheme.appendFullCells_row_natAdd, constStepSuppressor_of_le _ htk, id, Φ_natAdd, ← hκ]
      obtain ⟨t, -⟩ := t
      dsimp only
      induction t using Fin.addCases with
      | left z =>
        rw [Φ_castAdd, Φ_castAdd]
        exact hN.capAgree R R' ((spanAdm_of_mem hRc).mono (Nat.le_succ j))
          ((spanAdm_of_mem hR'c).mono (Nat.le_succ j)) hRB κ hκv (Label.isShort_of_mem_grid hκm)
          (agreementHeight_spec (bot_mem_grid _ _) R R').2 z
      | right i' =>
        rw [Φ_natAdd, Φ_natAdd]
        exact agreementHeight_tri (bot_mem_grid _ _) _ _ _
  · induction t using Fin.addCases with
    | left e =>
      obtain ⟨he, hm⟩ := hcell ht
      exact (CellScheme.Rows.isLawfulBelow_iff_forall.mp (hpart e he)).2.2 s _ hm hst hg
    | right i =>
      refine ⟨Fin.natAdd _ i₀, by
        rw [Scheme.appendFullCellsScheme_gradedIndex_natAdd,
          Scheme.appendFullCellsScheme_gradedIndex_natAdd], ?_⟩
      rw [Φ_natAdd, hi₀, agreementHeight_self (gridPoint_mem_grid le_rfl)
        (fun _ hx ↦ le_gridPoint_of_mem_grid hx)]
      exact le_gridPoint_of_mem_codeGrid (hN.Φ_mem_codeGrid C hRc s)

/-- **The next level of a good level on the catalogue is good**, at a grade `j + 1` at most the
arity and a block bound at least twice the number of cells.  The section of an admissible state is
the upper decoder (a witness bounded by `j + 1` sending only `⊥` to `⊥`) of the row labelling of
its orbit code, a state of `C` (`ProcessRank.SpanLvl.Good.isLawfulBelow_Φ`); it reads the state on
the attachment, the row labelling reading the orbit code there; its values lie in the code grid;
and it keeps capped agreement (`Label.min_upperDecoderAt_comp_eq_of_codes`). -/
theorem next (hN : N.Good φ T K B) (hB : 2 * S.card ≤ B) (hj : j + 1 ≤ n)
    {C : Finset (Fin S.card → Label.{u})}
    (hC : ∀ R, R ∈ C ↔ R ∈ spanCatalogue S φ T K B (j + 1)) : (N.next B C).Good φ T K B := by
  have hCs : C ⊆ spanCatalogue S φ T K B (j + 1) := fun R hR ↦ (hC R).mp hR
  have hcB : 2 * Fintype.card (Fin S.card) ≤ B := by simpa using hB
  have hcode {P : Fin S.card → Label.{u}} (hP : SpanAdm S φ T K (j + 1) P) :
      orbitCode (j + 1) P ∈ spanCatalogue S φ T K B (j + 1) :=
    code_mem_of_spanAdm (by omega) hB hP
  have hwf : (N.nextSch B C).IsWellFormed :=
    Scheme.isWellFormed_appendFullCells hN.wf (by omega) hj
  have hcons : (N.nextSch B C).rows.IsConsistent :=
    Scheme.isConsistent_appendFullCells_of_lawfulBelow hN.consistent
      fun i ↦ hN.isLawfulBelow_Φ hCs (C.equivFin.symm i).2
  have hold (X : Finset (Fin n) × ℕ) (hX : X.1 ≠ univ) (w : Fin (N.nextSch B C).card → Label.{u}) :
      ((N.nextSch B C).rows.IsLawfulBelow X fun z ↦ w z) ↔
        S.rows.IsLawfulBelow X fun e ↦ w (Fin.castAdd _ (N.attEmb e)) :=
    (Scheme.isLawfulBelow_appendFullCells_iff (fun h ↦ hX (univ_subset_iff.mp h.1))).trans
      (hN.oldIff X hX fun z ↦ w (Fin.castAdd _ z))
  refine
    { wf := hwf
      consistent := hcons
      oldIff := hold
      lawful := fun P hP ↦ ?_
      literal := fun P hP d ↦ ?_
      mem := fun P hP hPB z ↦ upperDecoderAt_mem_codeGrid_of_mem (by omega) hPB
        (hN.Φ_mem_codeGrid C (hcode hP) z)
      capAgree := fun P P' hP hP' hPB y hv hs ha z ↦ ?_ }
  · change (N.nextSch B C).rows.IsLawfulBelow _ fun z ↦
      upperDecoderAt (j + 1) (j + 1 + 1) B P (N.Φ B C (orbitCode (j + 1) P) z.1)
    exact (hN.isLawfulBelow_Φ hCs ((hC _).mpr (hcode hP))).map_of_apply_eq_bot (fun z ↦ z.2.2)
      (isWitness_upperDecoderAt (w := P) (B := B) (K := j + 2) (by omega))
      (fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot)
  · change upperDecoderAt (j + 1) (j + 1 + 1) B P
      (N.Φ B C (orbitCode (j + 1) P) (Fin.castAdd _ (N.attEmb d))) = P d
    rw [Φ_castAdd, hN.literal _ ((spanAdm_of_mem (hcode hP)).mono (Nat.le_succ j))]
    exact upperDecoderAt_orbitCode d
  · refine min_upperDecoderAt_comp_eq_of_codes (k := j + 1) (K := j + 2) (B := B) (by omega) hv hs
      (fun d ↦ le_gridPoint_of_mem_codeGrid (hPB d)) ha (N.Φ B C) (fun Γ hΓ hΓs hcc z ↦ ?_) z
    induction z using Fin.addCases with
    | left e =>
      rw [Φ_castAdd, Φ_castAdd]
      exact hN.capAgree _ _ ((spanAdm_of_mem (hcode hP)).mono (Nat.le_succ j))
        ((spanAdm_of_mem (hcode hP')).mono (Nat.le_succ j)) (fun e ↦ orbitMap_mem_codeGrid hcB _)
        Γ hΓ hΓs hcc e
    | right i =>
      rw [Φ_natAdd, Φ_natAdd]
      exact min_agreementHeight_eq_of_isShort hΓ hΓs
        (fun e ↦ ⟨orbitMap_mem_codeGrid hcB _, orbitMap_mem_codeGrid hcB _⟩) hcc _

end Good

end SpanLvl

/-! ### The tower of levels -/

section Tower

variable {S : Scheme.{u} n} {H : ℕ} {prof : Q → Fin S.card → ℕ} {hS : S.NoFullOne}

/-- **The tower of levels** from a level at the grade two, on the sets of states `Cs k` at the
grades `k ≥ 3`: the level at the grade `k + 2`. -/
noncomputable def spanTower (L : SpanLvl S H prof hS 2) (B : ℕ)
    (Cs : ℕ → Finset (Fin S.card → Label.{u})) : (k : ℕ) → SpanLvl S H prof hS (k + 2)
  | 0 => L
  | k + 1 => (spanTower L B Cs k).next B (Cs (k + 3))

/-- **The tower is good up to the arity**, from a good level at the grade two, on the catalogues
at all grades, with a block bound at least twice the number of cells. -/
theorem spanTower_good {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K B : ℕ}
    {L : SpanLvl S H prof hS 2} (hL : L.Good φ T K B) (hB : 2 * S.card ≤ B)
    {Cs : ℕ → Finset (Fin S.card → Label.{u})}
    (hCs : ∀ k R, R ∈ Cs k ↔ R ∈ spanCatalogue S φ T K B k) :
    ∀ k, k + 2 ≤ n → (spanTower L B Cs k).Good φ T K B
  | 0, _ => hL
  | k + 1, hk => (spanTower_good hL hB hCs k (by omega)).next hB (by omega) (hCs (k + 3))

end Tower

/-! ### The two four-point tests -/

/-- The initial level of the test with `K = 1`. -/
noncomputable abbrev k1Lvl2 : SpanLvl k2AttachmentBase.{u}.S 8 k1Prof k2AttachmentBase.noFull 2 :=
  initLvl 8 k1Prof k2AttachmentBase.noFull attachment_not_le 16 k1Cat2 k1Sel

/-- The initial level of the test with `K = 2`. -/
noncomputable abbrev k2Lvl2 :
    SpanLvl k2AttachmentBase.{u}.S 8 (rankProf k2AttachmentBase.S 8) k2AttachmentBase.noFull 2 :=
  initLvl 8 (rankProf k2AttachmentBase.S 8) k2AttachmentBase.noFull attachment_not_le 16 k2Cat2
    k2Sel

/-- **The initial level of the test with `K = 1` is good.** -/
theorem k1Lvl2_good : k1Lvl2.{u}.Good attField k1Tops 1 16 :=
  initLvl_good k2AttachmentBase.wf k2AttachmentBase.cons (by decide) k1Prof_le k1_rankTablesLawful
    (by decide) (by decide : 2 * 8 ≤ 16) (fun R ↦ by rw [spanCatalogue_k1_two])
    k1Grade2_controllerHyps.2.1

/-- **The initial level of the test with `K = 2` is good.** -/
theorem k2Lvl2_good : k2Lvl2.{u}.Good attField k2Tops 2 16 :=
  initLvl_good k2AttachmentBase.wf k2AttachmentBase.cons (by decide) (rankProf_le _ _)
    (rankTablesLawful_rankMember _ _) (by decide) (by decide : 2 * 8 ≤ 16)
    (fun R ↦ by rw [spanCatalogue_k2_two]) k2Grade2_controllerHyps.2.1

/-- The grade-three row of the test with `K = 1` is the row labelling over its initial level. -/
theorem k1Phi3_eq {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hR : R ∈ k1Cat3) :
    k1Phi3 R = k1Lvl2.Φ 16 k1Cat3 R := by
  unfold k1Phi3 SpanLvl.Φ
  rw [k1Sec3_eq_gradeThreeSection hR]

/-- **The grade-three scheme of the test with `K = 1` is the level over its initial level.** -/
theorem k1Grade3_eq : k1Grade3.{u} = (k1Lvl2.next 16 k1Cat3).sch :=
  show _ = k1Lvl2.nextSch 16 k1Cat3 from
    Scheme.appendFullCells_congr k1Grade2_eq_controllerAppend fun i z ↦
    (congrFun (k1Phi3_eq (k1Cat3.equivFin.symm i).2) z).trans rfl

/-- The grade-four section of the test with `K = 1` is the section of its grade-three level. -/
theorem k1Sec4_eq {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat4) :
    k1Sec4 P = (k1Lvl2.next 16 k1Cat3).σ P := by
  funext z
  change upperDecoderAt 3 4 16 P (k1Phi3 (orbitCode 3 P) z) =
    upperDecoderAt 3 (2 + 1 + 1) 16 P (k1Lvl2.Φ 16 k1Cat3 (orbitCode 3 P) z)
  rw [k1Phi3_eq (orbitCode_mem_k1Cat3 hP)]

set_option maxRecDepth 20000 in
/-- The grade-four row of the test with `K = 1` is the row labelling over its grade-three level. -/
theorem k1Phi4_eq {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hR : R ∈ k1Cat4) :
    k1Phi4 R = (k1Lvl2.next 16 k1Cat3).Φ 16 k1Cat4 R := by
  unfold k1Phi4 SpanLvl.Φ
  rw [k1Sec4_eq hR]

/-- **The grade-four scheme of the test with `K = 1` is the level over its grade-three level.** -/
theorem k1Grade4_eq : k1Grade4.{u} = ((k1Lvl2.next 16 k1Cat3).next 16 k1Cat4).sch :=
  show _ = (k1Lvl2.next 16 k1Cat3).nextSch 16 k1Cat4 from
    Scheme.appendFullCells_congr k1Grade3_eq fun i z ↦
    (congrFun (k1Phi4_eq (k1Cat4.equivFin.symm i).2) z).trans rfl

/-- The grade-three row of the test with `K = 2` is the row labelling over its initial level. -/
theorem k2Phi3_eq {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hR : R ∈ k2Cat3) :
    k2Phi3 R = k2Lvl2.Φ 16 k2Cat3 R := by
  unfold k2Phi3 SpanLvl.Φ
  rw [k2Sec3_eq_gradeThreeSection hR]

/-- **The grade-three scheme of the test with `K = 2` is the level over its initial level.** -/
theorem k2Grade3_eq : k2Grade3.{u} = (k2Lvl2.next 16 k2Cat3).sch :=
  show _ = k2Lvl2.nextSch 16 k2Cat3 from
    Scheme.appendFullCells_congr k2Grade2_eq_controllerAppend fun i z ↦
    (congrFun (k2Phi3_eq (k2Cat3.equivFin.symm i).2) z).trans rfl

/-- The grade-four section of the test with `K = 2` is the section of its grade-three level. -/
theorem k2Sec4_eq {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k2Cat4) :
    k2Sec4 P = (k2Lvl2.next 16 k2Cat3).σ P := by
  funext z
  change upperDecoderAt 3 4 16 P (k2Phi3 (orbitCode 3 P) z) =
    upperDecoderAt 3 (2 + 1 + 1) 16 P (k2Lvl2.Φ 16 k2Cat3 (orbitCode 3 P) z)
  rw [k2Phi3_eq (orbitCode_mem_k2Cat3 hP)]

set_option maxRecDepth 20000 in
/-- The grade-four row of the test with `K = 2` is the row labelling over its grade-three level. -/
theorem k2Phi4_eq {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hR : R ∈ k2Cat4) :
    k2Phi4 R = (k2Lvl2.next 16 k2Cat3).Φ 16 k2Cat4 R := by
  unfold k2Phi4 SpanLvl.Φ
  rw [k2Sec4_eq hR]

/-- **The grade-four scheme of the test with `K = 2` is the level over its grade-three level.** -/
theorem k2Grade4_eq : k2Grade4.{u} = ((k2Lvl2.next 16 k2Cat3).next 16 k2Cat4).sch :=
  show _ = (k2Lvl2.next 16 k2Cat3).nextSch 16 k2Cat4 from
    Scheme.appendFullCells_congr k2Grade3_eq fun i z ↦
    (congrFun (k2Phi4_eq (k2Cat4.equivFin.symm i).2) z).trans rfl

end VaughtConjecture.ProcessRank
