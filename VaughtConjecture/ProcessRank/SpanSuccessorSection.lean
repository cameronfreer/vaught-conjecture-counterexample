/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanGradeTwoAppend

/-!
# The section of a successor grade, for an arbitrary ladder

Process rank `ω₁`, toward the span of mutual forcing: the section of a state at the grade `j + 1`
on a scheme whose controllers at the grade `j` have rows given by a row labelling of the states,
and its instance at the grade three over the grade-two controllers appended to an arbitrary ladder
base (`ProcessRank.controllerAppend`).

* **The successor section** (`ProcessRank.successorSection j B Φ P`): the upper decoder of the
  state `P`, at the grade `j` with cap grade `j + 1` and block bound `B`, applied to the row
  labelling `Φ` of the orbit code of `P` at the grade `j`.
* **The row labelling of the grade-two controllers** (`ProcessRank.controllerRow`): the row
  `ProcessRank.controllerPhi` of a state of the set `C`, and `⊥` at the other states.
* **Descent** (`ProcessRank.orbitCode_mem_of_spanCatalogue_three`): the orbit code at the grade two
  of a state of the catalogue at the grade three lies in `C` when `C` contains the catalogue at the
  grade two (`ProcessRank.code_mem_spanCatalogue_of_le`).
* **The attachment values** (`ProcessRank.gradeThreeSection_att`): the section reads the state on
  every cell of the base scheme, whatever its grade.  The row labelling reads the orbit code of the
  state on every cell of the base scheme, also on the cells of grade three or more, which no
  grade-two controller sees; the upper decoder reads the code back.
* **Lawfulness below `(univ, 3)`** (`ProcessRank.isLawfulBelow_gradeThreeSection`), with no grade
  bound on the base scheme: below `(univ, 2)` the section is the decoded row of a grade-two
  controller, lawful there (`ProcessRank.isLawfulBelow_controllerPhi`); a cell of grade three lies
  in the base scheme with proper scope, and below its graded index only cells of the base scheme
  lie, where the section is the state, lawful below `(univ, 3)`.
* **Capped agreement** (`ProcessRank.min_gradeThreeSection_eq_of_isShort`) at every cap
  self-visible and short at the grade three, through the capped agreement of the grade-two rows at
  the caps short at the grade two (`ProcessRank.min_controllerRow_eq`).
* **The two four-point tests** (`ProcessRank.k1Sec3_eq_gradeThreeSection`,
  `ProcessRank.k2Sec3_eq_gradeThreeSection`): at the states of their grade-three catalogues, the
  sections of the tests are the grade-three sections over their grade-two schemes.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Label Finset Scheme

/-! ### The successor section -/

/-- **The section of a state at the grade `j + 1`**: the upper decoder of `P`, at the grade `j` with
cap grade `j + 1` and block bound `B`, applied to the row labelling `Φ` of the orbit code of `P` at
the grade `j`. -/
noncomputable def successorSection {ι κ : Type*} [Fintype ι] (j B : ℕ)
    (Φ : (ι → Label.{u}) → κ → Label.{u}) (P : ι → Label.{u}) (z : κ) : Label.{u} :=
  upperDecoderAt j (j + 1) B P (Φ (orbitCode j P) z)

section GradeThree

variable {n : ℕ} {S : Scheme.{u} n} {Q : Type} [Fintype Q] {H : ℕ} {prof : Q → Fin S.card → ℕ}
  {B : ℕ} {C : Finset (Fin S.card → Label.{u})} {sel : C → Q}

open Classical in
variable (H prof B C sel) in
/-- **The row labelling of the grade-two controllers**: the row of the controller of a state of
`C`, and `⊥` at the other states. -/
noncomputable def controllerRow (R : Fin S.card → Label.{u}) :
    Fin (S.card + ladderCard S Q H + C.card) → Label.{u} :=
  if h : R ∈ C then controllerPhi H prof B C sel ⟨R, h⟩ else fun _ ↦ ⊥

theorem controllerRow_of_mem {R : Fin S.card → Label.{u}} (hR : R ∈ C) :
    controllerRow H prof B C sel R = controllerPhi H prof B C sel ⟨R, hR⟩ :=
  dite_eq_left hR

variable (H prof B C sel) in
/-- **The section of a state at the grade three** over the grade-two controllers. -/
noncomputable abbrev gradeThreeSection (P : Fin S.card → Label.{u}) :
    Fin (S.card + ladderCard S Q H + C.card) → Label.{u} :=
  successorSection 2 B (controllerRow H prof B C sel) P

/-- **Descent**: when `C` contains the catalogue at the grade two and `2 · |S| ≤ B`, the orbit code
at the grade two of a state of the catalogue at the grade three lies in `C`. -/
theorem orbitCode_mem_of_spanCatalogue_three {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι}
    {K : ℕ} (hB : 2 * S.card ≤ B) (hC2 : spanCatalogue S φ T K B 2 ⊆ C)
    {P : Fin S.card → Label.{u}} (hP : P ∈ spanCatalogue S φ T K B 3) : orbitCode 2 P ∈ C :=
  hC2 (code_mem_spanCatalogue_of_le S φ T K B (by decide) (by decide) hB hP)

/-- **The section reads the state on every cell of the base scheme**, of any grade, when the orbit
code at the grade two of the state lies in `C`. -/
theorem gradeThreeSection_att {P : Fin S.card → Label.{u}} (hPC : orbitCode 2 P ∈ C)
    (e : Fin S.card) :
    gradeThreeSection H prof B C sel P (Fin.castAdd _ (Fin.castAdd _ e)) = P e := by
  unfold gradeThreeSection successorSection
  rw [controllerRow_of_mem hPC, controllerPhi_castAdd]
  unfold profileRow
  rw [Fin.append_left]
  exact upperDecoderAt_orbitCode e

variable {hS : S.NoFullOne}
  {hS2 : ∀ d, ¬ ((univ : Finset (Fin n)), 2) ≤ S.toCellScheme.gradedIndex d}

/-- **The cells above the grade two have proper scope**: a cell of the appended scheme of grade
more than two is a cell of the base scheme, of proper scope. -/
theorem controllerAppend_scope_ne_univ (z : Fin (controllerAppend H prof hS hS2 B C sel).card)
    (hz : ¬ (controllerAppend H prof hS hS2 B C sel).toCellScheme.grade z ≤ 2) :
    (controllerAppend H prof hS hS2 B C sel).toCellScheme.scope z ≠ univ := by
  induction z using Fin.addCases with
  | left z =>
    induction z using Fin.addCases with
    | left e =>
      have hg : (controllerAppend H prof hS hS2 B C sel).toCellScheme.gradedIndex
          (Fin.castAdd _ (Fin.castAdd _ e)) = S.toCellScheme.gradedIndex e :=
        (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
          (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ e)
      intro hu
      refine hS e ⟨?_, ?_⟩
      · rw [← hg]
        exact hu.ge
      · rw [← hg]
        change 1 ≤ (controllerAppend H prof hS hS2 B C sel).toCellScheme.grade _
        omega
    | right j =>
      have hg : (controllerAppend H prof hS hS2 B C sel).toCellScheme.gradedIndex
          (Fin.castAdd _ (Fin.natAdd _ j)) = ((univ : Finset (Fin n)), 1) :=
        (Scheme.appendFullCellsScheme_gradedIndex_castAdd _ _ _ _).trans
          (Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ j)
      exact absurd (le_trans (congrArg Prod.snd hg).le (show (1 : ℕ) ≤ 2 by decide)) hz
  | right i =>
    have hg : (controllerAppend H prof hS hS2 B C sel).toCellScheme.gradedIndex
        (Fin.natAdd _ i) = ((univ : Finset (Fin n)), 2) :=
      Scheme.appendFullCellsScheme_gradedIndex_natAdd _ _ _ i
    exact absurd (congrArg Prod.snd hg).le hz

/-- **The section of a state at the grade three is lawful below `(univ, 3)`** on the grade-two
scheme, with no grade bound on the base scheme, for a state of the catalogue at the grade three
whose orbit code at the grade two lies in `C`.  Below `(univ, 2)` it is the upper decoder (a
witness bounded by the grade two sending only `⊥` to `⊥`) of the row of the controller of the
orbit code (`ProcessRank.isLawfulBelow_controllerPhi`).  A cell of grade three is a cell of the
base scheme of proper scope (`ProcessRank.controllerAppend_scope_ne_univ`); below its graded index
lie only cells of the base scheme (`Scheme.isLawfulBelow_appendFullCells_iff`, twice), where the
section is the state (`ProcessRank.gradeThreeSection_att`), lawful below `(univ, 3)`. -/
theorem isLawfulBelow_gradeThreeSection {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K : ℕ}
    (hwf : S.IsWellFormed) (hH : 0 < H) (hprof : ∀ a d, prof a d ≤ H)
    (hC : C ⊆ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d) {P : Fin S.card → Label.{u}}
    (hP : P ∈ spanCatalogue S φ T K B 3) (hPC : orbitCode 2 P ∈ C) :
    (controllerAppend H prof hS hS2 B C sel).rows.IsLawfulBelow ((univ : Finset (Fin n)), 3)
      fun z ↦ gradeThreeSection H prof B C sel P z := by
  obtain ⟨-, hPl, -, -, -⟩ := (mem_spanCatalogue ..).mp hP
  have hlow : (controllerAppend H prof hS hS2 B C sel).rows.IsLawfulBelow
      ((univ : Finset (Fin n)), 2) fun z ↦ gradeThreeSection H prof B C sel P z := by
    have h := (isLawfulBelow_controllerPhi (hS := hS) (hS2 := hS2) hwf hH hprof hC hsel
      ⟨_, hPC⟩).map_of_apply_eq_bot (fun z ↦ z.2.2)
        (isWitness_upperDecoderAt (w := P) (B := B) (K := 3) (by decide : 2 ≤ 3))
        (fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot)
    unfold gradeThreeSection successorSection
    rw [controllerRow_of_mem hPC]
    exact h
  have hhigh (X : Finset (Fin n) × ℕ) (hX1 : X.1 ≠ univ)
      (hX3 : X ≤ ((univ : Finset (Fin n)), 3)) :
      (controllerAppend H prof hS hS2 B C sel).rows.IsLawfulBelow X
        fun z ↦ gradeThreeSection H prof B C sel P z := by
    have hnot (k : ℕ) : ¬ ((univ : Finset (Fin n)), k) ≤ X :=
      fun h ↦ hX1 (univ_subset_iff.mp h.1)
    refine (Scheme.isLawfulBelow_appendFullCells_iff (hnot 2)).mpr
      ((Scheme.isLawfulBelow_appendFullCells_iff (S := S) (k := 1) (M := ladderCard S Q H)
        (r := baseRow H prof) (h := hS) (hnot 1)
        (v := fun d ↦ gradeThreeSection H prof B C sel P (Fin.castAdd _ d))).mpr ?_)
    exact (CellScheme.Rows.isLawfulBelow_congr (w := fun d ↦ P d)
      fun d _ ↦ (gradeThreeSection_att hPC d).symm).mp (hPl.mono hX3)
  have hcell (z : Fin (controllerAppend H prof hS hS2 B C sel).card)
      (hz : z ∈ (controllerAppend H prof hS hS2 B C sel).toCellScheme.below
        ((univ : Finset (Fin n)), 3)) :
      ∃ X, z ∈ (controllerAppend H prof hS hS2 B C sel).toCellScheme.below X ∧
        (controllerAppend H prof hS hS2 B C sel).rows.IsLawfulBelow X
          fun z ↦ gradeThreeSection H prof B C sel P z := by
    by_cases h2 : (controllerAppend H prof hS hS2 B C sel).toCellScheme.grade z ≤ 2
    · exact ⟨((univ : Finset (Fin n)), 2), ⟨subset_univ _, h2⟩, hlow⟩
    · exact ⟨_, CellScheme.mem_below_gradedIndex _ z,
        hhigh _ (controllerAppend_scope_ne_univ z h2) hz⟩
  refine CellScheme.Rows.isLawfulBelow_iff_forall.mpr
    ⟨fun z hz ↦ ?_, fun s hs ↦ ?_, fun s t ht hst hg ↦ ?_⟩
  · obtain ⟨X, hzX, hX⟩ := hcell z hz
    exact (CellScheme.Rows.isLawfulBelow_iff_forall.mp hX).1 z hzX
  · obtain ⟨X, hsX, hX⟩ := hcell s hs
    exact (CellScheme.Rows.isLawfulBelow_iff_forall.mp hX).2.1 s hsX
  · obtain ⟨X, htX, hX⟩ := hcell t ht
    exact (CellScheme.Rows.isLawfulBelow_iff_forall.mp hX).2.2 s t htX hst hg

/-! ### Capped agreement -/

/-- **Capped agreement of the grade-two rows**: for a cap `y` self-visible and short at the grade
two, two states of `C` agreeing capped at `y` have rows agreeing capped at `y`; on the ladder by the
capped agreement of profile rows (`ProcessRank.min_profileRow_eq`), at the new cells by
`Label.min_agreementHeight_eq_of_isShort`. -/
theorem min_controllerRow_eq {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι} {K : ℕ}
    (hprof : ∀ a d, prof a d ≤ H) (hC : C ⊆ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d) {R R' : Fin S.card → Label.{u}}
    (hR : R ∈ C) (hR' : R' ∈ C) {y : Label.{u}} (hv : IsSelfVisible 2 y) (hs : IsShort 2 y)
    (ha : ∀ d, min (R d) y = min (R' d) y) (z : Fin (S.card + ladderCard S Q H + C.card)) :
    min (controllerRow H prof B C sel R z) y = min (controllerRow H prof B C sel R' z) y := by
  rw [controllerRow_of_mem hR, controllerRow_of_mem hR']
  induction z using Fin.addCases with
  | left t =>
    rw [controllerPhi_castAdd, controllerPhi_castAdd]
    by_cases h0 : y = ⊥
    · rw [h0, min_bot_right, min_bot_right]
    exact min_profileRow_eq prof hprof (hsel ⟨R', hR'⟩) (hsel ⟨R, hR⟩) h0 (hv.mono (by decide))
      ha t
  | right i =>
    rw [controllerPhi_natAdd, controllerPhi_natAdd]
    exact min_agreementHeight_eq_of_isShort hv hs
      (fun e ↦ ⟨((mem_spanCatalogue ..).mp (hC hR)).1 e,
        ((mem_spanCatalogue ..).mp (hC hR')).1 e⟩) ha _

/-- **Capped agreement of the sections at the grade three**: for a cap `y` self-visible and short at
the grade three, two states of the catalogue at the grade three agreeing capped at `y`, with orbit
codes at the grade two in `C`, have sections agreeing capped at `y` on every cell.  Each section
decodes with the upper decoder of its own state (`Label.min_upperDecoderAt_comp_eq_of_codes`). -/
theorem min_gradeThreeSection_eq_of_isShort {ι : Type*} {φ : ι ⊕ ι → Fin S.card} {T : Set ι}
    {K : ℕ} (hprof : ∀ a d, prof a d ≤ H) (hC : C ⊆ spanCatalogue S φ T K B 2)
    (hsel : ∀ (R : C) d, prof (sel R) d = rankVector R.1 d) {P P' : Fin S.card → Label.{u}}
    (hP : P ∈ spanCatalogue S φ T K B 3) (hPC : orbitCode 2 P ∈ C) (hP'C : orbitCode 2 P' ∈ C)
    {y : Label.{u}} (hv : IsSelfVisible 3 y) (hs : IsShort 3 y)
    (ha : ∀ d, min (P d) y = min (P' d) y) (z : Fin (S.card + ladderCard S Q H + C.card)) :
    min (upperDecoderAt 2 3 B P (controllerRow H prof B C sel (orbitCode 2 P) z)) y =
      min (upperDecoderAt 2 3 B P' (controllerRow H prof B C sel (orbitCode 2 P') z)) y :=
  min_upperDecoderAt_comp_eq_of_codes (k := 2) (K := 3) (B := B) (by decide) hv hs
    (fun d ↦ le_gridPoint_of_mem_codeGrid (((mem_spanCatalogue ..).mp hP).1 d)) ha
    (controllerRow H prof B C sel)
    (fun _ hv' hs' ha' z' ↦ min_controllerRow_eq hprof hC hsel hPC hP'C hv' hs' ha' z') z

end GradeThree

/-! ### The two four-point tests -/

/-- The row of a grade-two catalogue state of the test with `K = 1` is its row labelling over the
grade-two controllers. -/
theorem k1Phi_eq_controllerRow {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ k1Cat2) : k1Phi R = controllerRow 8 k1Prof 16 k1Cat2 k1Sel R := by
  rw [controllerRow_of_mem hR]
  unfold k1Phi controllerPhi
  rw [k1ControllerRow_eq_profileRow hR]
  rfl

/-- The row of a grade-two catalogue state of the test with `K = 2` is its row labelling over the
grade-two controllers. -/
theorem k2Phi_eq_controllerRow {R : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hR : R ∈ k2Cat2) :
    k2Phi R = controllerRow 8 (rankProf k2AttachmentBase.S 8) 16 k2Cat2 k2Sel R := by
  rw [controllerRow_of_mem hR]
  unfold k2Phi controllerPhi
  rw [k2ControllerRow_eq_profileRow hR]
  rfl

/-- **The section of a grade-three state of the test with `K = 1` is its grade-three section.** -/
theorem k1Sec3_eq_gradeThreeSection {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : P ∈ k1Cat3) : k1Sec3 P = gradeThreeSection 8 k1Prof 16 k1Cat2 k1Sel P := by
  funext z
  unfold k1Sec3 gradeThreeSection successorSection
  rw [k1Phi_eq_controllerRow (orbitCode_mem_k1Cat2 hP)]

/-- **The section of a grade-three state of the test with `K = 2` is its grade-three section.** -/
theorem k2Sec3_eq_gradeThreeSection {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : P ∈ k2Cat3) :
    k2Sec3 P = gradeThreeSection 8 (rankProf k2AttachmentBase.S 8) 16 k2Cat2 k2Sel P := by
  funext z
  unfold k2Sec3 gradeThreeSection successorSection
  rw [k2Phi_eq_controllerRow (orbitCode_mem_k2Cat2 hP)]

end VaughtConjecture.ProcessRank
