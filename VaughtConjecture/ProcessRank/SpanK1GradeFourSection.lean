/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1GradeThreeMixedLifts

/-!
# The grade-four catalogue and the sections of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: the grade-four catalogue over the
attachment for the test with `K = 1`, and the section of each of its states on the grade-three
scheme `ProcessRank.k1Grade3`, one grade above `ProcessRank.k1Cat3` and `ProcessRank.k1Sec3`, and
as for `K = 2` (`ProcessRank.k2Cat4`, `ProcessRank.k2Sec4`).

* **The catalogue** (`ProcessRank.k1Cat4`): the states in `codeGrid 4 16`, lawful below
  `(univ, 4)`, self-visible at the grade one, canonical for the orbit code at the grade four, and
  admitted at the grade four for `{c₀, c₀₁}` with `K = 1`.  The code at the grade four of the
  labels `k1Left`, `k1Right` lies in it (`ProcessRank.k1Code4_mem`), and the orbit code at the
  grade three of every state lies in the grade-three catalogue
  (`ProcessRank.orbitCode_mem_k1Cat3`).
* **The section** (`ProcessRank.k1Sec4`) of a state `P`: the upper decoder of `P`, at the grade
  three with cap grade four and block bound `16`, applied to the row of the grade-three controller
  of its orbit code (`ProcessRank.k1Sec4Controller`, `ProcessRank.k1Sec4_eq_rowAt`).  It is lawful
  on the grade-three scheme (`ProcessRank.isLawful_k1Sec4`) and reads the eight attachment values
  of `P` (`ProcessRank.k1Sec4_att`).
* **The row conditions**: the one-member reading through a restricted member
  (`ProcessRank.k1Sec4_readMember`); the shadow, carried through the decoder by monotonicity from
  the grade-three shadow (`ProcessRank.k1Sec4_shadow`); and the domination by the grade-two
  controller of the orbit codes (`ProcessRank.le_k1Sec4_controller`,
  `ProcessRank.k1Sec4_twinAbove`).
* **Capped locality**: the grade-three rows of two grade-three states agree capped at every cap
  short and self-visible at the grade three at which the states agree capped
  (`ProcessRank.min_k1Phi3_eq`, from `ProcessRank.min_k1Sec3_eq_of_isShort`); hence the sections of
  two grade-four states agree capped at their agreement height in `grid 4 16`
  (`ProcessRank.min_k1Sec4_eq`, `ProcessRank.transformsTo_k1Sec4`).

The grade-four cells are not appended here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label
open scoped Ordinal

/-! ### The grade-four catalogue -/

open Classical in
/-- **The grade-four catalogue of the test with `K = 1`**: the states in `codeGrid 4 16`, lawful
below `(univ, 4)` on the attachment, with values self-visible at the grade one, canonical for the
orbit code at the grade four, and admitted at the grade four for `{c₀, c₀₁}` with `K = 1`. -/
@[irreducible] noncomputable def k1Cat4 : Finset (Fin k2AttachmentBase.{u}.S.card → Label.{u}) :=
  (Fintype.piFinset fun _ ↦ codeGrid 4 16).filter fun P ↦
    k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 4) (fun e ↦ P e) ∧
      (∀ e, IsSelfVisible 1 (P e)) ∧ orbitCode 4 P = P ∧
      IsAdmitted k1Tops 1 4 fun x ↦ P (attField x)

theorem mem_k1Cat4 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} :
    P ∈ k1Cat4 ↔ (∀ e, P e ∈ codeGrid 4 16) ∧
      k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 4) (fun e ↦ P e) ∧
      (∀ e, IsSelfVisible 1 (P e)) ∧ orbitCode 4 P = P ∧
      IsAdmitted k1Tops 1 4 fun x ↦ P (attField x) := by
  classical
  unfold k1Cat4
  rw [mem_filter, Fintype.mem_piFinset]

/-- **The orbit code at the grade three of a grade-four state lies in the grade-three
catalogue.** -/
theorem orbitCode_mem_k1Cat3 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat4) :
    orbitCode 3 P ∈ k1Cat3 := by
  obtain ⟨-, hl, hv, -, hA⟩ := mem_k1Cat4.mp hP
  have hl3 := hl.mono (X := ((univ : Finset (Fin 4)), 3)) ⟨subset_rfl, by decide⟩
  refine mem_k1Cat3.mpr ⟨fun e ↦ orbitMap_mem_codeGrid (by decide) _,
    hl3.orbitCode fun d ↦ d.2.2, fun e ↦ isSelfVisible_one_orbitCode (by decide) (hv e),
    orbitCode_orbitCode, ?_⟩
  exact (isAdmitted_iff_of_le_iff (fun _ _ ↦ orbitCode_le_iff) fun _ ↦ orbitCode_eq_bot_iff).mpr
    (hA.mono (by decide))

/-- The labels `k1Left`, `k1Right` of the attachment are admitted at the grade four. -/
theorem isAdmitted_four_k1AttLabel :
    IsAdmitted k1Tops 1 4 fun x ↦ k1AttLabel.{u} (attField x) := by
  intro _ _ d hd
  rcases hd with rfl | rfl <;> rfl

/-- The **code at the grade four of the attachment labels**. -/
noncomputable def k1Code4 : Fin k2AttachmentBase.{u}.S.card → Label.{u} :=
  orbitCode 4 fun e ↦ k1AttLabel e

/-- **The code at the grade four of the attachment labels lies in the grade-four catalogue.** -/
theorem k1Code4_mem : k1Code4.{u} ∈ k1Cat4 := by
  have hl : k2AttachmentBase.{u}.S.rows.IsLawful fun e ↦ k1AttLabel e := isLawful_k1AttLabel
  refine mem_k1Cat4.mpr ⟨fun e ↦ orbitMap_mem_codeGrid (by decide) _,
    (hl.isLawfulBelow _).orbitCode fun d ↦ d.2.2, fun e ↦ isSelfVisible_one_orbitCode (by decide)
      (k2AttachmentBase.isSelfVisible_one_of_isLawful hl e), orbitCode_orbitCode, ?_⟩
  exact (isAdmitted_iff_of_le_iff (fun _ _ ↦ orbitCode_le_iff) fun _ ↦ orbitCode_eq_bot_iff).mpr
    isAdmitted_four_k1AttLabel

/-! ### The section of a grade-four state -/

/-- **The section of a grade-four state** on the grade-three scheme: the upper decoder of the
state, at the grade three with cap grade four and block bound `16`, applied to the grade-three row
of its orbit code at the grade three. -/
noncomputable def k1Sec4 (P : Fin k2AttachmentBase.{u}.S.card → Label.{u})
    (z : Fin k1Grade3.{u}.card) : Label.{u} :=
  upperDecoderAt 3 4 16 P (k1Phi3 (orbitCode 3 P) z)

/-- **The section of a grade-four state is lawful on the grade-three scheme.** -/
theorem isLawful_k1Sec4 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat4) :
    k1Grade3.{u}.rows.IsLawful (k1Sec4 P) :=
  (isLawful_k1Phi3 (orbitCode_mem_k1Cat3 hP)).map_of_apply_eq_bot k1Grade3_grade_le
    (isWitness_upperDecoderAt (by decide)) fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot

/-- **The section reads the state on the attachment**, all eight cells. -/
theorem k1Sec4_att {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat4)
    (e : Fin k2AttachmentBase.{u}.S.card) : k1Sec4 P (k1Att3 e) = P e := by
  unfold k1Sec4
  rw [k1Phi3_castAdd, k1Sec3_att (orbitCode_mem_k1Cat3 hP) e]
  exact upperDecoderAt_orbitCode e

/-- The grade-three controller of the orbit code at the grade three of a grade-four state. -/
noncomputable def k1Sec4Controller {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : P ∈ k1Cat4) : Fin k1Grade3.{u}.card :=
  Fin.natAdd _ (k1Cat3.equivFin ⟨orbitCode 3 P, orbitCode_mem_k1Cat3 hP⟩)

/-- **The section is the decoded row of the grade-three controller of the orbit code.** -/
theorem k1Sec4_eq_rowAt {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat4)
    (z : Fin k1Grade3.{u}.card) :
    k1Sec4 P z = upperDecoderAt 3 4 16 P (k1Grade3.{u}.rowAt (k1Sec4Controller hP) z) := by
  unfold k1Sec4Controller k1Sec4
  rw [k1Grade3_rowAt_natAdd, Equiv.symm_apply_apply]

/-! ### The row conditions across the grades -/

/-- **The one-member reading of the section**: the section reads the ladder points and the
attachment cells through one restricted member and one monotone table with `⊥` at `0`, the
decoded table of the section of the orbit code (`ProcessRank.k1Sec3_readMember`). -/
theorem k1Sec4_readMember {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat4) :
    ∃ (b : K1Member.{u}) (Φ : ℕ → Label.{u}), Monotone Φ ∧ Φ 0 = ⊥ ∧
      (∀ v, k1Sec4 P (k1Lad3 v) =
        Φ (ladderIndex 8 k1Prof Prod.fst (Scheme.ladderCeil k1Prof) b v)) ∧
      ∀ e, k1Sec4 P (k1Att3 e) = Φ (k1Prof b e) := by
  obtain ⟨b, Φ, hΦ, hΦ0, hl, ha⟩ := k1Sec3_readMember (orbitCode_mem_k1Cat3 hP)
  have hw := isWitness_upperDecoderAt (k := 3) (K := 4) (B := 16) (w := P) (by decide)
  refine ⟨b, upperDecoderAt 3 4 16 P ∘ Φ, hw.monotone.comp hΦ,
    by rw [Function.comp_apply, hΦ0, hw.map_bot], fun v ↦ ?_, fun e ↦ ?_⟩
  · unfold k1Sec4
    rw [k1Phi3_castAdd, hl]
    rfl
  · unfold k1Sec4
    rw [k1Phi3_castAdd, ha]
    rfl

/-- **The cross-grade shadow**: for a cell `u` of full scope of the grade-three scheme at a grade
`k` with `2 ≤ k ≤ 4` and an attachment cell `e` of grade `k`, a ladder point `v` is read by `u` as
`e`, and by the section as `e` at the cap read by the section at `u`.  The attachment cells have
grade at most two, so `k = 2`; the grade-three controller of the orbit code has the shadow
(`ProcessRank.k1Grade3_hshadow`), and the monotone decoder keeps it. -/
theorem k1Sec4_shadow {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat4) :
    ∀ (u : Fin k1Grade3.{u}.card) k,
      k1Grade3.{u}.toCellScheme.gradedIndex u = ((univ : Finset (Fin 4)), k) → 2 ≤ k → k ≤ 4 →
      ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e = k → ∃ v,
        k1Grade3.{u}.rowAt u (k1Lad3 v) = k1Grade3.{u}.rowAt u (k1Att3 e) ∧
        min (k1Sec4 P (k1Lad3 v)) (k1Sec4 P u) = min (k1Sec4 P (k1Att3 e)) (k1Sec4 P u) := by
  intro u k hu hk2 _ e he
  obtain rfl : k = 2 := le_antisymm (he ▸ k2Att_grade_le e) hk2
  obtain ⟨v, h1, h2⟩ := k1Grade3_hshadow (k1Sec4Controller hP) u 3 2
    (k1Grade3_gradedIndex_natAdd _) hu hk2 (by decide) e he
  refine ⟨v, h1, ?_⟩
  have hm := (isWitness_upperDecoderAt (k := 3) (K := 4) (B := 16) (w := P) (by decide)).monotone
  simp only [k1Sec4_eq_rowAt hP, ← hm.map_min, h2]

/-- **Controller domination**: the old grade-two controller of the orbit code at the grade two of
the orbit code at the grade three of a grade-four state is read by the section of the state at
least the state at every attachment cell. -/
theorem le_k1Sec4_controller {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat4)
    (e : Fin k2AttachmentBase.{u}.S.card) :
    P e ≤ k1Sec4 P (Fin.castAdd _ (k1Sec3Controller (orbitCode_mem_k1Cat3 hP))) := by
  have hC := orbitCode_mem_k1Cat3 hP
  rw [← k1Sec4_att hP e]
  unfold k1Sec4
  rw [k1Phi3_castAdd, k1Phi3_castAdd, k1Sec3_att hC e]
  exact (isWitness_upperDecoderAt (k := 3) (K := 4) (B := 16) (w := P) (by decide)).monotone
    (le_k1Sec3_controller hC e)

/-- **Controller domination at a grade**: at every grade `k` with `2 ≤ k ≤ 4` and every attachment
cell `e` of grade `k`, a cell of full scope at the grade `k` is read by the section at least as
`e`.  The attachment has no cell of grade above two, so `k = 2`, and the cell is the old grade-two
controller of `ProcessRank.le_k1Sec4_controller`. -/
theorem k1Sec4_twinAbove {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat4) :
    ∀ k, 2 ≤ k → k ≤ 4 → ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e = k →
      ∃ et, k1Grade3.{u}.toCellScheme.gradedIndex et = ((univ : Finset (Fin 4)), k) ∧
        k1Sec4 P (k1Att3 e) ≤ k1Sec4 P et := by
  intro k hk2 _ e he
  obtain rfl : k = 2 := le_antisymm (he ▸ k2Att_grade_le e) hk2
  refine ⟨Fin.castAdd _ (k1Sec3Controller (orbitCode_mem_k1Cat3 hP)),
    (k1Grade3_gradedIndex_castAdd _).trans (k1Grade2_gradedIndex_natAdd _), ?_⟩
  rw [k1Sec4_att hP e]
  exact le_k1Sec4_controller hP e

/-! ### Capped locality of two sections -/

/-- **Locality of the grade-three rows**: for a cap `y` short and self-visible at the grade three,
two grade-three catalogue states agreeing capped at `y` have rows agreeing capped at `y` on every
cell of the grade-three scheme (the sections by `ProcessRank.min_k1Sec3_eq_of_isShort`, the
agreement heights by `min_agreementHeight_eq_of_isShort`). -/
theorem min_k1Phi3_eq {P Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : P ∈ k1Cat3) (hQ : Q ∈ k1Cat3) {y : Label.{u}} (hv : IsSelfVisible 3 y)
    (hs : IsShort 3 y) (ha : ∀ d, min (P d) y = min (Q d) y)
    (z : Fin (k1Grade2.{u}.card + k1Cat3.{u}.card)) :
    min (k1Phi3 P z) y = min (k1Phi3 Q z) y := by
  induction z using Fin.addCases with
  | left w =>
    rw [k1Phi3_castAdd, k1Phi3_castAdd]
    exact min_k1Sec3_eq_of_isShort hP hQ hv hs ha w
  | right i =>
    rw [k1Phi3_natAdd, k1Phi3_natAdd]
    exact min_agreementHeight_eq_of_isShort hv hs
      (fun e ↦ ⟨(mem_k1Cat3.mp hP).1 e, (mem_k1Cat3.mp hQ).1 e⟩) ha _

/-- **Capped locality of two grade-four sections**: the sections of two grade-four states agree on
every cell of the grade-three scheme after capping at the agreement height of the states in
`grid 4 16`; the two decoders stay distinct (`min_upperDecoderAt_comp_eq_of_codes`). -/
theorem min_k1Sec4_eq {P Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat4)
    (hQ : Q ∈ k1Cat4) (z : Fin k1Grade3.{u}.card) :
    min (k1Sec4 P z) (agreementHeight (grid 4 16) P Q) =
      min (k1Sec4 Q z) (agreementHeight (grid 4 16) P Q) := by
  have hκ := agreementHeight_spec (bot_mem_grid 4 16) P Q
  exact min_upperDecoderAt_comp_eq_of_codes (k := 3) (K := 4) (B := 16) (by decide)
    (isSelfVisible_of_mem_grid hκ.1) (isShort_of_mem_codeGrid (grid_subset_codeGrid _ _ hκ.1))
    (fun d ↦ le_gridPoint_of_mem_codeGrid ((mem_k1Cat4.mp hP).1 d)) hκ.2 k1Phi3
    (fun _ hv hs ha z' ↦
      min_k1Phi3_eq (orbitCode_mem_k1Cat3 hP) (orbitCode_mem_k1Cat3 hQ) hv hs ha z') z

/-- **The section of one grade-four state transforms to that of another** capped at their
agreement height, by the identity with the suppressor equal to that height. -/
theorem transformsTo_k1Sec4 {P Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : P ∈ k1Cat4) (hQ : Q ∈ k1Cat4) :
    TransformsTo (fun d : Fin k1Grade3.{u}.card ↦ k1Grade3.{u}.toCellScheme.grade d) (k1Sec4 Q)
      (fun d ↦ min (k1Sec4 P d) (agreementHeight (grid 4 16) P Q)) := by
  have hv : IsSelfVisible 4 (agreementHeight (grid 4 16) P Q) :=
    isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid 4 16) P Q).1
  refine ⟨constStepSuppressor 4 (agreementHeight (grid 4 16) P Q), id,
    ⟨antitone_constStepSuppressor _ _, isSelfVisible_constStepSuppressor hv, rfl, monotone_id,
      fun _ _ _ _ _ ↦ rfl⟩, fun d ↦ ?_⟩
  rw [constStepSuppressor_of_le _ ((k1Grade3_grade_le d).trans (by decide)), id]
  exact min_k1Sec4_eq hP hQ d

end VaughtConjecture.ProcessRank
