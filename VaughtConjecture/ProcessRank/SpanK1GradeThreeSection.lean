/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1GradeTwoMixedLifts

/-!
# The grade-three catalogue and the sections of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: the grade-three catalogue over the
attachment for the test with `K = 1`, and the section of each of its states on the grade-two scheme
`ProcessRank.k1Grade2`, as for `K = 2` (`ProcessRank.k2Cat3`, `ProcessRank.k2Sec3`).

* **The catalogue** (`ProcessRank.k1Cat3`): the states in `codeGrid 3 16`, lawful below
  `(univ, 3)`, self-visible at the grade one, canonical for the orbit code at the grade three, and
  admitted at the grade three for `{c₀, c₀₁}` with `K = 1`.  The code at the grade three of the
  labels `k1Left`, `k1Right` lies in it (`ProcessRank.k1Code3_mem`), and the orbit code at the grade
  two of every state lies in the grade-two catalogue (`ProcessRank.orbitCode_mem_k1Cat2`).
* **The section** (`ProcessRank.k1Sec3`) of a state `P`: the upper decoder of `P`, at the grade two
  with cap grade three and block bound `16`, applied to the row of the grade-two controller of its
  orbit code (`ProcessRank.k1Sec3Controller`, `ProcessRank.k1Sec3_eq_rowAt`).  It is lawful on the
  grade-two scheme (`ProcessRank.isLawful_k1Sec3`) and reads the eight attachment values of `P`
  (`ProcessRank.k1Sec3_att`).
* **The row conditions**: the one-member reading through a restricted member
  (`ProcessRank.k1Sec3_readMember`); the shadow, carried through the decoder by monotonicity from
  the common shadow of the grade-two controllers (`ProcessRank.k1Sec3_shadow`); and the domination
  by the controller of the orbit code (`ProcessRank.le_k1Sec3_controller`,
  `ProcessRank.k1Sec3_twinAbove`).

The grade-three cells are not appended here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label
open scoped Ordinal

/-! ### The grade-three catalogue -/

open Classical in
/-- **The grade-three catalogue of the test with `K = 1`**: the states in `codeGrid 3 16`, lawful
below `(univ, 3)` on the attachment, with values self-visible at the grade one, canonical for the
orbit code at the grade three, and admitted at the grade three for `{c₀, c₀₁}` with `K = 1`. -/
@[irreducible] noncomputable def k1Cat3 : Finset (Fin k2AttachmentBase.{u}.S.card → Label.{u}) :=
  (Fintype.piFinset fun _ ↦ codeGrid 3 16).filter fun P ↦
    k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 3) (fun e ↦ P e) ∧
      (∀ e, IsSelfVisible 1 (P e)) ∧ orbitCode 3 P = P ∧
      IsAdmitted k1Tops 1 3 fun x ↦ P (attField x)

theorem mem_k1Cat3 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} :
    P ∈ k1Cat3 ↔ (∀ e, P e ∈ codeGrid 3 16) ∧
      k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 3) (fun e ↦ P e) ∧
      (∀ e, IsSelfVisible 1 (P e)) ∧ orbitCode 3 P = P ∧
      IsAdmitted k1Tops 1 3 fun x ↦ P (attField x) := by
  classical
  unfold k1Cat3
  rw [mem_filter, Fintype.mem_piFinset]

/-- **The orbit code at the grade two of a grade-three state lies in the grade-two catalogue.** -/
theorem orbitCode_mem_k1Cat2 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat3) :
    orbitCode 2 P ∈ k1Cat2 := by
  obtain ⟨-, hl, hv, -, hA⟩ := mem_k1Cat3.mp hP
  have hl2 := hl.mono (X := ((univ : Finset (Fin 4)), 2)) ⟨subset_rfl, by decide⟩
  refine mem_k1Cat2.mpr ⟨fun e ↦ orbitMap_mem_codeGrid (by decide) _,
    hl2.orbitCode fun d ↦ d.2.2, fun e ↦ isSelfVisible_one_orbitCode (by decide) (hv e),
    orbitCode_orbitCode, ?_⟩
  exact (isAdmitted_iff_of_le_iff (fun _ _ ↦ orbitCode_le_iff) fun _ ↦ orbitCode_eq_bot_iff).mpr
    (hA.mono (by decide))

/-- The labels `k1Left`, `k1Right` of the attachment are admitted at the grade three. -/
theorem isAdmitted_three_k1AttLabel :
    IsAdmitted k1Tops 1 3 fun x ↦ k1AttLabel.{u} (attField x) := by
  intro _ _ d hd
  rcases hd with rfl | rfl <;> rfl

/-- The **code at the grade three of the attachment labels**. -/
noncomputable def k1Code3 : Fin k2AttachmentBase.{u}.S.card → Label.{u} :=
  orbitCode 3 fun e ↦ k1AttLabel e

/-- **The code at the grade three of the attachment labels lies in the grade-three catalogue.** -/
theorem k1Code3_mem : k1Code3.{u} ∈ k1Cat3 := by
  have hl : k2AttachmentBase.{u}.S.rows.IsLawful fun e ↦ k1AttLabel e := isLawful_k1AttLabel
  refine mem_k1Cat3.mpr ⟨fun e ↦ orbitMap_mem_codeGrid (by decide) _,
    (hl.isLawfulBelow _).orbitCode fun d ↦ d.2.2, fun e ↦ isSelfVisible_one_orbitCode (by decide)
      (k2AttachmentBase.isSelfVisible_one_of_isLawful hl e), orbitCode_orbitCode, ?_⟩
  exact (isAdmitted_iff_of_le_iff (fun _ _ ↦ orbitCode_le_iff) fun _ ↦ orbitCode_eq_bot_iff).mpr
    isAdmitted_three_k1AttLabel

/-! ### The section of a grade-three state -/

/-- **The section of a grade-three state** on the grade-two scheme: the upper decoder of the state,
at the grade two with cap grade three and block bound `16`, applied to the row of its orbit code at
the grade two. -/
noncomputable def k1Sec3 (P : Fin k2AttachmentBase.{u}.S.card → Label.{u})
    (z : Fin k1Grade2.{u}.card) : Label.{u} :=
  upperDecoderAt 2 3 16 P (k1Phi (orbitCode 2 P) z)

/-- **The section of a grade-three state is lawful on the grade-two scheme.** -/
theorem isLawful_k1Sec3 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat3) :
    k1Grade2.{u}.rows.IsLawful (k1Sec3 P) :=
  (isLawful_k1Phi (orbitCode_mem_k1Cat2 hP)).map_of_apply_eq_bot k1Grade2_grade_le
    (isWitness_upperDecoderAt (by decide)) fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot

/-- **The section reads the state on the attachment**, all eight cells. -/
theorem k1Sec3_att {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat3)
    (e : Fin k2AttachmentBase.{u}.S.card) : k1Sec3 P (k1Att2 e) = P e :=
  (congrArg (upperDecoderAt 2 3 16 P)
    ((k1Phi_castAdd _ _).trans (k1ControllerRow_castAdd (orbitCode_mem_k1Cat2 hP) e))).trans
      (upperDecoderAt_orbitCode e)

/-- The grade-two controller of the orbit code of a grade-three state. -/
noncomputable def k1Sec3Controller {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : P ∈ k1Cat3) : Fin k1Grade2.{u}.card :=
  Fin.natAdd _ (k1Cat2.equivFin ⟨orbitCode 2 P, orbitCode_mem_k1Cat2 hP⟩)

/-- **The section is the decoded row of the controller of the orbit code.** -/
theorem k1Sec3_eq_rowAt {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat3)
    (z : Fin k1Grade2.{u}.card) :
    k1Sec3 P z = upperDecoderAt 2 3 16 P (k1Grade2.{u}.rowAt (k1Sec3Controller hP) z) := by
  unfold k1Sec3Controller k1Sec3
  rw [k1Grade2_rowAt_natAdd, Equiv.symm_apply_apply]

/-! ### The row conditions across the grades -/

/-- **The one-member reading of the section**: the section reads the ladder points and the
attachment cells through one restricted member and one monotone table with `⊥` at `0`, the
decoded table of the controller of the orbit code. -/
theorem k1Sec3_readMember {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat3) :
    ∃ (b : K1Member.{u}) (Φ : ℕ → Label.{u}), Monotone Φ ∧ Φ 0 = ⊥ ∧
      (∀ v, k1Sec3 P (k1Lad v) =
        Φ (ladderIndex 8 k1Prof Prod.fst (Scheme.ladderCeil k1Prof) b v)) ∧
      ∀ e, k1Sec3 P (k1Att2 e) = Φ (k1Prof b e) := by
  obtain ⟨b, F, hm, h0, hv, he⟩ := k1Grade2_hreadMember (k1Sec3Controller hP) 2
    (k1Grade2_gradedIndex_natAdd _) le_rfl
  have hw := isWitness_upperDecoderAt (k := 2) (K := 3) (B := 16) (w := P) (by decide)
  refine ⟨b, upperDecoderAt 2 3 16 P ∘ F, hw.monotone.comp hm,
    by rw [Function.comp_apply, h0, hw.map_bot], fun v ↦ ?_, fun e ↦ ?_⟩
  · rw [k1Sec3_eq_rowAt hP, hv]
    rfl
  · rw [k1Sec3_eq_rowAt hP, he e ((by decide : ∀ d : Fin 8, attGrade d ≤ 2) e)]
    rfl

/-- **The cross-grade shadow**: for a cell `u` of full scope of the grade-two scheme at a grade
`k` with `2 ≤ k ≤ 3` and an attachment cell `e` of grade `k`, a ladder point `v` is read by `u` as
`e`, and by the section as `e` at the cap read by the section at `u`.  The common shadow of the
grade-two controllers (`ProcessRank.k1Grade2_hshadow`) is carried through the monotone decoder. -/
theorem k1Sec3_shadow {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat3) :
    ∀ (u : Fin k1Grade2.{u}.card) k,
      k1Grade2.{u}.toCellScheme.gradedIndex u = ((univ : Finset (Fin 4)), k) → 2 ≤ k → k ≤ 3 →
      ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e = k → ∃ v,
        k1Grade2.{u}.rowAt u (k1Lad v) = k1Grade2.{u}.rowAt u (k1Att2 e) ∧
        min (k1Sec3 P (k1Lad v)) (k1Sec3 P u) = min (k1Sec3 P (k1Att2 e)) (k1Sec3 P u) := by
  intro u k hu hk _ e he
  have hk2 : k ≤ 2 := (congrArg Prod.snd hu).ge.trans (k1Grade2_grade_le u)
  obtain ⟨v, h1, h2⟩ := k1Grade2_hshadow (k1Sec3Controller hP) u 2 k
    (k1Grade2_gradedIndex_natAdd _) hu hk hk2 e he
  refine ⟨v, h1, ?_⟩
  have hm := (isWitness_upperDecoderAt (k := 2) (K := 3) (B := 16) (w := P) (by decide)).monotone
  simp only [k1Sec3_eq_rowAt hP, ← hm.map_min, h2]

/-- **Controller domination**: the controller of the orbit code of a grade-three state is read by
the section of the state at least the state at every attachment cell. -/
theorem le_k1Sec3_controller {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat3)
    (e : Fin k2AttachmentBase.{u}.S.card) : P e ≤ k1Sec3 P (k1Sec3Controller hP) := by
  rw [← k1Sec3_att hP e]
  unfold k1Sec3 k1Sec3Controller
  rw [k1Phi_natAdd, Equiv.symm_apply_apply, agreementHeight_self (gridPoint_mem_grid le_rfl)
    (fun _ hx ↦ le_gridPoint_of_mem_grid hx)]
  exact (isWitness_upperDecoderAt (w := P) (B := 16) (by decide : 2 ≤ 3)).monotone
    (le_gridPoint_of_mem_codeGrid (k1Phi_mem_codeGrid (orbitCode_mem_k1Cat2 hP) _))

/-- **Controller domination at a grade**: at every grade `k` with `2 ≤ k ≤ 3` and every
attachment cell `e` of grade `k`, a cell of full scope at the grade `k` is read by the section at
least as `e`.  The attachment has no cell of grade three, so `k = 2`, and the cell is the
controller of the orbit code. -/
theorem k1Sec3_twinAbove {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k1Cat3) :
    ∀ k, 2 ≤ k → k ≤ 3 → ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e = k →
      ∃ et, k1Grade2.{u}.toCellScheme.gradedIndex et = ((univ : Finset (Fin 4)), k) ∧
        k1Sec3 P (k1Att2 e) ≤ k1Sec3 P et := by
  intro k hk2 _ e he
  have hk : k = 2 := by
    have hle : k2AttachmentBase.{u}.S.toCellScheme.grade e ≤ 2 :=
      (by decide : ∀ d : Fin 8, attGrade d ≤ 2) e
    omega
  subst hk
  refine ⟨k1Sec3Controller hP, k1Grade2_gradedIndex_natAdd _, ?_⟩
  rw [k1Sec3_att hP e]
  exact le_k1Sec3_controller hP e

end VaughtConjecture.ProcessRank
