/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK2GradeThreeLifts

/-!
# The grade-four section on the grade-three scheme of the test with `K = 2`

Process rank `ω₁`, the finite span of mutual rigidity: the sections on the grade-three scheme
`ProcessRank.k2Grade3` of the states of the grade-four catalogue, the readings the grade-four cells
will carry on the old cells, at the block bound `16` with no new cells.

**The grade-four catalogue** (`ProcessRank.k2Cat4`): the states `P` on the eight attachment cells
with values in `codeGrid 4 16`, lawful below `(univ, 4)` on the attachment, with values
self-visible at the grade one, canonical for the orbit code at the grade four, and admitted at the
grade four for the top cells `{c₀, c₀₁, a}` with `K = 2`, as the grade-three catalogue one grade
up.  Compiled here (theorem named):
* the orbit code at the grade three of such a state lies in the grade-three catalogue
  (`ProcessRank.orbitCode_mem_k2Cat3`), and the code at the grade four of the attachment labels
  lies in the grade-four catalogue (`ProcessRank.k2Code4_mem`);
* the **section** of `P` (`ProcessRank.k2Sec4`), the upper decoder of `P` at the grade three with
  cap grade four and block bound `16` applied to the grade-three row of `C = orbitCode 3 P`, is
  lawful on `k2Grade3` (`ProcessRank.isLawful_k2Sec4`) and reads `P` on the attachment cells
  (`ProcessRank.k2Sec4_att`);
* **one-member reading** (`ProcessRank.k2Sec4_readMember`);
* **cross-grade shadow** (`ProcessRank.k2Sec4_shadow`): the hypothesis `hshadow` of
  `ProcessRank.MirrorAttachment.cappedLift_mirror_mixed` for a cell reading the old cells through
  the section, against the cells of full scope of `k2Grade3`; it is the shadow of the
  grade-three controller of `C` (`ProcessRank.k2Grade3_hshadow`) through the monotone decoder;
* **controller domination** (`ProcessRank.le_k2Sec4_controller`, and in the form of `htwinAbove`,
  `ProcessRank.k2Sec4_twinAbove`): the old grade-two controller of `orbitCode 2 C` is read by the
  section at least `P e` at every attachment cell `e` (`ProcessRank.le_k2Sec3_controller` through
  the monotone decoder);
* **capped locality of two sections** (`ProcessRank.min_k2Sec4_eq`, and in the witness form
  `ProcessRank.transformsTo_k2Sec4`): two grade-four states agree on every cell of `k2Grade3` after
  capping at their agreement height in `grid 4 16` (`Label.min_upperDecoderAt_comp_eq_of_codes` at
  the grades three and four, the grade-three rows of the codes agreeing capped at every cap
  self-visible and short at the grade three: `ProcessRank.min_k2Phi3_orbitCode_eq`).

Open: the grade-four cells and their consistency, the prescribed labels and the mirror conditions
at the grade four, legality of the completed scheme, the four-point span of mutual rigidity of the
test pair, and the countable upper bound on the Scott classes.  None of these is claimed here.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

set_option quotPrecheck false in
/-- The index of a ladder point for a member. -/
local notation "idx" => ladderIndex 8 (Scheme.rankProf k2AttachmentBase.S 8) Prod.fst
  (Scheme.ladderCeil (Scheme.rankProf k2AttachmentBase.S 8))

/-! ### The grade-four catalogue -/

open Classical in
/-- **The grade-four catalogue**: the states in `codeGrid 4 16`, lawful below `(univ, 4)` on the
attachment, with values self-visible at the grade one, canonical for the orbit code at the grade
four, and admitted at the grade four for the top cells `{c₀, c₀₁, a}` with `K = 2`.  It is
irreducible and used through `ProcessRank.mem_k2Cat4`, as the grade-three catalogue. -/
@[irreducible] noncomputable def k2Cat4 : Finset (Fin k2AttachmentBase.{u}.S.card → Label.{u}) :=
  (Fintype.piFinset fun _ ↦ codeGrid 4 16).filter fun P ↦
    k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 4) (fun e ↦ P e) ∧
      (∀ e, IsSelfVisible 1 (P e)) ∧ orbitCode 4 P = P ∧
      IsAdmitted k2Tops 2 4 fun x ↦ P (attField x)

theorem mem_k2Cat4 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} :
    P ∈ k2Cat4 ↔ (∀ e, P e ∈ codeGrid 4 16) ∧
      k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 4) (fun e ↦ P e) ∧
      (∀ e, IsSelfVisible 1 (P e)) ∧ orbitCode 4 P = P ∧
      IsAdmitted k2Tops 2 4 fun x ↦ P (attField x) := by
  classical
  unfold k2Cat4
  rw [mem_filter, Fintype.mem_piFinset]

/-- **The orbit code at the grade three of a grade-four state lies in the grade-three
catalogue.** -/
theorem orbitCode_mem_k2Cat3 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k2Cat4) :
    orbitCode 3 P ∈ k2Cat3 := by
  obtain ⟨-, hl, hv, -, hA⟩ := mem_k2Cat4.mp hP
  have hl3 : k2AttachmentBase.S.rows.IsLawfulBelow ((univ : Finset (Fin 4)), 3) (fun e ↦ P e) :=
    hl.mono (X := ((univ : Finset (Fin 4)), 3)) ⟨subset_rfl, by decide⟩
  refine mem_k2Cat3.mpr ⟨fun e ↦ orbitMap_mem_codeGrid (by decide) _,
    hl3.orbitCode fun d ↦ d.2.2, fun e ↦ isSelfVisible_one_orbitCode (by decide) (hv e),
    orbitCode_orbitCode, ?_⟩
  exact (isAdmitted_iff_of_le_iff (fun _ _ ↦ orbitCode_le_iff) fun _ ↦ orbitCode_eq_bot_iff).mpr
    (hA.mono (by decide))

/-- The labels of the attachment at the fields, at the grade four: the two copies of each top cell
read `⊤`. -/
theorem isAdmitted_four_k2AttLabel :
    IsAdmitted k2Tops 2 4 fun x ↦ k2AttLabel.{u} (attField x) := by
  intro _ _ d hd
  rcases hd with rfl | rfl | rfl <;> rfl

/-- The **code at the grade four of the attachment labels**. -/
noncomputable def k2Code4 : Fin k2AttachmentBase.{u}.S.card → Label.{u} :=
  orbitCode 4 fun e ↦ k2AttLabel e

/-- **The code at the grade four of the attachment labels lies in the grade-four catalogue**: the
concrete grade-four state of this attachment. -/
theorem k2Code4_mem : k2Code4.{u} ∈ k2Cat4 := by
  have hl : k2AttachmentBase.{u}.S.rows.IsLawful fun e ↦ k2AttLabel e := isLawful_k2AttLabel
  refine mem_k2Cat4.mpr ⟨fun e ↦ orbitMap_mem_codeGrid (by decide) _, ?_, fun e ↦ ?_,
    orbitCode_orbitCode, ?_⟩
  · exact (hl.isLawfulBelow _).orbitCode fun d ↦ d.2.2
  · exact isSelfVisible_one_orbitCode (by decide) (k2AttachmentBase.isSelfVisible_one_of_isLawful
      hl e)
  · exact (isAdmitted_iff_of_le_iff (fun _ _ ↦ orbitCode_le_iff) fun _ ↦ orbitCode_eq_bot_iff).mpr
      isAdmitted_four_k2AttLabel

/-! ### The section -/

/-- **The section of a state** on the grade-three scheme: the upper decoder of the state, at the
grade three with cap grade four and block bound `16`, applied to the grade-three row of its orbit
code at the grade three. -/
noncomputable def k2Sec4 (P : Fin k2AttachmentBase.{u}.S.card → Label.{u})
    (z : Fin k2Grade3.{u}.card) : Label.{u} :=
  upperDecoderAt 3 4 16 P (k2Phi3 (orbitCode 3 P) z)

/-- The upper decoder at the grade three with cap grade four is a witness bounded by the grade
three. -/
theorem isWitness_k2Decoder4 (P : Fin k2AttachmentBase.{u}.S.card → Label.{u}) :
    IsWitness (stepSuppressor.{u} 3) (upperDecoderAt 3 4 16 P) :=
  isWitness_upperDecoderAt (by decide)

/-- **The section of a grade-four state is lawful on the grade-three scheme.** -/
theorem isLawful_k2Sec4 {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k2Cat4) :
    k2Grade3.{u}.rows.IsLawful (k2Sec4 P) :=
  (isLawful_k2Phi3 (orbitCode_mem_k2Cat3 hP)).map_of_apply_eq_bot k2Grade3_grade_le
    (isWitness_k2Decoder4 P) fun _ ↦ eq_bot_of_upperDecoderAt_eq_bot

/-- **The section reads the state on the attachment cells.** -/
theorem k2Sec4_att {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k2Cat4)
    (e : Fin k2AttachmentBase.{u}.S.card) : k2Sec4 P (k2Att3 e) = P e := by
  unfold k2Sec4
  rw [k2Phi3_castAdd, k2Sec3_att (orbitCode_mem_k2Cat3 hP) e]
  exact upperDecoderAt_orbitCode e

/-! ### The row conditions across the grades -/

/-- **The one-member reading of the section**, in the form of the hypothesis `hreadMember`. -/
theorem k2Sec4_readMember {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k2Cat4) :
    ∃ (b : Scheme.RankMember k2AttachmentBase.{u}.S 8) (Φ : ℕ → Label.{u}), Monotone Φ ∧
      Φ 0 = ⊥ ∧ (∀ v, k2Sec4 P (k2Lad3 v) = Φ (idx b v)) ∧
      ∀ e, k2Sec4 P (k2Att3 e) = Φ (Scheme.rankProf k2AttachmentBase.S 8 b e) := by
  obtain ⟨b, Φ, hΦ, hΦ0, hl, ha⟩ := k2Sec3_readMember (orbitCode_mem_k2Cat3 hP)
  have hw := isWitness_k2Decoder4 P
  refine ⟨b, upperDecoderAt 3 4 16 P ∘ Φ, hw.monotone.comp hΦ, by
    rw [Function.comp_apply, hΦ0, hw.map_bot], fun v ↦ ?_, fun e ↦ ?_⟩
  · unfold k2Sec4
    rw [k2Phi3_castAdd, hl]
    rfl
  · unfold k2Sec4
    rw [k2Phi3_castAdd, ha]
    rfl

/-- **The cross-grade shadow**: the hypothesis `hshadow` of
`ProcessRank.MirrorAttachment.cappedLift_mirror_mixed` for a cell of full scope at the grade four
reading the old cells through the section of a grade-four state, against the cells of full scope
of the grade-three scheme.  The grade-three controller of the orbit code at the grade three has
the shadow (`ProcessRank.k2Grade3_hshadow`), and the monotone decoder keeps it. -/
theorem k2Sec4_shadow {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k2Cat4) :
    ∀ (u : Fin k2Grade3.{u}.card) k,
      k2Grade3.{u}.toCellScheme.gradedIndex u = ((univ : Finset (Fin 4)), k) → 2 ≤ k → k ≤ 4 →
      ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e = k → ∃ v,
        k2Grade3.{u}.rowAt u (k2Lad3 v) = k2Grade3.{u}.rowAt u (k2Att3 e) ∧
        min (k2Sec4 P (k2Lad3 v)) (k2Sec4 P u) = min (k2Sec4 P (k2Att3 e)) (k2Sec4 P u) := by
  intro u k hu hk2 _ e he
  obtain rfl : k = 2 := le_antisymm (he ▸ k2Att_grade_le e) hk2
  have hC := orbitCode_mem_k2Cat3 hP
  obtain ⟨v, h1, h2⟩ := k2Grade3_hshadow (Fin.natAdd _ (k2Cat3.equivFin ⟨orbitCode 3 P, hC⟩)) u 3 2
    (k2Grade3_gradedIndex_natAdd _) hu hk2 (by omega) e he
  refine ⟨v, h1, ?_⟩
  rw [k2Grade3_rowAt_natAdd, k2Grade3_rowAt_natAdd, k2Grade3_rowAt_natAdd,
    Equiv.symm_apply_apply] at h2
  have hm := (isWitness_k2Decoder4 P).monotone
  unfold k2Sec4
  rw [← hm.map_min, ← hm.map_min, h2]

/-- **Controller domination**: the old grade-two controller of the orbit code at the grade two of
the orbit code at the grade three of a grade-four state is read by the section of the state at
least the state at every attachment cell. -/
theorem le_k2Sec4_controller {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k2Cat4)
    (e : Fin k2AttachmentBase.{u}.S.card) :
    P e ≤ k2Sec4 P (Fin.castAdd _ (Fin.natAdd _ (k2Cat2.equivFin
      ⟨orbitCode 2 (orbitCode 3 P), orbitCode_mem_k2Cat2 (orbitCode_mem_k2Cat3 hP)⟩))) := by
  have hC := orbitCode_mem_k2Cat3 hP
  rw [← k2Sec4_att hP e]
  unfold k2Sec4
  rw [k2Phi3_castAdd, k2Phi3_castAdd, k2Sec3_att hC e]
  exact (isWitness_k2Decoder4 P).monotone (le_k2Sec3_controller hC e)

/-- **Controller domination**, in the form of the hypothesis `htwinAbove` for a cell reading the
old cells through the section: the attachment has no cell of grade above two, and the cell is the
old grade-two controller of `ProcessRank.le_k2Sec4_controller`. -/
theorem k2Sec4_twinAbove {P : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k2Cat4) :
    ∀ k, 2 ≤ k → k ≤ 4 → ∀ e, k2AttachmentBase.{u}.S.toCellScheme.grade e = k →
      ∃ et, k2Grade3.{u}.toCellScheme.gradedIndex et = ((univ : Finset (Fin 4)), k) ∧
        k2Sec4 P (k2Att3 e) ≤ k2Sec4 P et := by
  intro k hk2 _ e he
  obtain rfl : k = 2 := le_antisymm (he ▸ k2Att_grade_le e) hk2
  refine ⟨Fin.castAdd _ (Fin.natAdd _ (k2Cat2.equivFin
      ⟨orbitCode 2 (orbitCode 3 P), orbitCode_mem_k2Cat2 (orbitCode_mem_k2Cat3 hP)⟩)),
    (k2Grade3_gradedIndex_castAdd _).trans (k2Grade2_gradedIndex_natAdd _), ?_⟩
  rw [k2Sec4_att hP e]
  exact le_k2Sec4_controller hP e

/-! ### Capped locality of two sections -/

/-- Capped locality of two grade-three sections at every cap self-visible and short at the grade
three at which the states agree capped. -/
theorem min_k2Sec3_eq_of_isShort {P Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : P ∈ k2Cat3) (hQ : Q ∈ k2Cat3) (Γ : Label.{u}) (hΓ : IsSelfVisible 3 Γ)
    (hΓs : IsShort 3 Γ) (hag : ∀ d, min (P d) Γ = min (Q d) Γ) (z : Fin k2Grade2.{u}.card) :
    min (k2Sec3 P z) Γ = min (k2Sec3 Q z) Γ :=
  min_upperDecoderAt_comp_eq_of_codes (k := 2) (K := 3) (B := 16) (by decide) hΓ hΓs
    (fun d ↦ le_gridPoint_of_mem_codeGrid ((mem_k2Cat3.mp hP).1 d)) hag k2Phi
    (fun Γ' hΓ' hΓ's hag' z ↦ min_k2Phi_orbitCode_eq hP hQ Γ' hΓ' hΓ's hag' z) z

/-- **The grade-three rows of the orbit codes of two grade-four states agree capped** at every cap
`Γ` self-visible and short at the grade three at which the codes agree capped. -/
theorem min_k2Phi3_orbitCode_eq {P Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}}
    (hP : P ∈ k2Cat4) (hQ : Q ∈ k2Cat4) (Γ : Label.{u}) (hΓ : IsSelfVisible 3 Γ)
    (hΓs : IsShort 3 Γ) (hag : ∀ d, min (orbitCode 3 P d) Γ = min (orbitCode 3 Q d) Γ)
    (z : Fin (k2Grade2.{u}.card + k2Cat3.{u}.card)) :
    min (k2Phi3 (orbitCode 3 P) z) Γ = min (k2Phi3 (orbitCode 3 Q) z) Γ := by
  have hP3 := orbitCode_mem_k2Cat3 hP
  have hQ3 := orbitCode_mem_k2Cat3 hQ
  induction z using Fin.addCases with
  | left w =>
    rw [k2Phi3_castAdd, k2Phi3_castAdd]
    exact min_k2Sec3_eq_of_isShort hP3 hQ3 Γ hΓ hΓs hag w
  | right i =>
    rw [k2Phi3_natAdd, k2Phi3_natAdd]
    exact min_agreementHeight_eq_of_isShort hΓ hΓs
      (fun e ↦ ⟨(mem_k2Cat3.mp hP3).1 e, (mem_k2Cat3.mp hQ3).1 e⟩) hag _

/-- **Capped locality of two grade-four sections**: the sections of two grade-four states agree on
every cell of the grade-three scheme after capping at the agreement height of the states in
`grid 4 16`. -/
theorem min_k2Sec4_eq {P Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k2Cat4)
    (hQ : Q ∈ k2Cat4) (z : Fin k2Grade3.{u}.card) :
    min (k2Sec4 P z) (agreementHeight (grid 4 16) P Q) =
      min (k2Sec4 Q z) (agreementHeight (grid 4 16) P Q) := by
  obtain ⟨hPB, -, -, -, -⟩ := mem_k2Cat4.mp hP
  have hκ := agreementHeight_spec (bot_mem_grid 4 16) P Q
  exact min_upperDecoderAt_comp_eq_of_codes (k := 3) (K := 4) (B := 16) (by decide)
    (isSelfVisible_of_mem_grid hκ.1) (isShort_of_mem_grid hκ.1)
    (fun d ↦ le_gridPoint_of_mem_codeGrid (hPB d)) hκ.2 k2Phi3
    (fun Γ hΓ hΓs hag z ↦ min_k2Phi3_orbitCode_eq hP hQ Γ hΓ hΓs hag z) z

/-- **Capped locality in the witness form**: the section of `Q` transforms to the section of `P`
capped at `κ = agreementHeight (grid 4 16) P Q` through the witness `(constStepSuppressor 4 κ, id)`,
the locality clause of the lawfulness of the row of a grade-four cell of `P` at the cell of `Q`
on the old cells. -/
theorem transformsTo_k2Sec4 {P Q : Fin k2AttachmentBase.{u}.S.card → Label.{u}} (hP : P ∈ k2Cat4)
    (hQ : Q ∈ k2Cat4) :
    TransformsTo (fun d : Fin k2Grade3.{u}.card ↦ k2Grade3.{u}.toCellScheme.grade d) (k2Sec4 Q)
      (fun d ↦ min (k2Sec4 P d) (agreementHeight (grid 4 16) P Q)) := by
  have hκv : IsSelfVisible 4 (agreementHeight (grid 4 16) P Q) :=
    isSelfVisible_of_mem_grid (agreementHeight_spec (bot_mem_grid 4 16) P Q).1
  refine ⟨constStepSuppressor 4 (agreementHeight (grid 4 16) P Q), id,
    ⟨antitone_constStepSuppressor _ _, isSelfVisible_constStepSuppressor hκv, rfl, monotone_id,
      fun _ _ _ _ _ ↦ rfl⟩, fun d ↦ ?_⟩
  rw [constStepSuppressor_of_le _ ((k2Grade3_grade_le d).trans (by decide)), id]
  exact min_k2Sec4_eq hP hQ d

end VaughtConjecture.ProcessRank
