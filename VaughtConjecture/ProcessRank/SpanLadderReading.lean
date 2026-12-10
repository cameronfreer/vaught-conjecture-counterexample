/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanGenericSeparation

/-!
# The reading of a ladder point through finitely many decoder steps

Process rank `ω₁`, toward the span of mutual forcing: the step of the forcing proof that reads the
labels of the completed scheme on the ladder points.

* **The reading lemma** (`ProcessRank.ladder_reading_of_successor_equations`): for readings
  `readAt d` of a ladder point indexed by a depth `d`, a predicate `ok d` on the states, a
  depth-zero reading equal to the rendering of the positive table of the state (`base`), closure
  of `ok` under the orbit code one depth down (`reduce`), and a successor equation through the
  upper decoder at the grade `d + 2` (`step`), the reading at every depth is the rendering of the
  positive table of the state, for every state with values self-visible at the grade one and a
  value other than `⊥`, whose rank vector is the profile of the member.
* **The test with `K = 1`** (`ProcessRank.k1LadderOk`, `ProcessRank.k1LadderReading`): the
  depths `0, 1, 2, 3` are the controller row on the ladder, the section of a grade-three state
  (`ProcessRank.k1Sec3`, decoder at the grade two), the section of a grade-four state
  (`ProcessRank.k1Sec4`, decoder at the grade three) and the decoded row of the grade-four
  controllers (decoder at the grade four, the form of `ProcessRank.k1Grade4Label`), for the states
  of `k1Cat2`, `k1Cat3`, `k1Cat4` and the states whose code at the grade four lies in `k1Cat4`.
  The three hypotheses hold (`ProcessRank.k1Ladder_base`, `ProcessRank.k1Ladder_reduce`,
  `ProcessRank.k1Ladder_step`), and the lemma recovers the labels of the completed scheme on the
  ladder points (`ProcessRank.exists_k1Grade4Label_k1Lad4'`, the statement of
  `ProcessRank.exists_k1Grade4Label_k1Lad4`).
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label

/-- **The reading of a ladder point through finitely many decoder steps.**  Depth zero reads the
ladder point as the rendering of the positive table of the state for the member `a`; at the depth
`d + 1` the decoder has the grade `d + 2`.  If the readings satisfy the base equation, the
successor equations, and `ok` descends under the orbit code, then at every depth the reading of a
state with values self-visible at the grade one, some value other than `⊥`, and the rank vector of
the profile of `a`, is the rendering of its positive table. -/
theorem ladder_reading_of_successor_equations
    {n H : ℕ} {S : Scheme.{u} n} {Q : Type} [Fintype Q]
    {prof : Q → Fin S.card → ℕ} (a : Q)
    (p : Scheme.LadderPt S Q H)
    (ok : ℕ → (Fin S.card → Label.{u}) → Prop)
    (readAt : ℕ → (Fin S.card → Label.{u}) → Label.{u})
    (capGrade bound : ℕ → ℕ)
    (base : ∀ A, ok 0 A → (∀ e, prof a e = rankVector A e) →
      readAt 0 A = Scheme.render S H prof a (posTable A)
        (Fin.natAdd _ (Scheme.ladderEquiv S Q H p)))
    (reduce : ∀ d A, ok (d + 1) A → ok d (orbitCode (d + 2) A))
    (step : ∀ d A, ok (d + 1) A →
      readAt (d + 1) A = upperDecoderAt (d + 2) (capGrade d) (bound d) A
        (readAt d (orbitCode (d + 2) A)))
    (d : ℕ) {A : Fin S.card → Label.{u}} (hA : ok d A)
    (hr : ∀ e, prof a e = rankVector A e)
    (hv : ∀ e, IsSelfVisible 1 (A e)) (hp : ∃ e, A e ≠ ⊥) :
    readAt d A = Scheme.render S H prof a (posTable A)
      (Fin.natAdd _ (Scheme.ladderEquiv S Q H p)) := by
  induction d generalizing A with
  | zero => exact base A hA hr
  | succ d ih =>
    obtain ⟨e, he⟩ := hp
    rw [step d A hA, ih (reduce d A hA)
      (fun t ↦ (hr t).trans (rankVector_orbitCode t).symm)
      (fun t ↦ isSelfVisible_one_orbitCode (by omega) (hv t))
      ⟨e, fun hb ↦ he (orbitCode_eq_bot_iff.mp hb)⟩]
    exact upperDecoderAt_render_orbitCode (by omega) hv ⟨e, he⟩ a p

/-! ### The test with `K = 1` -/

/-- **The states of the depths of the test with `K = 1`**: the grade-two catalogue at depth `0`,
the grade-three catalogue at depth `1`, the grade-four catalogue at depth `2`, and at depth `3` the
states whose code at the grade four lies in the grade-four catalogue; no state beyond. -/
def k1LadderOk : ℕ → (Fin k2AttachmentBase.{u}.S.card → Label.{u}) → Prop
  | 0, A => A ∈ k1Cat2
  | 1, A => A ∈ k1Cat3
  | 2, A => A ∈ k1Cat4
  | 3, A => orbitCode 4 A ∈ k1Cat4
  | _ + 4, _ => False

/-- **The readings of a ladder point of the test with `K = 1`**: the controller row at depth `0`,
the section of a grade-three state at depth `1` (decoder at the grade two), the section of a
grade-four state at depth `2` (decoder at the grade three), and the decoded row of the grade-four
controllers at depth `3` and beyond (decoder at the grade four). -/
noncomputable def k1LadderReading (p : Scheme.LadderPt k2AttachmentBase.{u}.S K1Member.{u} 8) :
    ℕ → (Fin k2AttachmentBase.{u}.S.card → Label.{u}) → Label.{u}
  | 0, A => k1ControllerRow A (Fin.natAdd _ (Scheme.ladderEquiv _ _ 8 p))
  | 1, A => k1Sec3 A (k1Lad p)
  | 2, A => k1Sec4 A (k1Lad3 p)
  | _ + 3, A => upperDecoderAt 4 5 16 A (k1Phi4 (orbitCode 4 A) (k1Lad4 p))

/-- **The base equation**: the controller row of a grade-two catalogue state at a ladder point is
the rendering of its positive table for any member with its rank vector
(`ProcessRank.k1ControllerRow_of_mem`); such a member is the member of the state. -/
theorem k1Ladder_base (a : K1Member.{u}) (p : Scheme.LadderPt k2AttachmentBase.{u}.S K1Member.{u} 8)
    (A : Fin k2AttachmentBase.{u}.S.card → Label.{u}) (hA : k1LadderOk 0 A)
    (hr : ∀ e, k1Prof a e = rankVector A e) :
    k1LadderReading p 0 A = Scheme.render k2AttachmentBase.{u}.S 8 k1Prof a (posTable A)
      (Fin.natAdd _ (Scheme.ladderEquiv _ _ 8 p)) := by
  change A ∈ k1Cat2 at hA
  have ha : a = K1Member.ofState (k1Cat2_hyps hA).1 (k1Cat2_hyps hA).2 := by
    refine Subtype.ext (funext fun x ↦ Fin.ext ?_)
    have h1 := hr (attField x)
    rw [k1Prof_attField] at h1
    change a.ranks x = (K1Member.ofState (k1Cat2_hyps hA).1 (k1Cat2_hyps hA).2).ranks x
    rw [h1, K1Member.ranks_ofState]
  rw [render_ladderPt]
  change k1ControllerRow A _ = _
  rw [k1ControllerRow_of_mem hA, Fin.append_right, Scheme.baseIndex_natAdd,
    Equiv.symm_apply_apply, ha]

/-- **The descent of the states**: the code at the grade `d + 2` of a state of depth `d + 1` is a
state of depth `d` (`ProcessRank.orbitCode_mem_k1Cat2`, `ProcessRank.orbitCode_mem_k1Cat3`, and
at depth `3` the definition). -/
theorem k1Ladder_reduce (d : ℕ) (A : Fin k2AttachmentBase.{u}.S.card → Label.{u})
    (hA : k1LadderOk (d + 1) A) : k1LadderOk d (orbitCode (d + 2) A) := by
  match d, hA with
  | 0, hA => exact orbitCode_mem_k1Cat2 hA
  | 1, hA => exact orbitCode_mem_k1Cat3 hA
  | 2, hA => exact hA
  | _ + 3, hA => exact hA.elim

/-- **The successor equations**: at the depths `1, 2, 3` the reading is the upper decoder at the
grade `d + 2`, with the cap grade `d + 3` and the block bound `16`, of the reading of the code one
depth down: the sections and the decoded rows read the old cells through the rows of the codes
(`ProcessRank.k1Phi_castAdd`, `ProcessRank.k1Phi3_castAdd`, `ProcessRank.k1Phi4_castAdd`). -/
theorem k1Ladder_step (p : Scheme.LadderPt k2AttachmentBase.{u}.S K1Member.{u} 8) (d : ℕ)
    (A : Fin k2AttachmentBase.{u}.S.card → Label.{u}) (hA : k1LadderOk (d + 1) A) :
    k1LadderReading p (d + 1) A = upperDecoderAt (d + 2) (d + 3) 16 A
      (k1LadderReading p d (orbitCode (d + 2) A)) := by
  match d, hA with
  | 0, _ =>
    change upperDecoderAt 2 3 16 A (k1Phi (orbitCode 2 A) (k1Lad p)) = _
    rw [k1Phi_castAdd]
    rfl
  | 1, _ =>
    change upperDecoderAt 3 4 16 A (k1Phi3 (orbitCode 3 A) (k1Lad3 p)) = _
    rw [k1Phi3_castAdd]
    rfl
  | 2, _ =>
    change upperDecoderAt 4 5 16 A (k1Phi4 (orbitCode 4 A) (k1Lad4 p)) = _
    rw [k1Phi4_castAdd]
    rfl
  | _ + 3, hA => exact hA.elim

/-- **The labels of the completed scheme on the ladder points, from the reading lemma**: the
statement of `ProcessRank.exists_k1Grade4Label_k1Lad4`, obtained from
`ProcessRank.ladder_reading_of_successor_equations` at depth `3` for the attachment labels, with
the member of the attachment labels. -/
theorem exists_k1Grade4Label_k1Lad4' :
    ∃ m : K1Member.{u}, (∀ d, k1Prof m d = rankVector (fun e ↦ k1AttLabel.{u} e) d) ∧
      ∀ p, k1Grade4Label (k1Lad4 p) = posTable (fun e ↦ k1AttLabel.{u} e)
        (ladderIndex 8 k1Prof Prod.fst (Scheme.ladderCeil k1Prof) m p) := by
  have hl : k2AttachmentBase.{u}.S.rows.IsLawful fun e ↦ k1AttLabel e := isLawful_k1AttLabel
  have hA0 : k1AttLabel.{u} (0 : Fin 8) ≠ ⊥ := by simp [k1AttLabel, attCell, k1Left]
  set m := K1Member.ofState (hl.isLawfulBelow ((univ : Finset (Fin 4)), 1))
    (isAdmitted_k1AttLabel.mono (by decide))
  have hm : ∀ d, k1Prof m d = rankVector (fun e ↦ k1AttLabel.{u} e) d := k1Prof_ofState _ _
  refine ⟨m, hm, fun p ↦ ?_⟩
  have h := ladder_reading_of_successor_equations (H := 8) (S := k2AttachmentBase.{u}.S)
    (prof := k1Prof) m p k1LadderOk (k1LadderReading p) (fun d ↦ d + 3) (fun _ ↦ 16)
    (k1Ladder_base m p) k1Ladder_reduce (k1Ladder_step p) 3 (A := fun e ↦ k1AttLabel.{u} e)
    k1Code4_mem hm (k2AttachmentBase.isSelfVisible_one_of_isLawful hl) ⟨(0 : Fin 8), hA0⟩
  rw [render_ladderPt] at h
  exact h

end VaughtConjecture.ProcessRank
