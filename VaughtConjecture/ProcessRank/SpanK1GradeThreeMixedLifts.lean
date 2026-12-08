/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1GradeThreeMirror

/-!
# The mixed-face lifts of the mirrored grade-three scheme of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: the grade-three scheme
`ProcessRank.k1Grade3` mirrored at the mixed faces of the interval plan (`ProcessRank.k1Mirror3`),
and its capped lifts from a mixed face, as at the grade two (`ProcessRank.k1Mirror_cappedLift`)
and as for `K = 2` (`ProcessRank.k2Mirror3_cappedLift`).

* **The lifts** (`ProcessRank.k1Mirror3_cappedLift`): for a mixed face `U`, a face `W ⊇ U` of the
  interval plan, `1 ≤ j ≤ k ≤ 3` and `j ≤ |U|`, the rows of the mirrored scheme lift capped from
  `(U, j)` to `(W, k)`.  A face of the plan containing a mixed face is mixed or the ground set
  (`ProcessRank.mem_k2MF_or_eq_univ`).  For a mixed `W` the cells of full scope are placed at their
  copies at `W` (`MirrorAttachment.mCpy`); for the ground set at themselves.  The mirror theorem
  (`ProcessRank.k1Grade3_cappedLift_mirror_mixed`) gives the lift at the grade `j`, and the grade
  of the target is raised to `k` by `CellScheme.Rows.cappedLift_of_fst_eq`.  The bound `j ≤ |U|`
  is a hypothesis: a mixed face of the plan may have two points only.
* **Two instances**: from `({0, 1, 2}, 3)` to `(univ, 3)`
  (`ProcessRank.k1Mirror3_cappedLift_three`) and from `({1, 2}, 1)` to `({0, 1, 2}, 2)`
  (`ProcessRank.k1Mirror3_cappedLift_one_two`).

The grade four, legality of the completed scheme and the four-point span of mutual rigidity of the
test with `K = 1` remain open.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

/-- **The mirrored grade-three scheme of the test with `K = 1`**: `k1Grade3` mirrored at the mixed
faces of the interval plan. -/
noncomputable abbrev k1Mirror3 : Scheme.{u} 4 := Scheme.mirror k1Grade3_hmix

/-- **The mixed-face lifts of the mirrored grade-three scheme**: the rows lift capped from
`(U, j)` to `(W, k)` for a mixed face `U` of the interval plan, a face `W ⊇ U` of the plan,
`1 ≤ j ≤ k ≤ 3` and `j ≤ |U|`. -/
theorem k1Mirror3_cappedLift {U W : Finset (Fin 4)} (hU : U ∈ k2MF)
    (hW : W ∈ Geometry.intervalPlan univ) (hUW : U ⊆ W) {j k : ℕ} (hj1 : 1 ≤ j) (hjU : j ≤ #U)
    (hjk : j ≤ k) (hk3 : k ≤ 3) :
    k1Mirror3.{u}.rows.CappedLift (X := (U, j)) (Y := (W, k)) ⟨hUW, hjk⟩ := by
  suffices h : k1Mirror3.{u}.rows.CappedLift (X := (U, j)) (Y := (W, j)) ⟨hUW, le_rfl⟩ by
    exact h.trans (CellScheme.Rows.cappedLift_of_fst_eq (X := (W, j)) (Y := (W, k))
      ⟨subset_refl _, hjk⟩ rfl)
  rcases mem_k2MF_or_eq_univ hU hW hUW with hm | rfl
  · refine k1Grade3_cappedLift_mirror_mixed hU hUW (mCpy k1Grade3_hmix hm) (mirrorOrig_mCpy hm)
      ?_ (hjk.trans hk3) hj1 hjU
    intro v l hv hl
    rw [mCpy_eq hm hv (hl.trans (hjU.trans (card_le_card hUW)))]
    exact gradedIndex_mCopyFull hm _ _ _
  · exact k1Grade3_cappedLift_mirror_mixed hU (subset_univ _) (Fin.castAdd _)
      (fun v ↦ Scheme.mirrorOrig_castAdd _ _ v)
      (fun v _ hv _ ↦ (Scheme.gradedIndex_mirror_castAdd (hmix := k1Grade3_hmix) v).trans hv)
      (hjk.trans hk3) hj1 hjU

/-- **The lift from `({0, 1, 2}, 3)` to `(univ, 3)`** on the mirrored grade-three scheme: into the
ground set, at the grade three. -/
theorem k1Mirror3_cappedLift_three :
    k1Mirror3.{u}.rows.CappedLift (X := (({0, 1, 2} : Finset (Fin 4)), 3))
      (Y := ((univ : Finset (Fin 4)), 3)) ⟨subset_univ _, le_rfl⟩ :=
  k1Mirror3_cappedLift (by rw [k2MF, mixedFacesOf_intervalPlan]; decide) (by decide)
    (subset_univ _) (by decide) (by decide) le_rfl le_rfl

/-- **The lift from `({1, 2}, 1)` to `({0, 1, 2}, 2)`** on the mirrored grade-three scheme: into a
mixed face, raising the grade. -/
theorem k1Mirror3_cappedLift_one_two :
    k1Mirror3.{u}.rows.CappedLift (X := (({1, 2} : Finset (Fin 4)), 1))
      (Y := (({0, 1, 2} : Finset (Fin 4)), 2)) ⟨by decide, by decide⟩ :=
  k1Mirror3_cappedLift (by rw [k2MF, mixedFacesOf_intervalPlan]; decide) (by decide) (by decide)
    le_rfl (by decide) one_le_two (by decide)

end VaughtConjecture.ProcessRank
