/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
import VaughtConjecture.ProcessRank.SpanK1GradeFourMirror

/-!
# The mixed-face lifts of the mirrored grade-four scheme of the test with `K = 1`

Process rank `ω₁`, the finite span of mutual rigidity: the grade-four scheme `ProcessRank.k1Grade4`
mirrored at the mixed faces of the interval plan (`ProcessRank.k1Mirror4`), and its capped lifts
from a mixed face, one grade above `ProcessRank.k1Mirror3_cappedLift`.

* **The lifts** (`ProcessRank.k1Mirror4_cappedLift`): for a mixed face `U`, a face `W ⊇ U` of the
  interval plan, `1 ≤ j ≤ k ≤ 4` and `j ≤ |U|`, the rows of the mirrored scheme lift capped from
  `(U, j)` to `(W, k)`.  A face of the plan containing a mixed face is mixed or the ground set
  (`ProcessRank.mem_k2MF_or_eq_univ`).  For a mixed `W` the cells of full scope are placed at their
  copies at `W` (`MirrorAttachment.mCpy`); for the ground set at themselves.  The mirror theorem
  (`ProcessRank.k1Grade4_cappedLift_mirror_mixed`) gives the lift at the grade `j`, and the grade
  of the target is raised to `k` by `CellScheme.Rows.cappedLift_of_fst_eq`.
* **An instance**: from `({0, 1, 2}, 3)` to `(univ, 4)`
  (`ProcessRank.k1Mirror4_cappedLift_three_four`).

Legality of the completed scheme and the four-point span of mutual rigidity of the test with
`K = 1` remain open.
-/

universe u

namespace VaughtConjecture.ProcessRank

open Finset Label MirrorAttachment
open scoped Ordinal

/-- **The mirrored grade-four scheme of the test with `K = 1`**: `k1Grade4` mirrored at the mixed
faces of the interval plan. -/
noncomputable abbrev k1Mirror4 : Scheme.{u} 4 := Scheme.mirror k1Grade4_hmix

/-- **The mixed-face lifts of the mirrored grade-four scheme**: the rows lift capped from `(U, j)`
to `(W, k)` for a mixed face `U` of the interval plan, a face `W ⊇ U` of the plan,
`1 ≤ j ≤ k ≤ 4` and `j ≤ |U|`. -/
theorem k1Mirror4_cappedLift {U W : Finset (Fin 4)} (hU : U ∈ k2MF)
    (hW : W ∈ Geometry.intervalPlan univ) (hUW : U ⊆ W) {j k : ℕ} (hj1 : 1 ≤ j) (hjU : j ≤ #U)
    (hjk : j ≤ k) (hk4 : k ≤ 4) :
    k1Mirror4.{u}.rows.CappedLift (X := (U, j)) (Y := (W, k)) ⟨hUW, hjk⟩ := by
  suffices h : k1Mirror4.{u}.rows.CappedLift (X := (U, j)) (Y := (W, j)) ⟨hUW, le_rfl⟩ by
    exact h.trans (CellScheme.Rows.cappedLift_of_fst_eq (X := (W, j)) (Y := (W, k))
      ⟨subset_refl _, hjk⟩ rfl)
  rcases mem_k2MF_or_eq_univ hU hW hUW with hm | rfl
  · refine k1Grade4_cappedLift_mirror_mixed hU hUW (mCpy k1Grade4_hmix hm) (mirrorOrig_mCpy hm)
      ?_ (hjk.trans hk4) hj1 hjU
    intro v l hv hl
    rw [mCpy_eq hm hv (hl.trans (hjU.trans (card_le_card hUW)))]
    exact gradedIndex_mCopyFull hm _ _ _
  · exact k1Grade4_cappedLift_mirror_mixed hU (subset_univ _) (Fin.castAdd _)
      (fun v ↦ Scheme.mirrorOrig_castAdd _ _ v)
      (fun v _ hv _ ↦ (Scheme.gradedIndex_mirror_castAdd (hmix := k1Grade4_hmix) v).trans hv)
      (hjk.trans hk4) hj1 hjU

/-- **The lift from `({0, 1, 2}, 3)` to `(univ, 4)`** on the mirrored grade-four scheme: into the
ground set, raising the grade. -/
theorem k1Mirror4_cappedLift_three_four :
    k1Mirror4.{u}.rows.CappedLift (X := (({0, 1, 2} : Finset (Fin 4)), 3))
      (Y := ((univ : Finset (Fin 4)), 4)) ⟨subset_univ _, by decide⟩ :=
  k1Mirror4_cappedLift (by rw [k2MF, mixedFacesOf_intervalPlan]; decide) (by decide)
    (subset_univ _) (by decide) (by decide) (by decide) le_rfl

end VaughtConjecture.ProcessRank
