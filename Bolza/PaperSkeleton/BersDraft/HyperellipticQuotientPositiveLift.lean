/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientTurnRigidity
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientTurnMatrix
import Bolza.PaperSkeleton.ClosedGeodesicsVertical
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientPositiveLift

open scoped UpperHalfPlane MatrixGroups
open Model Hyperelliptic HyperellipticQuotientBranchChart
open HyperellipticQuotientBranchContinuation HyperellipticQuotientTurnRigidity
open HyperellipticQuotientTurnMatrix
open ClosedGeodesicsVertical ThinPartFermi ThinPartUniformizingAction ThinPartIsometryAnalytic

private theorem high_vertical : lift 1 (0, Real.log 2) = highAnchor := by
  apply UpperHalfPlane.ext_re_im
  · exact (vertical_coordinates 1 (Real.log 2)).1
  · change (lift 1 (0, Real.log 2)).im = 2
    rw [(vertical_coordinates 1 _).2, one_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

private theorem low_vertical : lift 1 (0, -Real.log 2) = lowAnchor := by
  apply UpperHalfPlane.ext_re_im
  · exact (vertical_coordinates 1 (-Real.log 2)).1
  · change (lift 1 (0, -Real.log 2)).im = 1 / 2
    rw [(vertical_coordinates 1 _).2, one_mul, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] <;> norm_num

/-- In any positive normalization sending i to the center, the branch
chart turn is the positive half-turn conjugated by that normalization. -/
theorem turn_eq_native_conjugate {X : GenusTwo} {h : Hyperelliptic X} {z : ℍ}
    (B : BranchChart h z) (m : SL(2, ℝ)) (hm : nativeSL2 m UpperHalfPlane.I = z) :
    B.turn = nativeSL2 (m * centerTurn * m⁻¹) := by
  let e := nativeSL2 m
  let g := (e.trans B.turn).trans e.symm
  have hg (w : ℍ) : g w = e.symm (B.turn (e w)) := rfl
  have hi : g UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [hg, show e UpperHalfPlane.I = z from hm, B.center_fixed, ← hm]
    exact e.symm_apply_apply _
  let G (t : ℝ) : ℍ := e (lift 1 (0, t))
  have hG : Isometry G := Isometry.of_dist_eq fun s t => by
    change dist (e (lift 1 (0, s))) (e (lift 1 (0, t))) = dist s t
    rw [e.dist_eq, axis_distance, one_mul, Real.dist_eq]
  have hG₀ : G 0 = z := by
    change e (lift 1 (0, 0)) = z
    rw [vertical_zero]
    exact hm
  have hh : g highAnchor = lowAnchor := by
    have ht := turn_line_reverse B G hG hG₀ (Real.log 2)
    change B.turn (e (lift 1 (0, Real.log 2))) = e (lift 1 (0, -Real.log 2)) at ht
    rw [high_vertical, low_vertical] at ht
    rw [hg, ht, e.symm_apply_apply]
  have hfix (w : ℍ) (hw : g w = w) : w = UpperHalfPlane.I := by
    have h := congrArg e hw
    rw [hg, e.apply_symm_apply] at h
    exact e.injective ((turn_fixed_eq_center B h).trans hm.symm)
  have hM := eq_centerTurn_of_anchors g hi hh hfix
  apply IsometryEquiv.ext
  intro w
  rw [nativeSL2.map_mul, nativeSL2.map_mul, nativeSL2.map_inv]
  change B.turn w = e (nativeSL2 centerTurn (e.symm w))
  rw [← hM, hg, e.apply_symm_apply, e.apply_symm_apply]

/-- A six-fixed-point involution has an actual positive Möbius lift,
chosen to fix a chosen lift of any fixed point. -/
theorem exists_positive_fixing_lift {X : GenusTwo} (h : Hyperelliptic X) (z : ℍ)
    (hz : h.ι (X.val.projection z) = X.val.projection z) :
    ∃ m : SL(2, ℝ), nativeSL2 m z = z ∧
      ∀ w, X.val.projection (nativeSL2 m w) = h.ι (X.val.projection w) := by
  obtain ⟨B⟩ := exists_branch_chart h z hz
  obtain ⟨m, hm⟩ := nativeSL2_transitive z
  have he := turn_eq_native_conjugate B m hm
  refine ⟨m * centerTurn * m⁻¹, ?_, ?_⟩
  · rw [← he]
    exact B.center_fixed
  · rw [← he]
    exact B.projects_turn

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientPositiveLift
