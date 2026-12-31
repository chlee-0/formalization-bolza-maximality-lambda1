/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankModel
public import Bolza.CutMeshPlanarNormalCapTargetCoordinates
import all Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaModelBanks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankModelCaps

open Set Metric Topology
open ThinPartFermi (Plane)
open TorusTwoHoledCutModelBoundary
open HighSystoleGeometryBetaModelBanks (inner_norm inner_radius inner_disjoint)
open CutMeshPlanarNormalCapTargetCoordinates

/-- The model's three finite square caps, expressed in the complex
chart used for the round comparison. -/
def finiteModelCap (i : {i : Fin 4 // i ≠ 0}) : Set ℂ :=
  capPlaneChart.symm '' closedBall (modelCenter i.val) (modelRadius i.val)

theorem model_inner_subset_core (i : {i : Fin 4 // i ≠ 0}) :
    closedBall (modelCenter i.val) (modelRadius i.val) ⊆ closedBall (0 : Plane) 3 := by
  intro x hx
  have h := mem_closedBall.mp hx
  rw [inner_radius i.val i.property] at h
  have ht := dist_triangle x (modelCenter i.val) (0 : Plane)
  have hc := inner_norm i.val i.property
  rw [dist_zero_right, dist_zero_right] at ht
  rw [mem_closedBall, dist_zero_right]
  linarith only [h, ht, hc]

private theorem core_complex_norm {p : Plane} (hp : p ∈ closedBall (0 : Plane) 3) :
    ‖capPlaneChart.symm p‖ < 7 := by
  have hnorm : ‖p‖ ≤ 3 := mem_closedBall_zero_iff.mp hp
  have h : max ‖p.1‖ ‖p.2‖ ≤ 3 := by simpa only [Prod.norm_def] using hnorm
  have h₁ : |p.1| ≤ 3 := by
    simpa only [Real.norm_eq_abs] using (le_max_left ‖p.1‖ ‖p.2‖).trans h
  have h₂ : |p.2| ≤ 3 := by
    simpa only [Real.norm_eq_abs] using (le_max_right ‖p.1‖ ‖p.2‖).trans h
  have hr : (capPlaneChart.symm p).re = p.1 :=
    congrArg (fun z : Plane => z.1) (capPlaneChart.apply_symm_apply p)
  have hi : (capPlaneChart.symm p).im = p.2 :=
    congrArg (fun z : Plane => z.2) (capPlaneChart.apply_symm_apply p)
  have ht := Complex.norm_le_abs_re_add_abs_im (capPlaneChart.symm p)
  rw [hr, hi] at ht
  linarith only [h₁, h₂, ht]

theorem core_inside_round_model :
    closedBall (0 : Plane) 3 ⊆ interior (roundDisk 0 7) := by
  intro p hp
  rw [roundDisk_interior 0 (by norm_num : (0 : ℝ) < 7)]
  exact ⟨capPlaneChart.symm p, mem_ball_zero_iff.mpr (core_complex_norm hp),
    capPlaneChart.apply_symm_apply p⟩

theorem finite_model_cap_inside (i : {i : Fin 4 // i ≠ 0}) : finiteModelCap i ⊆ ball 0 7 := by
  rintro _ ⟨p, hp, rfl⟩
  exact mem_ball_zero_iff.mpr (core_complex_norm (model_inner_subset_core i hp))

theorem finite_model_cap_geometry (i : {i : Fin 4 // i ≠ 0}) :
    IsCompact (finiteModelCap i) ∧ Convex ℝ (finiteModelCap i) ∧
      (interior (finiteModelCap i)).Nonempty := by
  have hp : 0 < modelRadius i.val := by rw [inner_radius i.val i.property]; norm_num
  refine ⟨(isCompact_closedBall _ _).image capPlaneChart.symm.continuous,
    (convex_closedBall _ _).linear_image Complex.equivRealProdCLM.symm.toContinuousLinearMap.toLinearMap, ?_⟩
  change (interior (capPlaneChart.symm '' closedBall (modelCenter i.val) (modelRadius i.val))).Nonempty
  rw [← capPlaneChart.symm.image_interior, interior_closedBall _ hp.ne']
  exact ⟨_, mem_image_of_mem _ (mem_ball_self hp)⟩

theorem finite_model_caps_disjoint :
    Pairwise fun i j => Disjoint (finiteModelCap i) (finiteModelCap j) := by
  intro i j hij
  exact Set.disjoint_image_of_injective capPlaneChart.symm.injective
    (inner_disjoint i.val j.val i.property j.property (fun h => hij (Subtype.ext h)))

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankModelCaps
