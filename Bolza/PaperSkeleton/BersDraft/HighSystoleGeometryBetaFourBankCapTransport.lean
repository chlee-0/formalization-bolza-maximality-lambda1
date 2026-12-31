/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankRoundChart
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankModelCaps
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaInnerCapTransport
import Bolza.CutMeshPlanarNormalCoreCapTransport
import Bolza.CutMeshPlanarNormalPlaneInSphere
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCapTransport

open Set Metric Topology
open ThinPartFermi (Plane)
open TorusTwoHoledCutModelBoundary
open HighSystoleGeometryBetaFourBankRoundChart HighSystoleGeometryBetaFourBankModelCaps
open HighSystoleGeometryBetaFourBankModel HighSystoleGeometryBetaInnerCapTransport
open CutMeshPlanarNormalCapTargetCoordinates CutMeshPlanarNormalCoreCapTransport
open CutMeshPlanarNormalPlaneInSphere CutMeshPlanarNormalSphereCapInversion

private theorem image_fixed {X : Type} [TopologicalSpace X] (H : X ≃ₜ X)
    {S : Set X} (h : ∀ x ∈ S, H x = x) : H '' S = S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [h y hy]
  · intro hx
    exact ⟨x, hx, h x hx⟩

private theorem sphere_image_coe {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : X ≃ₜ Y) (S : Set X) :
    H.onePointCongr '' (((↑) : X → OnePoint X) '' S) =
      ((↑) : Y → OnePoint Y) '' (H '' S) := by
  rw [image_image, image_image] <;> rfl

private theorem preserves_open_of_fixed_outside {U : Set ℂ} (H : ℂ ≃ₜ ℂ)
    (hf : ∀ x ∉ U, H x = x) : H '' U = U := by
  have h := image_fixed H (S := Uᶜ) hf
  calc
    H '' U = H '' (Uᶜ)ᶜ := by rw [compl_compl]
    _ = U := by rw [image_compl_eq H.bijective, h, compl_compl]

private theorem cap_positions_in_plane (A : Fin 4 → Set ℂ)
    (hc : ∀ i, IsCompact (A i)) (hv : ∀ i, Convex ℝ (A i))
    (hi : ∀ i, (interior (A i)).Nonempty) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ M : OnePoint ℂ ≃ₜ OnePoint Plane,
      M '' (includeComplex '' A 0) = (includePlane '' interior (roundDisk 0 7))ᶜ ∧
      ∀ i : {i : Fin 4 // i ≠ 0}, M '' (includeComplex '' A i.val) =
        includePlane '' closedBall (modelCenter i.val) (modelRadius i.val) := by
  obtain ⟨F, z, r, hout, hin, hsub, hdis⟩ := exists_four_cap_round_chart A hc hv hi hd
  let U := ball (0 : ℂ) 7
  let S (i : {i : Fin 4 // i ≠ 0}) := closedBall (z i) (r i)
  have hS (i : {i : Fin 4 // i ≠ 0}) : (interior (S i)).Nonempty := by
    change (interior (closedBall (z i) (r i))).Nonempty
    rw [interior_closedBall _ (hin i).1.ne']
    exact ⟨z i, mem_ball_self (hin i).1⟩
  obtain ⟨H, hH, hfix⟩ := exists_inner_cap_transport (U := U) isOpen_ball
    (convex_ball _ _).isPreconnected ⟨0, mem_ball_self (by norm_num)⟩ S finiteModelCap
    (fun i => isCompact_closedBall _ _) (fun i => (finite_model_cap_geometry i).1)
    (fun i => convex_closedBall _ _) (fun i => (finite_model_cap_geometry i).2.1)
    hS (fun i => (finite_model_cap_geometry i).2.2) hdis finite_model_caps_disjoint hsub finite_model_cap_inside
  let M := F.trans (H.onePointCongr.trans capPlaneChart.onePointCongr)
  have hM (i : Fin 4) : M '' (includeComplex '' A i) =
      capPlaneChart.onePointCongr '' (H.onePointCongr '' (F '' (includeComplex '' A i))) := by
    change ((capPlaneChart.onePointCongr ∘ H.onePointCongr) ∘ F) '' (includeComplex '' A i) = _
    rw [image_comp, image_comp]
  refine ⟨M, ?_, fun i => ?_⟩
  · rw [hM, hout, image_compl_eq H.onePointCongr.bijective, sphere_image_coe,
      preserves_open_of_fixed_outside H hfix, image_compl_eq capPlaneChart.onePointCongr.bijective,
      sphere_image_coe, roundDisk_interior 0 (by norm_num : (0 : ℝ) < 7)]
  · rw [hM, (hin i).2, sphere_image_coe, hH, sphere_image_coe]
    unfold finiteModelCap
    simp [image_image, Function.comp_def]

/-- Carry four disjoint convex caps in the finite complex chart to the
four caps of the compact four-holed model, including its exterior. -/
theorem exists_four_model_cap_transport (A : Fin 4 → Set ℂ)
    (hc : ∀ i, IsCompact (A i)) (hv : ∀ i, Convex ℝ (A i))
    (hi : ∀ i, (interior (A i)).Nonempty) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ F : OnePoint ℂ ≃ₜ OnePoint Plane, ∀ i, F '' (includeComplex '' A i) = modelCap i := by
  obtain ⟨M, hM₀, hM⟩ := cap_positions_in_plane A hc hv hi hd
  have hcore : closedBall (0 : Plane) 3 ⊆
      interior (roundDisk 0 7) ∩ interior (closedBall (0 : Plane) 4) := by
    refine subset_inter core_inside_round_model ?_
    rw [interior_closedBall _ (by norm_num : (4 : ℝ) ≠ 0)]
    exact closedBall_subset_ball (by norm_num)
  obtain ⟨H, hH, hfix⟩ := exists_exterior_transport_fixed_ball (roundDisk_compact 0 7)
    (isCompact_closedBall (0 : Plane) 4) (roundDisk_convex 0 7) (convex_closedBall (0 : Plane) 4)
    (by norm_num : 0 < (3 : ℝ)) hcore
  refine ⟨M.trans H, fun i => ?_⟩
  change (H ∘ M) '' (includeComplex '' A i) = _
  rw [image_comp]
  by_cases he : i = 0
  · subst i
    rw [hM₀, hH, modelCap, if_pos rfl, interior_closedBall _ (by norm_num : (4 : ℝ) ≠ 0)] <;> rfl
  · let j : {i : Fin 4 // i ≠ 0} := ⟨i, he⟩
    have h := hM j
    change M '' (includeComplex '' A i) = includePlane '' closedBall (modelCenter i) (modelRadius i) at h
    rw [h, modelCap, if_neg he]
    apply image_fixed H
    rintro _ ⟨x, hx, rfl⟩
    exact hfix x (model_inner_subset_core j hx)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCapTransport
