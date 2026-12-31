/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalTargetCapSupports
public import Bolza.CutMeshPlanarNormalLocalCapTransport
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalTargetInnerCaps

open Set Metric Topology
open ThinPartFermi (Plane)
open ThetaFamily.DoublePlanarCollar (cuffRadius cuffRadius_pos)
open CutMeshPlanarNormalPlaneInSphere CutMeshPlanarNormalReferenceCaps
open CutMeshPlanarNormalTargetCapSupports CutMeshPlanarNormalLocalCapTransport

local notation "cuffCenter" => ThetaFamily.DoublePlanarCollar.center

private theorem image_eq_of_pointwise_fixed (E : Plane ≃ₜ Plane) {A : Set Plane}
    (h : ∀ x ∈ A, E x = x) : E '' A = A := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [h y hy]
  · intro hx
    exact ⟨x, hx, h x hx⟩

theorem onePoint_image_includePlane (E : Plane ≃ₜ Plane) (A : Set Plane) :
    E.onePointCongr '' (includePlane '' A) = includePlane '' (E '' A) := by
  rw [image_image]
  change (includePlane ∘ E) '' A = _
  rw [image_comp]

private theorem exterior_refCap_fixed (E : Plane ≃ₜ Plane)
    (hfix : ∀ x ∉ closedBall (0 : Plane) 2, E x = x) :
    E.onePointCongr '' refCap 0 = refCap 0 := by
  have hpoint (z : OnePoint Plane) (hz : z ∈ refCap 0) : E.onePointCongr z = z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe x =>
      have hz' : includePlane x ∉ includePlane '' ball (0 : Plane) 3 := by
        simpa [refCap, ThetaFamily.DoublePlanarCollar.center, cuffRadius] using hz
      have hn : x ∉ closedBall (0 : Plane) 2 := fun hx =>
        hz' (mem_image_of_mem includePlane (closedBall_subset_ball (by norm_num) hx))
      exact congrArg includePlane (hfix x hn)
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [hpoint y hy]
  · intro hz
    exact ⟨z, hz, hpoint z hz⟩

/-- Match the two finite caps inside their disjoint supports, preserving the
reference exterior cap. -/
theorem exists_adjust_reference_inner_caps {A B : Set Plane}
    (hA : IsCompact A) (hB : IsCompact B) (hvA : Convex ℝ A) (hvB : Convex ℝ B)
    (hiA : cuffCenter 1 ∈ interior A) (hiB : cuffCenter 2 ∈ interior B)
    (hsA : A ⊆ interior (innerSupport 1)) (hsB : B ⊆ interior (innerSupport 2)) :
    ∃ H : OnePoint Plane ≃ₜ OnePoint Plane,
      H '' refCap 0 = refCap 0 ∧
      H '' (includePlane '' A) = refCap 1 ∧ H '' (includePlane '' B) = refCap 2 := by
  have h₁ : (1 : Fin 3) ≠ 0 := by decide +kernel
  have h₂ : (2 : Fin 3) ≠ 0 := by decide +kernel
  let S := closedBall (cuffCenter 1) (cuffRadius 1)
  let T := closedBall (cuffCenter 2) (cuffRadius 2)
  have hs : cuffCenter 1 ∈ interior S := by
    change cuffCenter 1 ∈ interior (closedBall (cuffCenter 1) (cuffRadius 1))
    rw [interior_closedBall _ (cuffRadius_pos 1).ne']
    exact mem_ball_self (cuffRadius_pos 1)
  have ht : cuffCenter 2 ∈ interior T := by
    change cuffCenter 2 ∈ interior (closedBall (cuffCenter 2) (cuffRadius 2))
    rw [interior_closedBall _ (cuffRadius_pos 2).ne']
    exact mem_ball_self (cuffRadius_pos 2)
  obtain ⟨E, he, hfixE⟩ := exists_supported_cap_transport hA (isCompact_closedBall _ _)
    (isCompact_closedBall _ _) hvA (convex_closedBall _ _) (convex_closedBall _ _) hiA hs hsA
    (model_inner_in_support 1 h₁)
  obtain ⟨F, hf, hfixF⟩ := exists_supported_cap_transport hB (isCompact_closedBall _ _)
    (isCompact_closedBall _ _) hvB (convex_closedBall _ _) (convex_closedBall _ _) hiB ht hsB
    (model_inner_in_support 2 h₂)
  have hEB : E '' B = B := image_eq_of_pointwise_fixed E (fun x hx =>
    hfixE x (fun h => (Set.disjoint_left.mp innerSupport_disjoint) (interior_subset h)
      (interior_subset (hsB hx))))
  have hFS : F '' S = S := image_eq_of_pointwise_fixed F (fun x hx =>
    hfixF x (fun h => (Set.disjoint_left.mp innerSupport_disjoint)
      (interior_subset (model_inner_in_support 1 h₁ hx)) (interior_subset h)))
  let L := E.trans F
  have hLA : L '' A = S := by
    change (F ∘ E) '' A = S
    rw [image_comp, he, hFS]
  have hLB : L '' B = T := by
    change (F ∘ E) '' B = T
    rw [image_comp, hEB, hf]
  have hfix (x : Plane) (hx : x ∉ closedBall (0 : Plane) 2) : L x = x := by
    change F (E x) = x
    rw [hfixE x (fun hm => hx (innerSupport_core 1 h₁ (interior_subset hm))),
      hfixF x (fun hm => hx (innerSupport_core 2 h₂ (interior_subset hm)))]
  refine ⟨L.onePointCongr, exterior_refCap_fixed L hfix, ?_, ?_⟩
  · rw [onePoint_image_includePlane, hLA, refCap, if_neg h₁]
  · rw [onePoint_image_includePlane, hLB, refCap, if_neg h₂]

end Bolza.CutMeshPlanarNormalTargetInnerCaps
