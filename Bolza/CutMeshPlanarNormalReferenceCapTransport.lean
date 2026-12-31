/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCapTargetCoordinates
public import Bolza.CutMeshPlanarNormalCoreCapTransport
public import Bolza.CutMeshPlanarNormalTargetInnerCaps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalReferenceCapTransport

open Set Topology Metric
open ThinPartFermi (Plane)
open ThetaFamily.DoublePlanarCollar (cuffRadius)
open CutMeshPlanarNormalPlaneInSphere CutMeshPlanarNormalReferenceCaps
open CutMeshPlanarNormalSphereCapInversion CutMeshPlanarNormalCapTargetCoordinates
open CutMeshPlanarNormalTargetCapSupports CutMeshPlanarNormalTargetInnerCaps
open CutMeshPlanarNormalCoreCapTransport CutMeshPlanarNormalCapRounding

local notation "cuffCenter" => ThetaFamily.DoublePlanarCollar.center

private theorem fixed_on_finite_image (H : OnePoint Plane ≃ₜ OnePoint Plane)
    (hH : ∀ x ∈ closedBall (0 : Plane) 2, H (includePlane x) = includePlane x)
    {A : Set Plane} (hA : A ⊆ closedBall (0 : Plane) 2) :
    H '' (includePlane '' A) = includePlane '' A := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hH x (hA hx)]
    exact mem_image_of_mem includePlane hx
  · rintro ⟨x, hx, rfl⟩
    exact ⟨includePlane x, mem_image_of_mem includePlane hx, hH x (hA hx)⟩

private theorem contained_in_inner_support {A : Set Plane} {i : Fin 3} (hi : i ≠ 0)
    (h : includePlane '' A ⊆ targetNeighborhood i) : A ⊆ interior (innerSupport i) := by
  intro x hx
  have hz := h (mem_image_of_mem includePlane hx)
  rw [targetNeighborhood, if_neg hi, includePlane_mem_image_iff] at hz
  rw [innerSupport_interior]
  exact hz

private theorem contains_core_of_exterior_subset {A : Set Plane}
    (h : (includePlane '' interior A)ᶜ ⊆ targetNeighborhood 0) :
    closedBall (0 : Plane) 2 ⊆ interior A := by
  intro x hx
  by_contra hn
  have ht := h (show includePlane x ∈ (includePlane '' interior A)ᶜ from
    fun hm => hn (includePlane_mem_image_iff.mp hm))
  rw [targetNeighborhood, if_pos rfl] at ht
  exact ht (mem_image_of_mem includePlane hx)

/-- Normalize three disjoint round closed caps to the three labelled
reference caps, including the reference exterior. -/
theorem exists_round_cap_reference_transport (c : Fin 3 → ℂ) (r : Fin 3 → ℝ)
    (hr : ∀ i, 0 < r i)
    (hdis : Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)))) :
    ∃ F : OnePoint ℂ ≃ₜ OnePoint Plane, ∀ i,
      F '' (includeComplex '' closedBall (c i) (r i)) = refCap i := by
  obtain ⟨K, hnear, hmark, hout, hin⟩ := exists_caps_in_target_plane c r hr hdis
  have h₁ : (1 : Fin 3) ≠ 0 := by decide +kernel
  have h₂ : (2 : Fin 3) ≠ 0 := by decide +kernel
  obtain ⟨p, s, _, hs⟩ := hout
  obtain ⟨p₁, s₁, _, he₁⟩ := hin 1 h₁
  obtain ⟨p₂, s₂, _, he₂⟩ := hin 2 h₂
  let A := roundDisk p₁ s₁
  let B := roundDisk p₂ s₂
  have hsA : A ⊆ interior (innerSupport 1) := by
    have h := hnear 1
    rw [he₁] at h
    exact contained_in_inner_support h₁ h
  have hsB : B ⊆ interior (innerSupport 2) := by
    have h := hnear 2
    rw [he₂] at h
    exact contained_in_inner_support h₂ h
  have hmarkA : cuffCenter 1 ∈ interior A := by
    have h := hmark 1 h₁
    rw [he₁, interior_includePlane_image] at h
    exact includePlane_mem_image_iff.mp h
  have hmarkB : cuffCenter 2 ∈ interior B := by
    have h := hmark 2 h₂
    rw [he₂, interior_includePlane_image] at h
    exact includePlane_mem_image_iff.mp h
  have hcoreS : closedBall (0 : Plane) 2 ⊆ interior (roundDisk p s) := by
    have h := hnear 0
    rw [hs] at h
    exact contains_core_of_exterior_subset h
  have hcoreT : closedBall (0 : Plane) 2 ⊆ interior (closedBall (0 : Plane) 3) := by
    rw [interior_closedBall _ (by norm_num : (3 : ℝ) ≠ 0)]
    exact closedBall_subset_ball (by norm_num)
  obtain ⟨E, he, hfix⟩ := exists_exterior_transport_fixed_ball (roundDisk_compact p s)
    (isCompact_closedBall (0 : Plane) 3) (roundDisk_convex p s) (convex_closedBall (0 : Plane) 3)
    (by norm_num : 0 < (2 : ℝ)) (fun _ hx => ⟨hcoreS hx, hcoreT hx⟩)
  have hE0 : E '' (K '' (includeComplex '' closedBall (c 0) (r 0))) = refCap 0 := by
    rw [hs, he, refCap, if_pos rfl, interior_closedBall _ (by norm_num : (3 : ℝ) ≠ 0)]
    simp [ThetaFamily.DoublePlanarCollar.center, cuffRadius]
  have hE1 : E '' (K '' (includeComplex '' closedBall (c 1) (r 1))) = includePlane '' A := by
    rw [he₁]
    exact fixed_on_finite_image E hfix (hsA.trans (interior_subset.trans (innerSupport_core 1 h₁)))
  have hE2 : E '' (K '' (includeComplex '' closedBall (c 2) (r 2))) = includePlane '' B := by
    rw [he₂]
    exact fixed_on_finite_image E hfix (hsB.trans (interior_subset.trans (innerSupport_core 2 h₂)))
  obtain ⟨L, hL0, hLA, hLB⟩ := exists_adjust_reference_inner_caps (roundDisk_compact p₁ s₁)
    (roundDisk_compact p₂ s₂) (roundDisk_convex p₁ s₁) (roundDisk_convex p₂ s₂) hmarkA hmarkB hsA hsB
  let F := K.trans (E.trans L)
  have hF (i : Fin 3) :
      F '' (includeComplex '' closedBall (c i) (r i)) =
        L '' (E '' (K '' (includeComplex '' closedBall (c i) (r i)))) := by
    change ((L ∘ E) ∘ K) '' (includeComplex '' closedBall (c i) (r i)) = _
    rw [image_comp, image_comp]
  refine ⟨F, fun i => ?_⟩
  rw [hF i]
  fin_cases i
  · change L '' (E '' (K '' (includeComplex '' closedBall (c 0) (r 0)))) = refCap 0
    rw [hE0, hL0]
  · change L '' (E '' (K '' (includeComplex '' closedBall (c 1) (r 1)))) = refCap 1
    rw [hE1, hLA]
  · change L '' (E '' (K '' (includeComplex '' closedBall (c 2) (r 2)))) = refCap 2
    rw [hE2, hLB]

/-- Normalize any three disjoint compact convex caps with nonempty
interior to the reference caps of the planar pants. -/
theorem exists_reference_cap_transport (cap : Fin 3 → Set Plane)
    (hdis : Pairwise (fun i j => Disjoint (cap i) (cap j)))
    (hc : ∀ i, IsCompact (cap i) ∧ Convex ℝ (cap i) ∧ (interior (cap i)).Nonempty) :
    ∃ F : OnePoint Plane ≃ₜ OnePoint Plane, ∀ i, F '' (includePlane '' cap i) = refCap i := by
  let C := capPlaneChart.symm
  let A := fun i => C '' cap i
  have hcA (i : Fin 3) : IsCompact (A i) := (hc i).1.image C.continuous
  have hvA (i : Fin 3) : Convex ℝ (A i) :=
    (hc i).2.1.linear_image Complex.equivRealProdCLM.symm.toContinuousLinearMap.toLinearMap
  have hiA (i : Fin 3) : (interior (A i)).Nonempty := by
    change (interior (C '' cap i)).Nonempty
    rw [← C.image_interior]
    exact (hc i).2.2.image C
  have hdA : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact (Set.disjoint_left.mp (hdis hij)) ((C.injective he).symm ▸ hx) hy
  classical
  choose c hcenter using hiA
  obtain ⟨E, r, he⟩ := exists_round_three_caps A c hcA hvA hcenter hdA
  have hd (i j : Fin 3) (hij : i ≠ j) : Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)) := by
    rw [← (he i).2, ← (he j).2]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    exact (Set.disjoint_left.mp (hdA hij)) ((E.injective heq).symm ▸ hx) hy
  obtain ⟨G, hg⟩ := exists_round_cap_reference_transport c r (fun i => (he i).1) hd
  refine ⟨C.onePointCongr.trans (E.onePointCongr.trans G), fun i => ?_⟩
  have hC (i : Fin 3) : C.onePointCongr '' (includePlane '' cap i) = includeComplex '' A i := by
    rw [image_image]
    change (includeComplex ∘ C) '' cap i = _
    rw [image_comp]
  have hE (i : Fin 3) : E.onePointCongr '' (includeComplex '' A i) =
      includeComplex '' closedBall (c i) (r i) := by
    rw [image_image]
    change (includeComplex ∘ E) '' A i = _
    rw [image_comp, (he i).2]
  change ((G ∘ E.onePointCongr) ∘ C.onePointCongr) '' (includePlane '' cap i) = _
  rw [image_comp, image_comp, hC i, hE i, hg i]

end Bolza.CutMeshPlanarNormalReferenceCapTransport
