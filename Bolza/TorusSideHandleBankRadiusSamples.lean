/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutSignedExtension
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleBankRadiusSamples

open Set Metric Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesicsLoops (projection_covering)
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial center)
open PaperSkeleton.BersDraft.CutTopologyHalfPatches (signedValue)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutSignedExtension
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

/-- Every native neighborhood of a lifted cuff point contains
points of either strict indexed collar sign. -/
theorem exists_strict_signed_radius (A : Collars c) (i : Fin n) (b : Bool)
    {U : Set ℍ} (hU : IsOpen U) {z : ℍ} (hz : z ∈ U)
    (hc : X.projection z ∈ range (c i).path) :
    ∃ u ∈ U, ∃ h : X.projection u ∈ A.tube i,
      0 < signedValue b (radius A i ⟨X.projection u, h⟩) := by
  obtain ⟨θ, hθ⟩ := (A.centerTrace i).symm.le hc
  let f (r : Radial) := ambientChart A i (r, θ)
  have hf : Continuous f := (ambientChart_openEmbedding A i).continuous.comp
    (continuous_id.prodMk continuous_const)
  let S := f ⁻¹' (X.projection '' U)
  have hS : IsOpen S := ((projection_covering X).isOpenMap _ hU).preimage hf
  have hzc : PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center ∈ S := by
    change f PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center ∈ X.projection '' U
    exact ⟨z, hz, hθ.symm⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap S hS) (0 : ℝ)
    (mem_image_of_mem (Subtype.val : Radial → ℝ) hzc)
  let t : ℝ := min ε 1 / 2
  have ht : 0 < t := half_pos (lt_min hε zero_lt_one)
  have hte : t < ε := (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_left _ _)
  have habs : |signedValue b t| = t := by
    cases b <;> simp [signedValue, abs_of_pos ht]
  have hmem : signedValue b t ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, habs]
    exact hte
  obtain ⟨r, hr, hrt⟩ := hball hmem
  obtain ⟨u, hu, he⟩ := hr
  have hchart : (A.chart i (r, θ)).val = X.projection u := he.symm
  let hT : X.projection u ∈ A.tube i := hchart ▸ (A.chart i (r, θ)).property
  refine ⟨u, hu, hT, ?_⟩
  have harg : (⟨X.projection u, hT⟩ : A.tube i) = A.chart i (r, θ) := Subtype.ext he
  rw [harg]
  change 0 < signedValue b ((A.chart i).symm (A.chart i (r, θ))).1.val
  rw [(A.chart i).symm_apply_apply]
  change 0 < signedValue b r.val
  rw [hrt]
  cases b <;> simpa [signedValue] using ht

end Bolza.TorusSideHandleBankRadiusSamples
