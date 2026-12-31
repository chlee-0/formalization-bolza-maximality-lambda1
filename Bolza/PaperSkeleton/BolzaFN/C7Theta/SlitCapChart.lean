/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSphericalCaps
public import Bolza.CutMeshPlanarNormalPlaneInSphere
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitOctantPath
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitStereographicBall
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapChart

open Set Metric Topology Module Submodule
open SphereMarking (Ambient Sphere axis)
open ThinPartFermi (Plane)
open CutMeshPlanarNormalPlaneInSphere (includePlane includePlane_mem_image_iff)
open SlitSphericalCaps (cap height caps_disjoint)
open SlitOctantPath (direction direction_coord ne_zero_of_coord)

private def ones : Ambient := WithLp.toLp 2 (fun _ => 1)

private def pole : Sphere := direction ones (ne_zero_of_coord (i := 0) one_ne_zero)

private abbrev PolePlane := (ℝ ∙ pole.val)ᗮ

private def normalVec (i : Fin 3) : Ambient :=
  ![axis 2 - axis 1, axis 0 - axis 2, axis 1 - axis 0] i

private theorem height_inner (i : Fin 3) (p : Sphere) : inner ℝ (normalVec i) p.val = height i p := by
  fin_cases i <;>
    simp [normalVec, height, axis, inner_sub_left, EuclideanSpace.inner_single_left]

private theorem pole_height (i : Fin 3) : height i pole = 0 := by
  have h (j : Fin 3) : pole.val j = ‖ones‖⁻¹ * 1 := direction_coord _ _ _
  fin_cases i
  · change pole.val 2 - pole.val 1 = 0
    rw [h 2, h 1, sub_self]
  · change pole.val 0 - pole.val 2 = 0
    rw [h 0, h 2, sub_self]
  · change pole.val 1 - pole.val 0 = 0
    rw [h 1, h 0, sub_self]

private def normal (i : Fin 3) : PolePlane :=
  ⟨normalVec i, mem_orthogonal_singleton_iff_inner_left.mpr
    ((height_inner i pole).trans (pole_height i))⟩

private theorem normal_norm_sq (i : Fin 3) : ‖normal i‖ ^ 2 = 2 := by
  change ‖normalVec i‖ ^ 2 = 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  fin_cases i <;>
    norm_num [normalVec, axis, PiLp.sub_apply, PiLp.single_apply, Pi.single_apply]

private theorem radius_pos {d : ℝ} (hd : 0 < d) (hmax : d < 1) (i : Fin 3) :
    0 < (2 / d) ^ 2 * ‖normal i‖ ^ 2 - 4 := by
  have h : (2 : ℝ) ≤ 2 / d := (le_div_iff₀ hd).mpr (by linarith only [hmax])
  have hs := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2)
    ((by norm_num : (0 : ℝ) ≤ 2).trans h)).mpr h
  rw [normal_norm_sq]
  nlinarith only [hs]

private theorem pole_norm : ‖pole.val‖ = 1 := norm_eq_of_mem_sphere pole

private theorem plane_finrank : finrank ℝ Plane = finrank ℝ PolePlane := by
  have hne : pole.val ≠ 0 := by
    intro h
    have hn := pole_norm
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  letI dim : Fact (finrank ℝ Ambient = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
  rw [finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hne]
  norm_num [Plane, Module.finrank_prod]

/-- A common stereographic chart, with pole outside all three caps,
takes the chosen spherical caps to disjoint compact convex planar caps. -/
theorem exists_common_cap_chart {d : ℝ} (hd : 3 / 4 ≤ d) (hmax : d < 1) :
    ∃ (G : Sphere ≃ₜ OnePoint Plane) (C : Fin 3 → Set Plane),
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (∀ i, IsCompact (C i) ∧ Convex ℝ (C i) ∧ (interior (C i)).Nonempty) ∧
      ∀ i, G '' cap d i = includePlane '' C i := by
  let e := (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq plane_finrank).some
  let S := onePointHyperplaneHomeoUnitSphere pole_norm
  let L := e.toHomeomorph.onePointCongr.trans S
  let r (i : Fin 3) := Real.sqrt ((2 / d) ^ 2 * ‖normal i‖ ^ 2 - 4)
  let K (i : Fin 3) : Set PolePlane := closedBall ((2 / d) • normal i) (r i)
  let C (i : Fin 3) : Set Plane := e.symm '' K i
  have hd' : 0 < d := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hd
  have hr (i : Fin 3) : 0 < r i := Real.sqrt_pos.mpr (radius_pos hd' hmax i)
  have hC (i : Fin 3) (z : Plane) : z ∈ C i ↔ e z ∈ K i := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hw
    · intro hz
      exact ⟨e z, hz, e.symm_apply_apply z⟩
  have hL (z : Plane) : L (includePlane z) = S (e z : OnePoint PolePlane) := rfl
  have hInf : L OnePoint.infty = pole := Subtype.ext rfl
  have hmem (i : Fin 3) (z : Plane) : L (includePlane z) ∈ cap d i ↔ z ∈ C i := by
    change d ≤ height i (L (includePlane z)) ↔ _
    rw [hL, ← height_inner, hC]
    exact SlitStereographicBall.cap_iff_closedBall pole_norm (normal i) (e z) hd'
      (radius_pos hd' hmax i).le
  refine ⟨L.symm, C, ?_, ?_, fun i => ?_⟩
  · intro i j hij
    exact disjoint_left.mpr fun z hi hj =>
      disjoint_left.mp (caps_disjoint hd hij) ((hmem i z).mpr hi) ((hmem j z).mpr hj)
  · intro i
    have hCompact : IsCompact (K i) := isCompact_closedBall ((2 / d) • normal i) (r i)
    have hConvex : Convex ℝ (K i) := convex_closedBall ((2 / d) • normal i) (r i)
    refine ⟨hCompact.image e.symm.continuous,
      hConvex.linear_image e.symm.toContinuousLinearMap.toLinearMap, ?_⟩
    change (interior (e.symm.toHomeomorph '' K i)).Nonempty
    rw [← e.symm.toHomeomorph.image_interior]
    have hK : (interior (K i)).Nonempty := by
      unfold K
      rw [interior_closedBall _ (hr i).ne']
      exact ⟨_, mem_ball_self (hr i)⟩
    exact hK.image _
  · ext z
    have he : z ∈ L.symm '' cap d i ↔ L z ∈ cap d i := by
      constructor
      · rintro ⟨p, hp, rfl⟩
        simpa only [L.apply_symm_apply] using hp
      · intro hz
        exact ⟨L z, hz, L.symm_apply_apply z⟩
    rw [he]
    induction z using OnePoint.rec with
    | infty =>
      constructor
      · intro h
        have hh : d ≤ height i (L OnePoint.infty) := h
        rw [hInf, pole_height] at hh
        exact (hd'.not_ge hh).elim
      · rintro ⟨z, _, hz⟩
        exact (OnePoint.coe_ne_infty z hz).elim
    | coe z => exact (hmem i z).trans includePlane_mem_image_iff.symm

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapChart
