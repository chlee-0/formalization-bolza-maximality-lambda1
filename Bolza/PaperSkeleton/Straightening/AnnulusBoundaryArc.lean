/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.AnnulusDiskDilation
public import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.AnnulusBoundaryArc

open Set Metric AnnulusDiskDilation
open scoped Topology

private theorem abs_mul_parameter_lt {r : ℝ} (hr : |r| < 1) (t : unitInterval) :
    |(t : ℝ) * r| < 1 := by
  rw [abs_mul, abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (abs_nonneg r) t.property.2).trans_lt hr

private theorem path_on_boundary {r : ℝ} (hr : |r| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    Continuous (fun t : unitInterval => diskShift ((t : ℝ) * r) z) := by
  let f : unitInterval → ℂ := fun t => (((t : ℝ) * r : ℝ) : ℂ)
  have hc : Continuous f := Complex.continuous_ofReal.comp
    (continuous_subtypeVal.mul continuous_const)
  have hn (t : unitInterval) : 1 - f t * z ≠ 0 := by
    have h : ‖f t * z‖ < 1 := by
      change ‖((((t : ℝ) * r : ℝ) : ℂ)) * z‖ < 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one]
      exact abs_mul_parameter_lt hr t
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at h
    exact (lt_irrefl _) h
  exact (continuous_const.sub hc).div (continuous_const.sub (hc.mul continuous_const)) hn

private theorem mapsTo_arc {r : ℝ} (hr : |r| < 1) (α β : Path (-1 : ℂ) 1)
    (hcover : range α ∪ range β = sphere 0 1) (hinter : range α ∩ range β = {-1, 1}) :
    MapsTo (diskShift r) (range α) (range α) := by
  intro z hz
  by_cases hneg : z = -1
  · rw [show diskShift r z = z by rw [hneg, diskShift_neg_one hr]]
    exact hz
  by_cases hpos : z = 1
  · rw [show diskShift r z = z by rw [hpos, diskShift_one hr]]
    exact hz
  have hzs : z ∈ sphere (0 : ℂ) 1 := by rw [← hcover]; exact Or.inl hz
  have hzD := sphere_subset_closedBall hzs
  let F : unitInterval → ℂ := fun t => diskShift ((t : ℝ) * r) z
  have hc : Continuous F := path_on_boundary hr (mem_sphere_zero_iff_norm.mp hzs)
  have hs : range F ⊆ range α ∪ range β := by
    rw [hcover]
    rintro _ ⟨t, rfl⟩
    exact diskShift_sphere (abs_mul_parameter_lt hr t) hzs
  have hw : range F ∩ (range α ∩ range β) = ∅ := by
    rw [hinter]
    apply eq_empty_of_forall_notMem
    rintro w ⟨⟨t, htw⟩, he⟩
    change diskShift ((t : ℝ) * r) z = w at htw
    have hi := (diskShift_bijOn (abs_mul_parameter_lt hr t)).injOn
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl
    · have h : (-1 : ℂ) ∈ closedBall 0 1 := by simp
      exact hneg (hi hzD h (htw.trans (diskShift_neg_one (abs_mul_parameter_lt hr t)).symm))
    · have h : (1 : ℂ) ∈ closedBall 0 1 := by simp
      exact hpos (hi hzD h (htw.trans (diskShift_one (abs_mul_parameter_lt hr t)).symm))
  have hF₀ : F 0 = z := by change diskShift (0 * r) z = z; simp [diskShift]
  have hF₁ : F 1 = diskShift r z := by change diskShift (1 * r) z = _; rw [one_mul]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp (isPreconnected_range hc) _ _
      (isCompact_range α.continuous).isClosed (isCompact_range β.continuous).isClosed hs hw with h | h
  · exact h ⟨1, hF₁⟩
  · have he : z ∈ ({-1, 1} : Set ℂ) := by
      rw [← hinter]
      exact ⟨hz, h ⟨0, hF₀⟩⟩
    rcases (show z = -1 ∨ z = 1 by simpa only [mem_insert_iff, mem_singleton_iff] using he) with he | he
    · exact (hneg he).elim
    · exact (hpos he).elim

/-- Real disk shifts preserve each complementary boundary arc of the two
fixed endpoints, including for arbitrary continuous injective parametrizations. -/
theorem diskShift_image_boundary_arc {r : ℝ} (hr : |r| < 1) (α β : Path (-1 : ℂ) 1)
    (hcover : range α ∪ range β = sphere 0 1) (hinter : range α ∩ range β = {-1, 1}) :
    diskShift r '' range α = range α := by
  have hr' : |-r| < 1 := by rwa [abs_neg]
  refine Set.Subset.antisymm ((mapsTo_arc hr α β hcover hinter).image_subset) ?_
  intro z hz
  have hzs : z ∈ sphere (0 : ℂ) 1 := by rw [← hcover]; exact Or.inl hz
  have hzD := sphere_subset_closedBall hzs
  refine ⟨diskShift (-r) z, mapsTo_arc hr' α β hcover hinter hz, ?_⟩
  simpa only [neg_neg] using diskShift_leftInverse hr' hzD

end Bolza.PaperSkeleton.Straightening.AnnulusBoundaryArc
