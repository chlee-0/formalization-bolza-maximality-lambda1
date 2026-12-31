/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.CrosscutSeparation

open Set Metric TauCeti
open scoped Topology

private theorem eq_antipode_of_im_zero (u w : ℂ) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hi : (u⁻¹ * w).im = 0) : w = -u ∨ w = u := by
  let z := u⁻¹ * w
  have hiz : z.im = 0 := hi
  have he : z = (z.re : ℂ) := Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact hiz)
  have hz : ‖z‖ = 1 := by simp [z, norm_mul, norm_inv, hu, hw]
  have hreal : |z.re| = 1 := by
    calc
      |z.re| = ‖(z.re : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖z‖ := congrArg norm he.symm
      _ = 1 := hz
  have hune : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have huz : u * z = w := by simp [z, ← mul_assoc, hune]
  rcases le_total 0 z.re with h | h
  · right
    rw [abs_of_nonneg h] at hreal
    have hz' : z = 1 := he.trans (by rw [hreal, Complex.ofReal_one])
    simpa [hz'] using huz.symm
  · left
    rw [abs_of_nonpos h] at hreal
    have hminus : z.re = -1 := by linarith
    have hz' : z = -1 := he.trans (by rw [hminus]; simp)
    simpa [hz'] using huz.symm

private theorem arc_cannot_contain_both_antipodes {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hsame : v ≠ u) (hopp : v ≠ -u)
    (α : Path (-u) u) (hi : Function.Injective α) (hs : range α ⊆ sphere 0 1)
    (hn : -v ∈ range α) (hp : v ∈ range α) : False := by
  obtain ⟨s, hs'⟩ := hn
  obtain ⟨t, ht'⟩ := hp
  have hint (r : unitInterval) (hr₀ : α r ≠ -u) (hr₁ : α r ≠ u) :
      r ∈ Ioo (0 : unitInterval) 1 := by
    constructor
    · apply lt_of_le_of_ne (show (0 : unitInterval) ≤ r from r.property.1)
      intro he
      subst r
      exact hr₀ α.source
    · apply lt_of_le_of_ne (show r ≤ (1 : unitInterval) from r.property.2)
      intro he
      subst r
      exact hr₁ α.target
  have hsI := hint s (by rw [hs']; exact fun h => hsame (neg_injective h)) (by
    rw [hs']; exact fun h => hopp (by simpa using congrArg Neg.neg h))
  have htI := hint t (by rwa [ht']) (by rwa [ht'])
  let f : unitInterval → ℝ := fun r => (u⁻¹ * α r).im
  have hf : Continuous f := Complex.continuous_im.comp (continuous_const.mul α.continuous)
  have hsum : f s = -f t := by
    change (u⁻¹ * α s).im = -(u⁻¹ * α t).im
    rw [hs', ht', mul_neg, Complex.neg_im]
  have hz : (0 : ℝ) ∈ f '' Ioo (0 : unitInterval) 1 := by
    rcases le_total 0 (f t) with h | h
    · exact isPreconnected_Ioo.intermediate_value hsI htI hf.continuousOn ⟨by linarith, h⟩
    · exact isPreconnected_Ioo.intermediate_value htI hsI hf.continuousOn ⟨h, by linarith⟩
  obtain ⟨r, hr, hfr⟩ := hz
  have hnorm := mem_sphere_zero_iff_norm.mp (hs (mem_range_self r))
  rcases eq_antipode_of_im_zero u (α r) hu hnorm hfr with h | h
  · exact hr.1.ne' (hi (h.trans α.source.symm))
  · exact hr.2.ne (hi (h.trans α.target.symm))

private theorem hull_isClosed {J : Set ℂ} (hJ : IsJordanCurve J) :
    IsClosed (filledHull J) := by
  rw [← hJ.closure_filledHull_sdiff]
  exact isClosed_closure

private theorem in_disk_of_crosscut {u : ℂ} {a : Path (-u) u}
    (ha : a.IsCrosscut (ball (0 : ℂ) 1)) : range a ⊆ closedBall 0 1 := by
  simpa only [closure_ball (0 : ℂ) one_ne_zero] using ha.range_subset_closure

/-- Crosscuts whose endpoints lie on distinct diameters meet. The two
filled hulls of the first cut have different open semicircles on their boundaries. -/
theorem crosscuts_intersect {u v : ℂ} (a : Path (-u) u) (b : Path (-v) v)
    (ha : a.IsCrosscut (ball (0 : ℂ) 1)) (hb : b.IsCrosscut (ball (0 : ℂ) 1))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hsame : v ≠ u) (hopp : v ≠ -u) :
    (range a ∩ range b).Nonempty := by
  obtain ⟨α, β, hα, hβ, hU, _, hJα, hJβ, hcover, hinter⟩ :=
    ha.exists_filledHull_union_filledHull_eq_closedBall
  have hαs : range α ⊆ sphere (0 : ℂ) 1 := hU ▸ subset_union_left
  have hβs : range β ⊆ sphere (0 : ℂ) 1 := hU ▸ subset_union_right
  have hαedge := ha.filledHull_range_union_range_inter_sphere hαs
  have hβedge := ha.filledHull_range_union_range_inter_sphere hβs
  by_contra h
  have hd : range b ∩ (filledHull (range a ∪ range α) ∩ filledHull (range a ∪ range β)) = ∅ := by
    rw [hinter]
    exact eq_empty_of_forall_notMem fun _ hz => h ⟨_, hz.2, hz.1⟩
  have hbcover : range b ⊆ filledHull (range a ∪ range α) ∪ filledHull (range a ∪ range β) := by
    rw [hcover]
    exact in_disk_of_crosscut hb
  have hc := isPreconnected_iff_subset_of_disjoint_closed.mp (isPreconnected_range b.continuous) _ _
    (hull_isClosed hJα) (hull_isClosed hJβ) hbcover hd
  have hv₀ : -v ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (by simpa using hv)
  have hv₁ : v ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hv
  have hb₀ : -v ∈ range b := ⟨0, b.source⟩
  have hb₁ : v ∈ range b := ⟨1, b.target⟩
  rcases hc with hc | hc
  · exact arc_cannot_contain_both_antipodes hu hv hsame hopp α hα hαs
      (show -v ∈ range α by rw [← hαedge]; exact ⟨hc hb₀, hv₀⟩)
      (show v ∈ range α by rw [← hαedge]; exact ⟨hc hb₁, hv₁⟩)
  · exact arc_cannot_contain_both_antipodes hu hv hsame hopp β hβ hβs
      (show -v ∈ range β by rw [← hβedge]; exact ⟨hc hb₀, hv₀⟩)
      (show v ∈ range β by rw [← hβedge]; exact ⟨hc hb₁, hv₁⟩)

end Bolza.PaperSkeleton.Straightening.CrosscutSeparation
