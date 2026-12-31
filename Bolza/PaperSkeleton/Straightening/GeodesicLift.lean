/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.Carriers
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.GeodesicLift

open Set Model ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsLoops Geodesics
open Carriers VerticalGeometry ThinPartUniformizingAction
open scoped UpperHalfPlane ENNReal

variable {X : Surface} {g : X.group}

private theorem lift_dist_sum_le (G : C(unitInterval, ℍ)) (t : unitInterval) (ell : ℝ)
    (hell : 0 ≤ ell) (hvar : eVariationOn G univ = ENNReal.ofReal ell) :
    dist (G 0) (G t) + dist (G t) (G 1) ≤ ell := by
  have h := eVariationOn.add_le_union (f := (G : unitInterval → ℍ))
    (s := {0, t}) (t := {t, 1}) (by
      intro x hx y hy
      simp only [mem_insert_iff, mem_singleton_iff] at hx hy
      have ht₀ : (0 : unitInterval) ≤ t := t.property.1
      have ht₁ : t ≤ (1 : unitInterval) := t.property.2
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · simpa only [hx, hy] using ht₀
      · simpa only [hx, hy] using (zero_le_one : (0 : unitInterval) ≤ 1)
      · simpa only [hx, hy] using (le_rfl : t ≤ t)
      · simpa only [hx, hy] using ht₁)
  have he := h.trans (eVariationOn.mono G (subset_univ _))
  rw [eVariationOn.pair, eVariationOn.pair, hvar, edist_dist, edist_dist,
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at he
  exact (ENNReal.ofReal_le_ofReal_iff hell).mp he

private theorem vertical_of_dist_sum {z w v : ℍ} (hz : z.re = 0) (hw : w.re = 0)
    (h : dist z v + dist v w ≤ dist z w) : v.re = 0 := by
  have h₀ := UpperHalfPlane.dist_log_im_le z v
  have h₁ := UpperHalfPlane.dist_log_im_le v w
  have ht := dist_triangle (Real.log z.im) (Real.log v.im) (Real.log w.im)
  rw [← UpperHalfPlane.dist_of_re_eq (hz.trans hw.symm)] at ht
  have he : dist z v = dist (Real.log z.im) (Real.log v.im) := by linarith
  exact ((dist_eq_log_im_iff z v).mp he).symm.trans hz

private theorem lift_on_axis (a : AxisData X g) (G : C(unitInterval, ℍ))
    (hend : G 1 = (g : ℍ ≃ᵢ ℍ) (G 0))
    (hvar : eVariationOn G univ = ENNReal.ofReal (translationLength X g)) :
    ∃ r : ℝ, G 0 = axisLift a r ∧ G 1 = axisLift a (r + 1) ∧
      ∀ t : unitInterval, G t ∈ axisCarrier a := by
  have h₀ : G 0 ∈ carrier g := by
    change dist (G 0) ((g : ℍ ≃ᵢ ℍ) (G 0)) = translationLength X g
    have hd := lift_dist_sum_le G 0 _ a.positive.le hvar
    rw [dist_self, zero_add, hend] at hd
    exact le_antisymm hd (translationLength_le X g (G 0))
  rw [← axisCarrier_eq_carrier a] at h₀
  obtain ⟨r, hr⟩ := h₀
  have h₁ : G 1 = axisLift a (r + 1) := by rw [hend, ← hr, axisLift_add_one]
  have hd : dist (G 0) (G 1) = translationLength X g := by
    rw [← hr, h₁, axisLift_dist, show r - (r + 1) = -1 by ring, abs_neg, abs_one, mul_one]
  refine ⟨r, hr.symm, h₁, fun t => ?_⟩
  have h₁' : G 1 ∈ axisCarrier a := ⟨r + 1, h₁.symm⟩
  let e := (nativeSL2 a.matrix).symm
  rw [mem_axisCarrier_iff]
  apply vertical_of_dist_sum ((mem_axisCarrier_iff a (G 0)).mp ⟨r, hr⟩)
    ((mem_axisCarrier_iff a (G 1)).mp h₁')
  change dist (e (G 0)) (e (G t)) + dist (e (G t)) (e (G 1)) ≤ dist (e (G 0)) (e (G 1))
  rw [e.dist_eq, e.dist_eq, e.dist_eq, hd]
  exact lift_dist_sum_le G t _ a.positive.le hvar

private theorem lift_contains_axis_period (a : AxisData X g) (G : C(unitInterval, ℍ)) (r : ℝ)
    (h₀ : G 0 = axisLift a r) (h₁ : G 1 = axisLift a (r + 1))
    (hG : ∀ t : unitInterval, G t ∈ axisCarrier a) :
    ∀ s ∈ Ico r (r + 1), ∃ t : unitInterval, (t : ℝ) < 1 ∧ G t = axisLift a s := by
  let F := axisParameter a ∘ G
  let e := (nativeSL2 a.matrix).symm
  have hF : Continuous F := by
    change Continuous (fun t : unitInterval =>
      Real.log (e (G t)).im / translationLength X g)
    exact ((UpperHalfPlane.continuous_im.comp (e.continuous.comp G.continuous)).log
      (fun t => (e (G t)).im_ne_zero)).div_const _
  have hF₀ : F 0 = r := by
    change axisParameter a (G 0) = r
    rw [h₀, axisParameter_axisLift]
  have hF₁ : F 1 = r + 1 := by
    change axisParameter a (G 1) = r + 1
    rw [h₁, axisParameter_axisLift]
  intro s hs
  have hIV := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from zero_le_one) hF.continuousOn
  have hs' : s ∈ Icc (F 0) (F 1) := by
    rw [hF₀, hF₁]
    exact ⟨hs.1, hs.2.le⟩
  obtain ⟨t, _, ht⟩ := hIV hs'
  refine ⟨t, ?_, ?_⟩
  · apply lt_of_le_of_ne t.property.2
    intro he
    have ht1 : t = 1 := Subtype.ext he
    rw [ht1, hF₁] at ht
    exact hs.2.ne ht.symm
  · obtain ⟨u, hu⟩ := hG t
    change axisParameter a (G t) = s at ht
    rw [← hu, axisParameter_axisLift] at ht
    rw [← hu, ht]

/-- Any lift with the displacement length lies on the carrier and contains
a whole half-open axis period, with its right endpoint excluded downstairs. -/
theorem simpleGeodesic_axis_lift (c : SimpleGeodesic X) (a : AxisData X g)
    (hc : Represents X g c.path) (hlen : c.length = translationLength X g) :
    ∃ (G : C(unitInterval, ℍ)) (r : ℝ), X.projection ∘ G = c.path ∧
      (∀ t : unitInterval, G t ∈ axisCarrier a) ∧
      ∀ s ∈ Ico r (r + 1), ∃ t : unitInterval, (t : ℝ) < 1 ∧ G t = axisLift a s := by
  obtain ⟨G, hG, hend⟩ := hc
  have hvar : eVariationOn G univ = ENNReal.ofReal (translationLength X g) :=
    (projection_variation X c.path G hG).symm.trans (c.variation.trans (congrArg ENNReal.ofReal hlen))
  obtain ⟨r, h₀, h₁, haxis⟩ := lift_on_axis a G hend hvar
  exact ⟨G, r, hG, haxis, lift_contains_axis_period a G r h₀ h₁ haxis⟩

end Bolza.PaperSkeleton.Straightening.GeodesicLift
