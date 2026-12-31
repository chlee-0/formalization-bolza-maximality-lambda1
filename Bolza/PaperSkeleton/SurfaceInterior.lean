/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SurfaceDescent
import Bolza.SpectralTrace.EigenRegularityInterior

namespace Bolza.PaperSkeleton.Model
open Topology MeasureTheory Laplacian Set InnerProductSpace
open scoped UpperHalfPlane Manifold ContDiff Distributions InnerProductSpace
open Bolza.SpectralTrace.EigenRegularityCoordinates Bolza.SpectralTrace.EigenRegularityInterior

/-- Local weak data on the cover suffice for a smooth representative downstairs. -/
theorem smooth_lift_of_coordinate_data (X : Surface) {u : X.carrier → ℝ} (hu : Measurable u)
    {e : ℝ} (h : LocalWeakData e (coordinateLift (u ∘ X.projection))) :
    ∃ g : X.carrier → ℝ, ContMDiff 𝓘(ℝ, ThinPartFermi.Plane) 𝓘(ℝ, ℝ) ∞ g ∧ g =ᵐ[volume X] u ∧
      ∃ v : Plane → ℝ, ContDiffOn ℝ ∞ v upper ∧ g ∘ X.projection = onUpper v ∧
        EqOn (Δ v) (fun x => potential e x * v x) upper := by
  obtain ⟨v, hv, ha, hp⟩ := smooth_of_local_data h
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (onUpper v) := by
    intro z
    have hm : (z : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := z.im_pos
    have hd := (smooth_onUpper hv).contDiffAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hm)
    have hz : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ UpperHalfPlane.coe z :=
      UpperHalfPlane.contMDiff_coe z
    have hr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ UpperHalfPlane.coe z := by
      rw [← contMDiffWithinAt_univ] at hz ⊢
      obtain ⟨hc, hdif⟩ := contMDiffWithinAt_iff.mp hz
      exact contMDiffWithinAt_iff.mpr ⟨hc, hdif.restrict_scalars ℝ⟩
    have hc := (contMDiffAt_iff_contDiffAt.mpr hd).comp z hr
    simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using hc
  obtain ⟨g, hg, he, hl⟩ := smooth_representative X hu hs (ae_onUpper ha)
  exact ⟨g, hg, he, v, hv, hl, hp⟩

/-- Local weak data on the cover suffice for a smooth representative downstairs. -/
theorem smooth_of_coordinate_data (X : Surface) {u : X.carrier → ℝ} (hu : Measurable u)
    {e : ℝ} (h : LocalWeakData e (coordinateLift (u ∘ X.projection))) :
    ∃ g : X.carrier → ℝ, ContMDiff 𝓘(ℝ, ThinPartFermi.Plane) 𝓘(ℝ, ℝ) ∞ g ∧ g =ᵐ[volume X] u := by
  obtain ⟨g, hg, he, _⟩ := smooth_lift_of_coordinate_data X hu h
  exact ⟨g, hg, he⟩

/-- The descended representative satisfies the equation in the actual cover coordinates. -/
theorem smooth_coordinate_equation (X : Surface) {u : X.carrier → ℝ} (hu : Measurable u)
    {e : ℝ} (h : LocalWeakData e (coordinateLift (u ∘ X.projection))) :
    ∃ g : X.carrier → ℝ, ContMDiff 𝓘(ℝ, ThinPartFermi.Plane) 𝓘(ℝ, ℝ) ∞ g ∧
      g =ᵐ[volume X] u ∧ ∀ x ∈ upper,
        Δ (coordinateLift (g ∘ X.projection)) x =
          potential e x * coordinateLift (g ∘ X.projection) x := by
  obtain ⟨g, hg, he, v, hv, hl, hp⟩ := smooth_lift_of_coordinate_data X hu h
  refine ⟨g, hg, he, ?_⟩
  rw [hl]
  intro x hx
  have ha : coordinateLift (onUpper v) =ᶠ[𝓝 x] v := by
    filter_upwards [upper_open.mem_nhds hx] with y hy
    have hm : coordinates.symm y ∈ UpperHalfPlane.upperHalfPlaneSet := hy
    simp only [coordinateLift, Function.comp_apply, onUpper,
      UpperHalfPlane.ofComplex_apply_of_im_pos hm, LinearIsometryEquiv.apply_symm_apply]
  exact (laplacian_congr_nhds ha).eq_of_nhds.trans
    ((hp hx).trans (congrArg (fun t : ℝ => potential e x * t) ha.eq_of_nhds.symm))

/-- Pointwise equation on the hyperbolic cover for the descended function. -/
theorem smooth_hyperbolic_equation (X : Surface) {u : X.carrier → ℝ} (hu : Measurable u)
    {e : ℝ} (h : LocalWeakData e (coordinateLift (u ∘ X.projection))) :
    ∃ g : X.carrier → ℝ, ContMDiff 𝓘(ℝ, ThinPartFermi.Plane) 𝓘(ℝ, ℝ) ∞ g ∧
      g =ᵐ[volume X] u ∧ ∀ z : ℍ,
        TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun w => (g (X.projection w) : ℂ)) z =
          (e : ℂ) * (g (X.projection z) : ℂ) := by
  obtain ⟨g, hg, he, v, hv, hl, hp⟩ := smooth_lift_of_coordinate_data X hu h
  refine ⟨g, hg, he, fun z => ?_⟩
  simpa only [← hl, Function.comp_apply] using hyperbolic_of_pointwise hv hp z

end Bolza.PaperSkeleton.Model

#print axioms Bolza.PaperSkeleton.Model.smooth_of_coordinate_data
#print axioms Bolza.PaperSkeleton.Model.smooth_lift_of_coordinate_data
#print axioms Bolza.PaperSkeleton.Model.smooth_coordinate_equation
#print axioms Bolza.PaperSkeleton.Model.smooth_hyperbolic_equation
