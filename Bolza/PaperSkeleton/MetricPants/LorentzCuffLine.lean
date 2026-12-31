/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Lines
public import Bolza.PaperSkeleton.MetricPants.BoundaryOrbits
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.LorentzCuffLine

open Set Model Theta Real HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.CuffLifts
open ClosedGeodesics Straightening.Carriers ThinPartBisectorGeodesics
open scoped UpperHalfPlane

private theorem normal_pairing_sq (u v w : Vec) :
    form w (normal u v) ^ 2 =
      form u u * form v w ^ 2 + form v v * form u w ^ 2 + form w w * form u v ^ 2 -
        form u u * form v v * form w w - 2 * form u v * form v w * form u w := by
  unfold normal form
  dsimp only
  ring

private theorem normal_pairing_sq_image (e : ℍ ≃ᵢ ℍ) (p q w : ℍ) :
    form (coord (e w)) (normal (coord (e p)) (coord (e q))) ^ 2 =
      form (coord w) (normal (coord p) (coord q)) ^ 2 := by
  simp only [normal_pairing_sq, form_coord, e.dist_eq]

private abbrev bottom : ℍ := verticalLine 0 0
private abbrev top : ℍ := verticalLine 0 1

private theorem bottom_top_dist : dist bottom top = 1 := by
  rw [(verticalLine_laws 0).1.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_one]

private theorem vertical_first (t : ℝ) : (coord (verticalLine 0 t)).1 = 0 := by
  have h : verticalLine 0 t ∈ range (verticalLine 0) := mem_range_self t
  rw [verticalLine_range] at h
  change (verticalLine 0 t).re / (verticalLine 0 t).im = 0
  rw [show (verticalLine 0 t).re = 0 from h, zero_div]

private theorem vertical_normal_test (w : ℍ) :
    form (coord w) (normal (coord bottom) (coord top)) = 0 ↔ w.re = 0 := by
  have h₀ := vertical_first 0
  have h₁ := vertical_first 1
  let n := normal (coord bottom) (coord top)
  have h₂ : n.2.1 = 0 := by simp [n, normal, h₀, h₁]
  have h₃ : n.2.2 = 0 := by simp [n, normal, h₀, h₁]
  have hnorm : form n n = sinh 1 ^ 2 := by
    change form (normal (coord bottom) (coord top)) (normal (coord bottom) (coord top)) = _
    rw [form_normal_normal, form_coord_self, form_coord_self, form_coord, form_coord,
      dist_comm top bottom, bottom_top_dist]
    nlinarith only [cosh_sq_sub_sinh_sq (1 : ℝ)]
  have hn : n.1 ≠ 0 := by
    intro hz
    have hzero : form n n = 0 := by simp [form, hz, h₂, h₃]
    exact (pow_ne_zero 2 (sinh_pos_iff.mpr zero_lt_one).ne') (hnorm.symm.trans hzero)
  change form (coord w) n = 0 ↔ _
  simp [form, h₂, h₃, coord, hn, w.im_ne_zero]

private theorem image_vertical_normal_sq (e : ℍ ≃ᵢ ℍ) :
    let n := normal (coord (e bottom)) (coord (e top))
    form n n = sinh 1 ^ 2 := by
  dsimp only
  rw [form_normal_normal, form_coord_self, form_coord_self, form_coord, form_coord,
    e.dist_eq, e.dist_eq, dist_comm top bottom, bottom_top_dist]
  nlinarith only [cosh_sq_sub_sinh_sq (1 : ℝ)]

/-- A native isometry takes the vertical line to a Lorentz line. Its normal
comes from two points one unit apart and the metric Gram identity. -/
theorem lorentz_image_vertical (e : ℍ ≃ᵢ ℍ) :
    ∃ L : GeodesicLine, L.carrier = e '' {w : ℍ | w.re = 0} := by
  let n := normal (coord (e bottom)) (coord (e top))
  have hs : sinh (1 : ℝ) ≠ 0 := (sinh_pos_iff.mpr zero_lt_one).ne'
  let L : GeodesicLine := ⟨(sinh 1)⁻¹ • n, by
    rw [form_smul_left, form_smul_right, image_vertical_normal_sq e]
    field_simp [hs] <;> ring⟩
  refine ⟨L, ?_⟩
  ext z
  let w := e.symm z
  have hw : e w = z := e.apply_symm_apply z
  rw [← hw]
  constructor
  · intro hz
    have htest : form (coord (e w)) n = 0 := by
      change form (coord (e w)) ((sinh 1)⁻¹ • n) = 0 at hz
      rw [form_smul_right] at hz
      exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hs)
    have hsq := normal_pairing_sq_image e bottom top w
    change form (coord (e w)) n ^ 2 = _ at hsq
    rw [htest, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hsq
    have hzero : form (coord w) (normal (coord bottom) (coord top)) = 0 :=
      (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hsq.symm
    exact ⟨w, (vertical_normal_test w).mp hzero, rfl⟩
  · rintro ⟨v, hv, he⟩
    have hvw : v = w := e.injective he
    have hv' : v.re = 0 := hv
    have htest := (vertical_normal_test w).mpr (hvw ▸ hv')
    have hsq := normal_pairing_sq_image e bottom top w
    change form (coord (e w)) n ^ 2 = _ at hsq
    rw [htest, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hsq
    change form (coord (e w)) ((sinh 1)⁻¹ • n) = 0
    rw [form_smul_right, (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hsq, mul_zero]

/-- The actual incident axis of the signed cuff is the carrier of a
Lorentz line in the supplied half-plane. -/
theorem incident_axis_lorentz_line {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
    {A : Collars D} {b : Bool} {z : ℍ} (U : BoundaryLift A b z) :
    ∃ L : GeodesicLine, L.carrier = U.axis := by
  obtain ⟨k, hk⟩ := U.lifted
  let a := A.axis U.label
  let f := ThinPartUniformizingAction.nativeSL2 a.matrix
  obtain ⟨L, hL⟩ := lorentz_image_vertical ((k : ℍ ≃ᵢ ℍ) * f)
  refine ⟨L, hL.trans ?_⟩
  rw [← hk, liftedAxis, ← axisCarrier_eq_carrier a]
  have hf : f '' {w : ℍ | w.re = 0} = axisCarrier a := by
    ext u
    rw [mem_axisCarrier_iff a]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : w.re = 0 := hw
      simpa only [f, IsometryEquiv.symm_apply_apply] using hw'
    · intro hu
      exact ⟨f.symm u, hu, f.apply_symm_apply u⟩
  rw [← hf, image_image] <;> rfl

end Bolza.PaperSkeleton.MetricPants.LorentzCuffLine
