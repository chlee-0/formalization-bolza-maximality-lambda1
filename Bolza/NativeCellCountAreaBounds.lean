/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeExactArea
public import Bolza.WPDiskVolume

/-! Coarse area bounds for the actual Bolza cell count. The lower bound
comes from the native embedded systole disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeCellCountAreaBounds

open Set Metric MeasureTheory GluedCurve Bundle WPNativeBolzaEvaluation
open scoped ENNReal Manifold UpperHalfPlane

private theorem density_continuous (R : ℝ) (hR : R < 1) :
    ContinuousOn WPDiskMeanValue.density (closedBall (0 : ℂ) R) := by
  unfold WPDiskMeanValue.density
  apply continuousOn_const.div
    ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).pow 2)
  intro z hz
  have hnorm : ‖z‖ < 1 := (mem_closedBall_zero_iff.mp hz).trans_lt hR
  have hsq : ‖z‖ ^ 2 < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr hnorm
  exact pow_ne_zero _ (sub_pos.mpr hsq).ne'

/-- Integration of the curvature `-1` Cayley density on the Euclidean disk. -/
theorem disk_area_integral (R : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1) :
    (∫ z in ball (0 : ℂ) R, WPDiskMeanValue.density z) =
      4 * Real.pi * ((1 - R ^ 2)⁻¹ - 1) := by
  rw [WPDiskMeanValue.disk_polar (density_continuous R hR1)]
  let f : ℝ → ℝ := fun r => r * (2 * Real.pi * (4 / (1 - r ^ 2) ^ 2))
  have hcircle (r : ℝ) (hr : r ∈ Ioo 0 R) :
      Real.circleAverage WPDiskMeanValue.density 0 r = 4 / (1 - r ^ 2) ^ 2 := by
    apply Real.circleAverage_const_on_circle
    intro z hz
    rw [WPDiskMeanValue.density, mem_sphere_zero_iff_norm.mp hz, abs_of_pos hr.1]
  have heq :
      (∫ r in Ioo 0 R, r * (2 * Real.pi * Real.circleAverage WPDiskMeanValue.density 0 r)) =
        ∫ r in Ioo 0 R, f r := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    simp only [hcircle r hr, f]
  rw [heq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR0]
  have hden (r : ℝ) (hr : r ∈ Icc 0 R) : 1 - r ^ 2 ≠ 0 := by
    have hr1 := hr.2.trans_lt hR1
    have hsq : r ^ 2 < 1 := by
      simpa only [one_pow] using (sq_lt_sq₀ hr.1 zero_le_one).mpr hr1
    exact (sub_pos.mpr hsq).ne'
  have hcont : ContinuousOn f (Icc 0 R) := by
    exact continuousOn_id.mul (continuousOn_const.mul
      (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
        (fun r hr => pow_ne_zero _ (hden r hr))))
  have hd (r : ℝ) (hr : r ∈ uIcc 0 R) :
      HasDerivAt (fun x : ℝ => 4 * Real.pi / (1 - x ^ 2)) (f r) r := by
    rw [uIcc_of_le hR0] at hr
    have ht : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * r)) r := by
      convert (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).pow 2) using 1 <;>
        first
        | rfl
        | (funext x; change 1 - x ^ 2 = 1 - x ^ 2; rfl)
        | (try simp) <;> ring
    convert (hasDerivAt_const r (4 * Real.pi)).div ht (hden r hr) using 1 <;> dsimp [f] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hR0)]
  norm_num [div_eq_mul_inv] <;> ring

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
variable (G : Geometry)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "src" => LocalMaximalityCurveDensityTransport.sourceVolume
  G.metric G.group G.disjoint G.quotient
local notation "vol" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "atlas" => LocalMaximalityCurveModelVolume.realAtlasVolume G.metric
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "edges" => Nat.card (ThinPartCellGluing.edges G.group UpperHalfPlane.I)
local notation "vertices" => Nat.card (ThinPartJunctionStars.quotientJunctions G.group UpperHalfPlane.I)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Under the native displacement input, the atlas contains the mass
of the embedded half-systole disk. -/
theorem atlas_area_systole_disk (hS : S_B) :
    (2 * Real.pi) * Real.sqrt 2 ≤ (atlas).real univ := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsFiniteMeasure vol := LocalMaximalityModelSourceTrial.finite_volume
    (gC := G.metric) G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG
  let R := Real.tanh (systole / 4)
  have hR0 : 0 ≤ R := by
    change 0 ≤ Real.tanh (systole / 4)
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith [systole_pos])) (Real.cosh_pos _).le
  have hR1 : R < 1 := Real.tanh_lt_one _
  have hInt : IntegrableOn WPDiskMeanValue.density (ball (0 : ℂ) R) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 R)
      (density_continuous R hR1)).mono_set ball_subset_closedBall
  have hDisk := WPDiskVolume.native_disk_lintegral_le G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo UpperHalfPlane.I systole (systole / 2)
    (fun g hg => hS G g hg UpperHalfPlane.I) (by linarith) HG
    (fun _ : Space => (1 : ℝ≥0∞)) measurable_const
  rw [show systole / 2 / 2 = systole / 4 by ring] at hDisk
  simp only [mul_one, lintegral_const, one_mul] at hDisk
  have hreal :
      (∫ z in ball (0 : ℂ) R, WPDiskMeanValue.density z) ≤ (vol).real univ := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top vol univ)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hInt]
    · exact hDisk
    · exact ae_of_all _ (fun z => div_nonneg (by norm_num) (sq_nonneg (1 - ‖z‖ ^ 2)))
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : 2 - Real.sqrt 2 ≠ 0 := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hr : ((1 - R ^ 2)⁻¹ - 1) = Real.sqrt 2 / 2 := by
    change (1 - Real.tanh (systole / 4) ^ 2)⁻¹ - 1 = _
    rw [radius_sq, show 1 - (Real.sqrt 2 - 1) = 2 - Real.sqrt 2 by ring]
    field_simp [hden] <;> nlinarith only [hs]
  rw [disk_area_integral R hR0 hR1, hr] at hreal
  change _ ≤ (src).real univ at hreal
  rw [native_area G] at hreal
  convert hreal using 1 <;> ring

theorem atlas_area_lower (hS : S_B) : 2 * Real.pi < (atlas).real univ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  calc
    2 * Real.pi = (2 * Real.pi) * 1 := (mul_one _).symm
    _ < (2 * Real.pi) * Real.sqrt 2 := mul_lt_mul_of_pos_left hr Real.two_pi_pos
    _ ≤ (atlas).real univ := atlas_area_systole_disk G hS

set_option backward.isDefEq.respectTransparency false in
/-- The interval selects the unique integer value of the actual native
Dirichlet area divided by `2π`. -/
theorem cell_count_iff_area_interval :
    NativeExactArea.CellCount G ↔ 2 * Real.pi < (atlas).real univ ∧
      (atlas).real univ < 6 * Real.pi := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  constructor
  · intro h
    rw [(NativeExactArea.atlas_area_four_pi_iff G).mpr h]
    constructor <;> linarith [Real.pi_pos]
  · rintro ⟨hlo, hhi⟩
    rw [← native_area G] at hlo hhi
    change 2 * Real.pi < (vol).real univ at hlo
    change (vol).real univ < 6 * Real.pi at hhi
    rw [NativeExactArea.source_area_eq_cell_count G] at hlo hhi
    have hlo' : (1 : ℝ) < (edges : ℝ) - (vertices : ℝ) - 1 := by
      apply (mul_lt_mul_iff_right₀ Real.two_pi_pos).mp
      simpa only [mul_one] using hlo
    have hhi' : (edges : ℝ) - (vertices : ℝ) - 1 < 3 := by
      apply (mul_lt_mul_iff_right₀ Real.two_pi_pos).mp
      rw [show (2 * Real.pi) * 3 = 6 * Real.pi by ring]
      exact hhi
    have hElo : (vertices : ℝ) + 2 < (edges : ℝ) := by linarith
    have hEhi : (edges : ℝ) < (vertices : ℝ) + 4 := by linarith
    have hNlo : vertices + 2 < edges := by exact_mod_cast hElo
    have hNhi : edges < vertices + 4 := by exact_mod_cast hEhi
    change edges = vertices + 3
    omega

/-- The remaining area input is the coarse upper bound. -/
theorem cell_count_of_area_upper (hS : S_B) (hhi : (atlas).real univ < 6 * Real.pi) :
    NativeExactArea.CellCount G :=
  (cell_count_iff_area_interval G).mpr ⟨atlas_area_lower G hS, hhi⟩

end Bolza.NativeCellCountAreaBounds

#print axioms Bolza.NativeCellCountAreaBounds.disk_area_integral
#print axioms Bolza.NativeCellCountAreaBounds.atlas_area_systole_disk
#print axioms Bolza.NativeCellCountAreaBounds.atlas_area_lower
#print axioms Bolza.NativeCellCountAreaBounds.cell_count_iff_area_interval
#print axioms Bolza.NativeCellCountAreaBounds.cell_count_of_area_upper
