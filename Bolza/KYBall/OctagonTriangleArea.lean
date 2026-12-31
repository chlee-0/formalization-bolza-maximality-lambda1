/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonTriangleReadout
import Bolza.KYBall.OctagonFirstSheetFromMarks
import Bolza.KYBall.OctagonReflectedDifferential
import Bolza.KYBall.KleinOctagonChartBridge

/-! The native first-sheet readout has the geometric Klein area weight. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonTriangleArea

open Set Filter Topology GluedCurve
open scoped UpperHalfPlane Manifold ContDiff
open ThinPartFermi (Plane upperMetric)
open KleinOctagonSquare (triangle chi)
open KleinOctagonMirrorBijection (triangle_d_pos)
open OctagonTriangleInteriors (reflectedRegion)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedDeveloping (comparisonIsometry)
open OctagonTriangleReadout (readout readout_bijOn branchLift_readout)
open OctagonFirstSheetLift (branchLift branchLift_projection branchLift_metric branchLift_analytic)
open OctagonReflectedDifferential (lift lift_eq mdifferentiableAt_lift pairing_after_isometry)
open ThinPartUniformizingCoefficient (planeLift ambient native_pairing lift_differentiable)
open ThinPartFermiCovering (realTangent)
open PaperSkeleton.SurfaceTheta.DoubleTrial

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "C" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "c" => ThinPartHolomorphicSheets.complexCharts firstInclusion firstInclusion_openEmbedding 0
local notation "X" => ThinPartRealModel.coordinates
local notation "D" => ThinPartChamberTopology.domain
local notation "P" => 𝓘(ℝ, Plane)
local notation "CR" => 𝓘(ℝ, ℂ)
local notation "CC" => 𝓘(ℂ, ℂ)

theorem triangle_open : IsOpen triangle := by
  have h₁ : IsOpen {p : Plane | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h₂ : IsOpen {p : Plane | p.1 < Real.sqrt chi} := isOpen_lt continuous_fst continuous_const
  have h₃ : IsOpen {p : Plane | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h₄ : IsOpen {p : Plane | p.2 < chi * p.1} :=
    isOpen_lt continuous_snd (continuous_const.mul continuous_fst)
  exact h₁.inter (h₂.inter (h₃.inter h₄))

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (e : ℍ ≃ᵢ ℍ) (H : reflectedRegion ≃ₜ (C).source)
variable (hH : ∀ z : reflectedRegion, (H z : Space) = OctagonMarkedInterior.point G F (e z))

local notation "B" => branchLift G F e H
local notation "f" => readout H
local notation "g" => e.trans (comparisonIsometry G F)
local notation "K" => (g : ℍ → ℍ) ∘ lift

private theorem mem_branch_domain {p : Plane} (hp : p ∈ triangle) : (X).symm (f p) ∈ D := by
  obtain ⟨w, hw, he⟩ := (readout_bijOn H).mapsTo hp
  rw [← he, ContinuousLinearEquiv.symm_apply_apply]
  exact hw

private theorem lift_comp_eq {p : Plane} (hp : p ∈ triangle) : planeLift B (f p) = K p := by
  change B ((X).symm (f p)) = comparisonIsometry G F (e (lift p))
  rw [lift_eq (triangle_d_pos hp)]
  exact branchLift_readout G F e H hp

include hH

private theorem forward_eq {p : Plane} (hp : p ∈ triangle) :
    X (c (G.projection (K p))) = f p := by
  have hw := mem_branch_domain H hp
  have ht : (X).symm (f p) ∈ (c).target := by
    rwa [ThinPartHolomorphicSheets.complexCharts_target]
  rw [← lift_comp_eq G F e H hp]
  change X (c (G.projection (B ((X).symm (f p))))) = f p
  rw [branchLift_projection G F e H hH hw, (c).right_inv ht, ContinuousLinearEquiv.apply_symm_apply]

/-- The chart readout differentiates through the actual projection and
the first-sheet maximal chart. -/
theorem differentiableAt_readout {p : Plane} (hp : p ∈ triangle) :
    DifferentiableAt ℝ f p := by
  have hs : G.projection (K p) ∈ (c).source := by
    rw [← lift_comp_eq G F e H hp]
    change G.projection (B ((X).symm (f p))) ∈ (c).source
    rw [branchLift_projection G F e H hH (mem_branch_domain H hp)]
    apply (c).map_target
    rw [ThinPartHolomorphicSheets.complexCharts_target]
    exact mem_branch_domain H hp
  have hg := (ThinPartIsometryAnalytic.isometry_analytic g).mdifferentiable (by simp) (lift p)
  have hK := hg.comp p (mdifferentiableAt_lift (triangle_d_pos hp))
  have hG := ThinPartCoverAtlasCompatibility.complex_to_real_at G.projection (K p)
    ((T3NativeWPCover.complex_localDiffeo G).contMDiff (K p))
  have hc := ThinPartCoverAtlasCompatibility.complex_to_real_at (c : Space → ℂ) (G.projection (K p))
    (contMDiffAt_of_mem_maximalAtlas NativeChamberFirstSheet.first_sheet_chart_maximal hs)
  have hcomp := ((hc.comp (K p) hG).mdifferentiableAt (by simp)).comp p hK
  have hx : MDifferentiableAt CR P X (c (G.projection (K p))) :=
    (X).hasFDerivAt.differentiableAt.mdifferentiableAt
  have hd := mdifferentiableAt_iff_differentiableAt.mp (hx.comp p hcomp)
  apply hd.congr_of_eventuallyEq
  filter_upwards [triangle_open.mem_nhds hp] with v hv
  exact (forward_eq G F e H hH hv).symm

/-- The determinant-weighted native density at the marked first-sheet
coordinate is the geometric area factor on the Klein quadrature triangle. -/
theorem areaDensity_readout {p : Plane} (hp : p ∈ triangle) :
    |(fderiv ℝ f p).toLinearMap.det| * NativeChamberRecordDensity.gramDensity G (f p) =
      KleinNativeVolume.areaDensity p := by
  let J := fderiv ℝ f p
  let L := OctagonReflectedDifferential.differential p
  have hG := branchLift_metric G F e H hH (mem_branch_domain H hp)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hG
  have hd : DifferentiableAt ℂ (ambient B) ((X).symm (f p)) := by
    have h := (UpperHalfPlane.contMDiff_coe (B ((X).symm (f p)))).comp _
      (branchLift_analytic G F e H hH (mem_branch_domain H hp))
    exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)
  have he : planeLift B ∘ f =ᶠ[𝓝 p] K := by
    filter_upwards [triangle_open.mem_nhds hp] with v hv
    exact lift_comp_eq G F e H hv
  have hvel (v : Plane) :
      mfderiv P CR K p v = mfderiv P CR (planeLift B) (f p) (J v) := by
    have hc := mfderiv_comp_apply_of_eq p (lift_differentiable B (f p) hd)
      (differentiableAt_readout G F e H hH hp).mdifferentiableAt rfl v
    rw [mfderiv_eq_fderiv] at hc
    have hEq := congrArg (fun T : Plane →L[ℝ] ℂ => T v)
      (he.mfderiv_eq (I := P) (I' := CR))
    have hflat : mfderiv P CR (planeLift B ∘ f) p v = mfderiv P CR K p v := by
      change (mfderiv P CR (planeLift B ∘ f) p v : ℂ) =
        (mfderiv P CR K p v : ℂ)
      exact hEq
    exact hflat.symm.trans hc
  have hRT (v : Plane) :
      realTangent (K p) (mfderiv P CR K p v) =
        realTangent (planeLift B (f p)) (mfderiv P CR (planeLift B) (f p) (J v)) := by
    calc
      _ = realTangent (K p) (mfderiv P CR (planeLift B) (f p) (J v)) :=
        congrArg (realTangent (K p)) (hvel v)
      _ = _ :=
        congrArg (fun z : ℍ => realTangent z (mfderiv P CR (planeLift B) (f p) (J v)))
          (lift_comp_eq G F e H hp).symm
  have hpair (v w : Plane) :
      ThinPartUniformizingCoefficient.coefficient B (f p) *
        PlanarMetricJacobian.dot (J v) (J w) =
      ((lift p).im ^ 2)⁻¹ * PlanarMetricJacobian.dot (L v) (L w) := by
    have hn := native_pairing B (f p) hd (J v) (J w)
    rw [← hRT v, ← hRT w, lift_comp_eq G F e H hp] at hn
    have hk := pairing_after_isometry g (triangle_d_pos hp) v w
    dsimp only at hk
    rw [hk] at hn
    simpa only [PlanarMetricJacobian.dot, upperMetric, div_eq_mul_inv, mul_comm] using hn.symm
  have harea := PlanarMetricJacobian.weighted_det_eq J L
    (ThinPartUniformizingCoefficient.coefficient_nonneg B (f p)) (by positivity) hpair
  rw [hG, mul_comm, harea, mul_comm, ← div_eq_mul_inv]
  exact OctagonReflectedDifferential.areaDensity_eq (triangle_d_pos hp)

/-- The marked chart gives a square-to-native chart for the signed density. -/
def squareChart : SignedAlphaReadout.OctagonChart :=
  KleinOctagonChartBridge.chartOfTriangle f (fderiv ℝ f)
    (fun p hp => (differentiableAt_readout G F e H hH hp).hasFDerivAt.hasFDerivWithinAt)
    (readout_bijOn H)

/-- The native measure in unit-square coordinates. -/
theorem squareChart_area_weight {p : Plane} (hp : p ∈ TrialCertificate.SquareChart.square) :
    (squareChart G F e H hH).jacobian p *
      NativeChamberRecordDensity.gramDensity G ((squareChart G F e H hH).point p) =
      chi ^ 2 * p.1 / (KleinDensity.d (KleinOctagonSquare.point p) *
        Real.sqrt (KleinDensity.d (KleinOctagonSquare.point p))) :=
  KleinOctagonChartBridge.chartOfTriangle_area_weight G f (fderiv ℝ f)
    (fun q hq => (differentiableAt_readout G F e H hH hq).hasFDerivAt.hasFDerivWithinAt)
    (readout_bijOn H) (fun _ hq => areaDensity_readout G F e H hH hq) p hp

omit hH

/-- The two axis marks select a chart on the supplied native geometry
with the literal square area weight. -/
theorem exists_marked_square_area (G : Geometry) :
    ∃ chart : SignedAlphaReadout.OctagonChart,
      ∀ p ∈ TrialCertificate.SquareChart.square,
        chart.jacobian p * NativeChamberRecordDensity.gramDensity G (chart.point p) =
          chi ^ 2 * p.1 / (KleinDensity.d (KleinOctagonSquare.point p) *
            Real.sqrt (KleinDensity.d (KleinOctagonSquare.point p))) := by
  obtain ⟨N⟩ := OctagonMarkedDeveloping.normalization_nonempty
  obtain ⟨F, hcenter, hmidpoint⟩ := OctagonMarkedDeveloping.exists_axis_comparison N
  obtain ⟨e, _, _, H, hH⟩ :=
    OctagonFirstSheetFromMarks.exists_developing_homeomorph G F hcenter hmidpoint
  exact ⟨squareChart G F e H hH, fun _ hp => squareChart_area_weight G F e H hH hp⟩

end Bolza.KYBall.OctagonTriangleArea

#print axioms Bolza.KYBall.OctagonTriangleArea.differentiableAt_readout
#print axioms Bolza.KYBall.OctagonTriangleArea.areaDensity_readout
#print axioms Bolza.KYBall.OctagonTriangleArea.squareChart
#print axioms Bolza.KYBall.OctagonTriangleArea.squareChart_area_weight

#print axioms Bolza.KYBall.OctagonTriangleArea.exists_marked_square_area

#check (Bolza.KYBall.OctagonTriangleArea.exists_marked_square_area :
  ∀ G : Bolza.WPNativeBolzaEvaluation.Geometry, ∃ chart : Bolza.KYBall.SignedAlphaReadout.OctagonChart,
    ∀ p ∈ Bolza.KYBall.TrialCertificate.SquareChart.square,
      chart.jacobian p * Bolza.NativeChamberRecordDensity.gramDensity G (chart.point p) =
        Bolza.KYBall.KleinOctagonSquare.chi ^ 2 * p.1 /
          (Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.d (Bolza.KYBall.KleinOctagonSquare.point p) *
            Real.sqrt (Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity.d
              (Bolza.KYBall.KleinOctagonSquare.point p))))
