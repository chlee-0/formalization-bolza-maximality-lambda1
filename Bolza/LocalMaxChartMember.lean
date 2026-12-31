/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.LocalMaxChartMarked
public import Bolza.LocalMaxChartNorm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.LocalMaxChartMember

open Bundle GluedCurve WPNativeBolzaEvaluation
open LocalMaxChartMarked LocalMaxChartNorm
open scoped Manifold ContDiff UpperHalfPlane

local notation "C" => 𝓘(ℝ, ℂ)

abbrev Admitted (c : Coefficients) := T3NativeAnalyticInputsBoundEq.bound c.1 c.2 < 1

/-- The literal conformal rescaling of the manuscript's linear metric, using
the existing member coefficient and distortion. -/
def metric (G : Geometry) (hSB : S_B) (c : Coefficients) (hc : Admitted c) (phi : Space → ℝ) :
    RiemannianBundle (fun p : Space => TangentSpace C p) :=
  LocalMaximalityCurveMetric.bundle (g0 := G.metric)
    (T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G c.1 c.2))
    (T3QuadraticDictionary.mu_compatible G (T3NativeWPUnits.normalizedDirection G c.1 c.2))
    MeasurableFrame.canonicalCover phi
    (T3NativeAnalyticEnergyProofAlias.inputs hSB G c.1 c.2 hc).2.2.1

/-- The linear chart. At a single coefficient, the
identity-marked linear metric needs a hyperbolic representative. The closest
results are NativeMemberComparisonChart.exists_member_chart_patch
and NativeMemberCover.ofCovering in the core view. The composed provider
NativeMemberActualCover.selected_cover supplies the rescaling and cover.
The remaining chart attachment identifies its class with the given Y. -/
def UniformizingRepresentative (G : Geometry) (hSB : S_B) (c : Coefficients)
    (hc : Admitted c) (Y : Marked) : Prop :=
  ∃ (g : Hyperbolic) (phi : Space → ℝ),
    g.val = metric G hSB c hc phi ∧ Quot.mk MarkedRel g = Y

/-- The member's representative has its own literal hyperbolic metric on the carrier. -/
def memberRepresentative (G : Geometry) (hSB : S_B) (c : Coefficients) (hc : Admitted c)
    (m : NativeRegionTwoFamily.MemberCover G c.1 c.2 hSB hc) : Hyperbolic :=
  ⟨metric G hSB c hc m.phi, ⟨m.prh, m.smh, m.hgh,
    cover_from_quotient m.Γh m.hh m.prh m.eh m.eph,
    LocalMaximalityCurveDensityTransport.sourceCover_surjective m.Γh m.prh m.eh m.eph⟩⟩

/-- The member carries the identity marking of the fixed carrier. -/
def memberPoint (G : Geometry) (hSB : S_B) (c : Coefficients) (hc : Admitted c)
    (m : NativeRegionTwoFamily.MemberCover G c.1 c.2 hSB hc) : Marked :=
  Quot.mk MarkedRel (memberRepresentative G hSB c hc m)

/-- The exact composed selected-cover signature supplies a class for the linear metric.
The local inverse and topology of this map are independent obligations. -/
theorem representative_of_upstream
    (selectedCover : ∀ (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
      (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1),
      NativeRegionTwoFamily.MemberCover G x y hSB hsmall)
    (G : Geometry) (hSB : S_B) (c : Coefficients) (hc : Admitted c) :
    ∃ Y : Marked, UniformizingRepresentative G hSB c hc Y := by
  let m := selectedCover G c.1 c.2 hSB hc
  exact ⟨memberPoint G hSB c hc m, memberRepresentative G hSB c hc m, m.phi, rfl, rfl⟩

theorem member_of_representative (G : Geometry) (hSB : S_B) (c : Coefficients)
    (hc : Admitted c) (Y : Marked) (hY : UniformizingRepresentative G hSB c hc Y) :
    ∃ m : NativeRegionTwoFamily.MemberCover G c.1 c.2 hSB hc,
      memberPoint G hSB c hc m = Y := by
  obtain ⟨g, phi, hmetric, hY⟩ := hY
  obtain ⟨pr, hlocal, hpull, hcov, hsurj⟩ := g.property
  rw [hmetric] at hpull
  let m := NativeMemberCover.ofCovering G c.1 c.2 hSB hc phi pr hlocal hpull hcov hsurj
  refine ⟨m, ?_⟩
  change Quot.mk MarkedRel (memberRepresentative G hSB c hc m) = Y
  rw [← hY]
  apply congrArg (Quot.mk MarkedRel)
  apply Subtype.ext
  exact hmetric.symm

/-- The input to the existing member constructor throughout the open chart ball
of the chosen radius. -/
theorem admitted_of_wpNorm_lt (G : Geometry) (c : Coefficients) {r : ℝ}
    (hr : r ≤ 2483 / 10000) (hc : wpNorm G c < r) : Admitted c := by
  change T3NativeAnalyticInputsBoundEq.bound c.1 c.2 < 1
  rw [T3NativeAnalyticInputsBoundEq.bound, ← wpNorm_formula G c]
  have hnonneg : 0 ≤ wpNorm G c := Real.sqrt_nonneg _
  exact ((mul_le_mul_of_nonneg_right NativeMemberSourceBall.csys_le_sourceS hnonneg).trans
    (mul_le_mul_of_nonneg_left (hc.le.trans hr) NativeMemberSourceBall.sourceS_pos.le)).trans_lt
    (NativeMemberSourceBall.source_ball.trans (by norm_num))

end Bolza.LocalMaxChartMember
