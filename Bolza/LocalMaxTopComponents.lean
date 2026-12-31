/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeRegionTwoFamily
public import Bolza.NativeProductionWPParameter

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

namespace Bolza.LocalMaxTopComponents

open scoped BigOperators
open WPNativeBolzaEvaluation NativeRegionTwoFamily

/-- M5, the coefficient decrease.
On the production coefficient ball, one cutoff R works for all unit directions
and every supplied member. At each radius `0 < t ≤ R`, the comparison uses
the first eigenvalue of the given member and that of the original geometry.
For `R ≤ 3 / 10`, `KYBall.Statement.coefficientDecrease_of_kyDecrease`
deduces this comparison from `KYBall.Statement.KYDecrease`. The lower bound
for the spectral difference is positive because `1 / 10 - t ^ 2 > 0` and
the maximum is at least `t ^ 2`. Member existence and coverage of harmonic
fields are the separate propositions below. -/
def CoefficientDecrease (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hS : S_B) (R : ℝ) : Prop :=
  ∀ (t : ℝ) (xh yh : Fin 3 → ℝ), 0 < t → t ≤ R →
    TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1 →
    ∀ (hs : T3NativeAnalyticInputsBoundEq.bound
      (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) < 1)
      (m : MemberCover G (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) hS hs),
      memberLambda m < BolzaSpectralInput.lambdaB G A

/-- M3, the linear Beltrami chart. At each admitted production WP size and unit
direction, construct the actual curvature -1 member on the fixed underlying
curve, with its own hyperbolic cover and full source data as in MemberCover.
The theorem `PaperSkeleton.KYGlobal.NativeTops.family_realization`
proves this proposition at `R = 3 / 10`. It applies
`FamilyPorts.KYCoefficientAdmission.ky_family_of_admitted_members`
to the cover supplied by `NativeMemberActualCover.selected_cover`.
The original geometry G fixes the metric, density and native volume
of the reference surface. The comparison of eigenvalues is a separate
condition in `CoefficientDecrease`. -/
def FamilyRealization (G : Geometry) (hS : S_B) (R : ℝ) : Prop :=
  ∀ (t : ℝ) (xh yh : Fin 3 → ℝ), 0 < t → t ≤ R →
    TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1 →
    ∃ hs : T3NativeAnalyticInputsBoundEq.bound
        (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) < 1,
      Nonempty (MemberCover G (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) hS hs)

/-- M6 coefficient coverage: harmonic Beltrami identification
and WP scale. Every native harmonic field
equals the field of a normalized coefficient pair. The equality holds
as an equality of fields, including their pointwise values.
The proof in `LocalMaxTopComposeChart.chart_identification` uses
`LocalMaxChartHarmonic.field_surjective` to find coefficients and
`LocalMaxChartHarmonic.normalizedDirection_surjective` to normalize them.
The topological chart assertion is
separate from this proposition. The theorem
`LocalMaximalityWPChart.native_chart_named_inputs` takes marked
identifications as inputs. -/
def ChartIdentification (G : Geometry) : Prop :=
  ∀ F : WPNativeBeltramiComplex.fields G.rho,
    ∃ x y : Fin 3 → ℝ,
      T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G x y) = F

/-- A member realizing the actual harmonic field F. It contains the exact
production coefficient, not an arbitrary family of spectral values. The
metric, cover and holomorphic data are those of the existing MemberCover.
The radial parameter is the native WP norm (proved in LocalMaxTop). -/
structure RealizedMember (G : Geometry) (hS : S_B)
    (F : WPNativeBeltramiComplex.fields G.rho) where
  t : ℝ
  xh : Fin 3 → ℝ
  yh : Fin 3 → ℝ
  positive : 0 < t
  unit : TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1
  field_eq : T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G
    (t • T3Corrector.DT xh) (t • T3Corrector.DT yh)) = F
  small : T3NativeAnalyticInputsBoundEq.bound
    (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) < 1
  cover : MemberCover G (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) hS small

end Bolza.LocalMaxTopComponents
