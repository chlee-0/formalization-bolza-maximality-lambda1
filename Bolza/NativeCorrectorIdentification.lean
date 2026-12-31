/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeCorrectorOrthogonality
public import Bolza.T3JointNativeForms

/-! The frozen columns of the raw Region II trace are the producer's
literal H¹ correctors, expressed in raw NU coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.NativeCorrectorIdentification

open MeasureTheory Bundle
open scoped Manifold ContDiff ENNReal BigOperators
open GluedCurve CurveAtlas TraceAssembledNative TraceQuadSlot

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
variable (G : WPNativeBolzaEvaluation.Geometry)
variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "reg" => ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
  G.localDiffeo HG (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group
    G.projection G.quotient G.projection_eq)
local notation "w" => T3NativeWPUnits.weight G

/-- A raw NU basis vector has source size `√w`. The negative sign in
`corrector` is reversed here because `uL` supplies the negative sign. -/
def frozen :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    Fin 3 → Fin 3 → H0 :=
  fun v i => -T3Corrector.corrector G A w (Real.sqrt w • e v) i

set_option maxHeartbeats 2000000 in
/-- The literal corrector formula uses `K = w` and coordinate input
`√w • q.1` when the raw vector is in the NU basis. -/
theorem uL_eq_corrector (q : K) (i : Fin 3) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    uL (frozen G A) i q = T3Corrector.corrector G A w (Real.sqrt w • q.1) i := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  let L : (Fin 3 → ℝ) →ₗ[ℝ] H0 :=
    (LinearMap.proj i).comp (T3Corrector.corrector G A w)
  have hb : (∑ v, q.1 v • e v) = q.1 := by
    ext j
    simp [e, Pi.single_apply]
  have hs : (∑ v, q.1 v • (Real.sqrt w • e v)) = Real.sqrt w • q.1 := by
    calc
      _ = ∑ v, Real.sqrt w • (q.1 v • e v) :=
        Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
      _ = _ := by rw [← Finset.smul_sum, hb]
  change -(∑ v, q.1 v • (-L (Real.sqrt w • e v))) = L (Real.sqrt w • q.1)
  rw [← hs]
  simp only [map_sum, map_smul, smul_neg, Finset.sum_neg_distrib, neg_neg]

section Raw
variable {Ev Ef Dir : Type*}
  [AddCommGroup Ev] [Module ℝ Ev] [AddCommGroup Ef] [Module ℝ Ef]
  [AddCommGroup Dir] [Module ℝ Dir]

set_option maxHeartbeats 2000000 in
/-- Match the actual producer input in WP-normalized coordinates. The source
conversion applies the sign matrix `DT` once. -/
theorem u_eq_nativeCorrector :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    ∀ (D : RawData H0 Ev Ef Dir Space) (x : Fin 3 → ℝ),
      D.χ = frozen G A → D.Wraw = w / 2 → x = D.t • T3Corrector.DT D.xh →
      ∀ i, D.u i = T3JointNativeForms.nativeCorrector G A x i := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  intro D x hχ hW hx i
  have hκ : D.κ = Real.sqrt w := by
    unfold RawData.κ
    rw [hW, show 2 * (w / 2) = w by ring]
  have hs : Real.sqrt w * (D.t / D.κ) = D.t := by
    rw [hκ]
    field_simp [(T3NativeWPUnits.scale_pos G).ne']
  have hd : T3Corrector.DT x = Real.sqrt w • D.qRaw.1 := by
    rw [hx, map_smul, T3Corrector.DT_involution]
    change D.t • D.xh = Real.sqrt w • ((D.t / D.κ) • D.xh)
    rw [smul_smul, hs]
  change uL D.χ i D.qRaw = T3Corrector.corrector G A w (T3Corrector.DT x) i
  rw [hχ, uL_eq_corrector, hd]

set_option maxHeartbeats 3000000 in
/-- The installed frozen columns supply the even-pullback premise of
`NativeCorrectorOrthogonality.horth` on the same native measure. -/
theorem u_value_even :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) := reg
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ (D : RawData H0 Ev Ef Dir Space), D.χ = frozen G A → ∀ i,
      (fun p => (sv (D.u i) : Space → ℝ) (Antipodal.antipodal p))
        =ᵐ[mu0] (sv (D.u i) : Space → ℝ) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro D hχ i
  obtain ⟨_, ch, _, _, _, hMap, _⟩ := AntipodalFrame.antipodal_frame G A
  have hA := ch.preserving
  rw [show (ch.map : Space → Space) = Antipodal.antipodal from funext hMap] at hA
  have hu : D.u i = T3Corrector.corrector G A w (Real.sqrt w • D.qRaw.1) i := by
    change uL D.χ i D.qRaw = _
    rw [hχ, uL_eq_corrector]
  rw [hu]
  exact NativeCorrectorOrthogonality.corrector_value_even G A w
    (Real.sqrt w • D.qRaw.1) i hA

set_option maxHeartbeats 2000000 in
/-- For all raw directions the quadratic gain evaluates the same literal
correctors. This identity also applies at the transformed directions
in the four corrector covariance fields. -/
theorem cForm_eq :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    ∀ (D : RawData H0 Ev Ef Dir Space), D.χ = frozen G A → ∀ (q : K),
      cForm D.ν D.Q₁V D.a D.F D.χ q =
        ∑ i, (2 * D.Q₁V (D.ν q) (D.F i)
            (T3Corrector.corrector G A w (Real.sqrt w • q.1) i) +
          D.a (T3Corrector.corrector G A w (Real.sqrt w • q.1) i)
            (T3Corrector.corrector G A w (Real.sqrt w • q.1) i)) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  intro D hχ q
  simp only [cForm, hχ, uL_eq_corrector]

end Raw

end Bolza.NativeCorrectorIdentification

#print axioms Bolza.NativeCorrectorIdentification.frozen
#print axioms Bolza.NativeCorrectorIdentification.uL_eq_corrector
#print axioms Bolza.NativeCorrectorIdentification.u_eq_nativeCorrector
#print axioms Bolza.NativeCorrectorIdentification.u_value_even
#print axioms Bolza.NativeCorrectorIdentification.cForm_eq
