/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCayleySchwarz

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartHolomorphicSource
open Topology Set Filter MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold Bundle ENNReal
open ThinPartFermi
local notation "P" => 𝓘(ℝ,Plane)
local notation "CR" => 𝓘(ℝ,ℂ)
local notation "CC" => 𝓘(ℂ,ℂ)

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [ChartedSpace ℂ M] [IsManifold CC ω M]
variable (pr : ℍ → M) (cov : IsCoveringMap pr) (surj : Function.Surjective pr)
    (cs : IsLocalDiffeomorph CC CC ω pr) (rs : IsLocalDiffeomorph CR P ω pr)
    (F : Diffeomorph CC CC M M ω)

/-- Select the actual native isometry lift, whose existence is now derived by
cover lifting, complex analytic branches and the actual Schwarz rigidity proof. -/
def lift : ℍ ≃ᵢ ℍ := (ThinPartCayleySchwarz.exists_nativeLift pr cov cs surj F).choose

theorem lift_projection (z : ℍ) : pr (lift pr cov surj cs F z)=F (pr z) :=
  (ThinPartCayleySchwarz.exists_nativeLift pr cov cs surj F).choose_spec z

/-- The original point map acquires real analytic regularity from its actual
isometric lift; no compatibility predicate or real-analyticity premise is supplied. -/
def realDiffeomorph : Diffeomorph P P M M ω :=
  ThinPartSourceLiftSymmetry.diffeomorph pr rs surj F.toHomeomorph (lift pr cov surj cs F)
    (fun z => (lift_projection pr cov surj cs F z).symm)

theorem realDiffeomorph_apply (y : M) : realDiffeomorph pr cov surj cs rs F y=F y := rfl

section Metric
variable [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (hg : ∀ (z : ℍ) (u v : TangentSpace CR z),
    inner ℝ (mfderiv CR P pr z u) (mfderiv CR P pr z v)=
      upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))

include cov surj cs rs hg in
/-- Actual complex and metric compatibility of the same supplied cover derives
the original source metric symmetry of every actual biholomorphic generator. -/
theorem metric (y : M) (u v : TangentSpace P y) :
    inner ℝ (mfderiv P P F y u) (mfderiv P P F y v)=inner ℝ u v :=
  ThinPartSourceLiftSymmetry.metric pr rs surj F.toHomeomorph (lift pr cov surj cs F)
    (fun z => (lift_projection pr cov surj cs F z).symm) hg y u v

variable [MeasurableSpace M] [BorelSpace M]

include cov surj cs rs hg in
/-- Independent original metric/atlas volume preservation, with the generator
metric law and native lift both derived from actual complex/metric cover data. -/
theorem measurePreserving : MeasurePreserving F
    (ThinPartSourceAtlasVolume.atlasVolume (M := M))
    (ThinPartSourceAtlasVolume.atlasVolume (M := M)) :=
  ThinPartSourceLiftSymmetry.measurePreserving pr rs surj F.toHomeomorph (lift pr cov surj cs F)
    (fun z => (lift_projection pr cov surj cs F z).symm) hg cov

include cov surj cs rs hg in
/-- Every original full H1 weak-graph test is retained. No supplied source metric
law, spectral principle, smooth core or separate regularity premise occurs. -/
theorem atlas_graph :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr rs hg surj
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
    ∀ x f : Lp ℝ 2 (ThinPartSourceAtlasVolume.atlasVolume (M := M)),
      ThinPartIntrinsicSpectrum.Represents (ThinPartSourceAtlasVolume.atlasVolume (M := M))
        (Lp.compMeasurePreserving F (measurePreserving pr cov surj cs rs F hg) x)
        (Lp.compMeasurePreserving F (measurePreserving pr cov surj cs rs F hg) f) ↔
      ThinPartIntrinsicSpectrum.Represents (ThinPartSourceAtlasVolume.atlasVolume (M := M)) x f := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr rs hg surj
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  exact ThinPartSourceLiftSymmetry.atlas_graph pr rs surj F.toHomeomorph (lift pr cov surj cs F)
    (fun z => (lift_projection pr cov surj cs F z).symm) hg cov

end Metric
end Bolza.ThinPartHolomorphicSource
