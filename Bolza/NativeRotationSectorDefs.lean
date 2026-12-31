/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeRotationCoordinates
public import Bolza.T3NativeWPCover
public import Bolza.LocalMaximalitySourceRayleigh

/-! The exact native H¹ rotation-sector definitions and membership laws.

The sector is the span of components of covariant triples.
The three generator value laws use `axes` and `trialSign`. The quarter-turn
value law uses `framePerm` and `frameSign` in the same `(Z, X, Y)` order.

The four action matrices have determinant +1. The two half turns and
the cycle generate A₄, and the quarter turn extends this to the rotation
group O. In particular, the quarter turn distinguishes ρ from its sign
twist. The span defined here lies in the intersection of H¹ with the closed
L² span of the ρ-copies in the source. The latter inclusion describes the
mathematical convention and is not a separate Lean declaration. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeRotationSector

open MeasureTheory Bundle GluedCurve
open LocalMaximalitySourceRayleigh GeneratorTransport NativeTraceCovariance
open NativeQuarterCovariance (framePerm frameSign)
open scoped ENNReal Manifold ContDiff BigOperators InnerProductSpace

attribute [local irreducible] LocalMaximalityCurveMetric.bundle

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "PlaneModel" => 𝓘(ℝ, ThinPartFermi.Plane)
variable (G : WPNativeBolzaEvaluation.Geometry)
variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "reg" => ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
  G.localDiffeo HG (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group
    G.projection G.quotient G.projection_eq)
local notation "vol" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "val" => valueLinear G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

set_option backward.isDefEq.respectTransparency false in
/-- The four ρ value laws of a triple: the three generators and the quarter turn. -/
def RhoCovariant :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    (Fin 3 → H) → Prop := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact fun T =>
    (∀ (g : Generator) (i : Fin 3),
      (fun p => (val (T i) : Space → ℝ) (g.homeomorph p)) =ᵐ[vol]
        fun p => trialSign g i * (val (T (axes g i)) : Space → ℝ) p) ∧
    (∀ i : Fin 3,
      (fun p => (val (T i) : Space → ℝ) (GlobalQuarter.homeomorph p)) =ᵐ[vol]
        fun p => frameSign i * (val (T (framePerm i)) : Space → ℝ) p)

set_option backward.isDefEq.respectTransparency false in
/-- The rotation sector: the span of the components of all covariant triples. -/
def rhoSector :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    Submodule ℝ H := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact Submodule.span ℝ {v | ∃ T : Fin 3 → H, RhoCovariant G A T ∧ ∃ i, v = T i}

set_option backward.isDefEq.respectTransparency false in
theorem rhoCovariant_iff :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ T : Fin 3 → H, RhoCovariant G A T ↔
      ((∀ (g : Generator) (i : Fin 3),
        (fun p => (val (T i) : Space → ℝ) (g.homeomorph p)) =ᵐ[vol]
          fun p => trialSign g i * (val (T (axes g i)) : Space → ℝ) p) ∧
      (∀ i : Fin 3,
        (fun p => (val (T i) : Space → ℝ) (GlobalQuarter.homeomorph p)) =ᵐ[vol]
          fun p => frameSign i * (val (T (framePerm i)) : Space → ℝ) p)) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro T
  exact Iff.rfl

set_option backward.isDefEq.respectTransparency false in
theorem rhoSector_eq :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    rhoSector G A = Submodule.span ℝ {v | ∃ T : Fin 3 → H, RhoCovariant G A T ∧ ∃ i, v = T i} := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every component of a covariant triple lies in the sector. -/
theorem mem_of_covariant :
    letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
    letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := reg
    letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∀ T : Fin 3 → H, RhoCovariant G A T → ∀ i, T i ∈ rhoSector G A := by
  letI : RiemannianBundle (fun p : Space => TangentSpace PlaneModel p) := gR
  letI : IsContMDiffRiemannianBundle PlaneModel ω ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := reg
  letI : IsContMDiffRiemannianBundle PlaneModel 1 ThinPartFermi.Plane
    (fun p : Space => TangentSpace PlaneModel p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro T hT i
  exact Submodule.subset_span
    (show T i ∈ {v | ∃ T' : Fin 3 → H, RhoCovariant G A T' ∧ ∃ j, v = T' j} from ⟨T, hT, i, rfl⟩)

end Bolza.NativeRotationSector
