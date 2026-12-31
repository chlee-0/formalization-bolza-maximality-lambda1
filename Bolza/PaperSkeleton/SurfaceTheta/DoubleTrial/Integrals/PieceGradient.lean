/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.PieceLift
public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.ChartGradient
public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Surface
public import Bolza.LipschitzNativeH1.Admission

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.PieceGradient

open scoped UpperHalfPlane ContDiff Manifold Bundle InnerProductSpace
open Set Filter Topology MeasureTheory Bundle
open HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing HyperbolicPants.Area
open PaperSkeleton.Theta (Lengths Triple)
open PaperSkeleton.Model (Surface)
open ThetaFamily.DoubleAtlasBall
open ThetaFamily.OrbitSurface.ConcreteAtlas ThetaFamily.OrbitSurface.ClosedDouble
open DoubleTrial.Descent DoubleTrial.Surface
open Integrals.Volume Integrals.PieceLift Integrals.ChartGradient
open LipschitzNativeH1.Admission (gradient gradientNorm)
open LipschitzNativeH1.Projection
open ThinPartFermi ThinPartSourceLiftSymmetry
open ThinPartAmbientSmoothScalar (planarGradient)
open ThinPartAmbientCharts
open ThinPartAmbientDivergence (projection projection_metric)
open ThinBalancedCut.GradientDescent (gradient_projection)

local notation "P" => 𝓘(ℝ, Plane)

/-- The pants function written in the scale-one Fermi coordinates of the
original hexagon. Its arbitrary value outside the closed hexagon has no
effect on an interior derivative. -/
def pieceScalar {H : RightAngledHexagon} (f : Pants H → ℝ) (c : Bool) (v : Plane) : ℝ := by
  classical
  exact if h : lift 1 v ∈ region H then f (pieceInclusion H c ⟨lift 1 v, h⟩) else 0

/-- Ordinary squared hyperbolic gradient of the restriction to one hexagon. -/
def pieceEnergyDensity {H : RightAngledHexagon} (f : Pants H → ℝ) (c : Bool) (p : Piece H) : ℝ :=
  let v := inverse 1 p.val
  let G := planarGradient (pieceScalar f c) v
  ThinPartCollarCylinder.metric 1 v.1 G G

private theorem native_gradient_projection (X : Surface) (F : X.carrier → ℝ) (q : Plane) :
    letI := chartedSpace X.group X.disjoint
    nativeGradient F (projection X.group q) =
      mfderiv P P (projection X.group) q (planarGradient ((F ∘ X.projection) ∘ lift 1) q) := by
  letI := chartedSpace X.group X.disjoint
  rw [nativeGradient, gradient_projection X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group), fermi_pullback]

/-- The norm of the actual weak gradient in a native covering chart. -/
private theorem gradient_norm_projection (X : Surface) (F : X.carrier → ℝ) (q : Plane) :
    gradientNorm F (X.projection (lift 1 q)) ^ 2 =
      ThinPartCollarCylinder.metric 1 q.1
        (planarGradient ((F ∘ X.projection) ∘ lift 1) q)
        (planarGradient ((F ∘ X.projection) ∘ lift 1) q) := by
  let ha := ThinPartIsometryAnalytic.groups_analytic X.group
  letI := chartedSpace X.group X.disjoint
  letI := analytic_manifold X.group X.disjoint ha
  letI : RiemannianBundle (fun y : ThinPartEmbeddedCollar.Ambient X.group => TangentSpace P y) :=
    ThinPartAmbientMetric.bundle X.group X.disjoint ha
  have he : X.quotient.symm (X.projection (lift 1 q)) = projection X.group q := by
    rw [← X.projection_eq, X.quotient.symm_apply_apply]
    rfl
  unfold gradientNorm gradient
  rw [ThinPartSourceTests.pushforward_norm X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback, he,
    ← real_inner_self_eq_norm_sq (F := TangentSpace P (projection X.group q)),
    ThinPartAmbientMetric.installed_inner, native_gradient_projection, projection_metric]

/-- In the actual native quotient frame, the weak gradient is the ordinary
hexagon chart gradient pushed through the derivative of the local motion
and then through the covering chart. The second equality records its norm. -/
theorem piece_weak_gradient (l : Lengths) (t : Triple) (f : Pants (thetaHexagon l) → ℝ)
    (hc : CuffCompatible t f) (b c : Bool) (p : Piece (thetaHexagon l))
    (hp : p.val ∈ interior (region (thetaHexagon l))) :
    let X := closedDoubleSurface l t
    let F := surfaceTrial l t f hc
    let y := half l t b (pieceInclusion (thetaHexagon l) c p)
    let v := inverse 1 p.val
    letI := chartedSpace X.group X.disjoint
    (∃ m : ℍ ≃ᵢ ℍ,
      X.projection (m p.val) = y ∧
      mfderiv P P X.quotient.symm y (gradient F y) =
        mfderiv P P (projection X.group) (fermiMap m v)
          (fderiv ℝ (fermiMap m) v (planarGradient (pieceScalar f c) v))) ∧
    gradientNorm F y ^ 2 = pieceEnergyDensity f c p := by
  let X := closedDoubleSurface l t
  let F := surfaceTrial l t f hc
  let g := (F ∘ X.projection) ∘ lift 1
  let y := half l t b (pieceInclusion (thetaHexagon l) c p)
  let v := inverse 1 p.val
  letI := chartedSpace X.group X.disjoint
  obtain ⟨m, hm⟩ := exists_piece_lift l t b c p hp
  have hl (u : Plane) : lift 1 (fermiMap m u) = m (lift 1 u) :=
    inverse_right 1 one_ne_zero _
  have hv : lift 1 v = p.val := inverse_right 1 one_ne_zero _
  have hbase : X.projection (lift 1 (fermiMap m v)) = y := by
    rw [hl, hv]
    exact hm.self_of_nhds p.property
  have ht : Tendsto (lift 1) (𝓝 v) (𝓝 p.val) := by
    rw [← hv]
    exact (homeomorph 1 one_ne_zero).continuous.continuousAt
  have he : g ∘ fermiMap m =ᶠ[𝓝 v] pieceScalar f c := by
    filter_upwards [ht.eventually hm, ht.eventually (mem_interior_iff_mem_nhds.mp hp)] with u hu huR
    change F (X.projection (lift 1 (fermiMap m u))) = pieceScalar f c u
    have huRegion : lift 1 u ∈ region (thetaHexagon l) := huR
    rw [hl, hu huRegion]
    unfold pieceScalar
    split
    · exact surfaceTrial_incl l t f hc b
        (pieceInclusion (thetaHexagon l) c ⟨lift 1 u, huRegion⟩)
    · contradiction
  have hGrad : planarGradient (g ∘ fermiMap m) v = planarGradient (pieceScalar f c) v := by
    simp only [planarGradient, he.fderiv_eq]
  refine ⟨⟨m, ?_, ?_⟩, ?_⟩
  · rwa [hl, hv] at hbase
  · change mfderiv P P X.quotient.symm y (gradient F y) = _
    rw [gradient, ThinPartSourceTests.pushforward_inverse X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo, ← hbase, ← X.projection_eq,
      X.quotient.symm_apply_apply]
    change nativeGradient F (projection X.group (fermiMap m v)) = _
    rw [native_gradient_projection, planarGradient_motion m g v, hGrad]
  · change gradientNorm F y ^ 2 = pieceEnergyDensity f c p
    rw [← hbase, gradient_norm_projection, planarEnergy_motion m g v, hGrad]
    <;> rfl

/-- The same comparison is available off any supplied pants-piece interface
of zero area. No differentiability along the interface is used. -/
theorem piece_energy_ae (l : Lengths) (t : Triple) (f : Pants (thetaHexagon l) → ℝ)
    (hc : CuffCompatible t f) (b c : Bool) (N : Set (Piece (thetaHexagon l)))
    (hN : pieceArea (thetaHexagon l) N = 0) :
    ∀ᵐ p ∂pieceArea (thetaHexagon l), p ∉ N ∧
      gradientNorm (surfaceTrial l t f hc) (half l t b (pieceInclusion (thetaHexagon l) c p)) ^ 2 =
        pieceEnergyDensity f c p := by
  filter_upwards [piece_ae_interior (thetaHexagon l), measure_eq_zero_iff_ae_notMem.mp hN]
    with p hp hpN
  exact ⟨hpN, (piece_weak_gradient l t f hc b c p hp).2⟩

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.PieceGradient
