/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonAxisDescent
import Bolza.GlobalReflection
import Bolza.R2TriangleMap.OrdinaryChart
import Bolza.R2ConformalSphere.ManifoldInverse
import Bolza.SpectralTrace.NativeDeckLiftSphereAffine
import Mathlib.Analysis.Calculus.Deriv.Star

/-! The arithmetic axis reflection is complex conjugation in the
normalized Belyi coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonNormalizedReflection

open Set Filter Topology
open scoped UpperHalfPlane ContDiff Manifold ComplexConjugate
open R2EOctagonBelyiSide.Action (XOct TriangleQuotient pTriangle triangleMap)
open R2EOctagonBelyiSide.Points (center midpoint)
open R2EOctagonBelyiSide.Vertex (vertex)
open R2EOctagonBelyiSide.SectorReflection (mirror)
open R2EOctagonBelyiSide.TriangleComplex (pTriangle_analytic)
open R2EOctagonBelyiSide.NormalizedMap (Normalization betaOct)
open R2EOctagonBelyiSide.NormalizedChart (finiteChart_atlas finiteChart_mem)
open R2EOctagonBelyiSide.SphereComplex
  (finiteChart finiteChart_source finiteChart_coe finiteChart_symm_apply)
open R2EOctagonBelyiSide.RemovableComparison (contMDiff_of_finite_exceptional)
open R2ConformalSphere.ThreeCorners (corners)
open R2ConformalSphere.ChartMap (contMDiffAt_of_eventually_mdifferentiableAt)
open R2ConformalSphere.ManifoldInverse (contMDiff_symm)
open R2TriangleMap.OrdinaryChart (mdifferentiableAt_of_pullback)
open SpectralTrace.NativeDeckLiftSphereAffine (exists_affine_of_fixes_infty)
open GlobalReflection (lineAction lineAction_coe lineAction_infty)
open OctagonAxisDescent (axisTriangle axisTriangle_proj axisTriangle_center
  axisTriangle_midpoint axisTriangle_vertex axisQuotient axisTriangle_commutes)

local notation "IC" => 𝓘(ℂ)

private theorem mirror_coe (z : ℍ) : (mirror z : ℂ) = conj (-(z : ℂ)) := by
  apply Complex.ext <;> simp

private theorem lineAction_involutive (w : OnePoint ℂ) : lineAction (lineAction w) = w := by
  induction w using OnePoint.rec with
  | infty => simp only [lineAction_infty]
  | coe z => simp only [lineAction_coe, Complex.conj_conj]

private theorem coe_mdifferentiableAt (w : ℂ) :
    MDifferentiableAt IC IC (fun z : ℂ => (z : OnePoint ℂ)) w := by
  have ht : w ∈ finiteChart.target := by
    simpa only [finiteChart_coe] using finiteChart.map_source (finiteChart_mem w)
  have h := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := IC) (n := ω) finiteChart_atlas) ht
  exact ((h.mdifferentiableAt (by simp)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => (finiteChart_symm_apply z).symm))

private def reflectedPullback (N : Normalization) : TriangleQuotient → OnePoint ℂ :=
  lineAction ∘ N.map ∘ axisTriangle

private theorem ordinary_pullback (N : Normalization) {z : ℍ} (hz : pTriangle z ∉ corners) :
    MDifferentiableAt IC IC (reflectedPullback N ∘ pTriangle) z := by
  let f : ℍ → OnePoint ℂ := N.map ∘ pTriangle
  let g : ℂ → ℂ := (finiteChart ∘ f) ∘ UpperHalfPlane.ofComplex
  have hf : ContMDiff IC IC ω f := N.map.contMDiff_toFun.comp pTriangle_analytic
  have hfinite : f (mirror z) ∈ finiteChart.source := by
    rw [finiteChart_source]
    intro he
    change N.map (pTriangle (mirror z)) = OnePoint.infty at he
    have hq := N.map.injective (he.trans N.vertex_infty.symm)
    rw [← axisTriangle_proj, ← axisTriangle_vertex] at hq
    exact hz (by simp [corners, axisTriangle.injective hq])
  have hchart := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := IC) (n := ω) finiteChart_atlas) hfinite
  have hg : DifferentiableAt ℂ g ((mirror z : ℍ) : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp
      ((hchart.mdifferentiableAt (by simp)).comp (mirror z)
        ((hf (mirror z)).mdifferentiableAt (by simp)))
  rw [mirror_coe] at hg
  let gRef : ℂ → ℂ := fun w => conj (g (conj (-w)))
  have hRef : DifferentiableAt ℂ gRef (z : ℂ) := by
    have hh := (differentiableAt_conj_conj_iff (x := -(z : ℂ))).mpr hg
    exact hh.comp (z : ℂ) differentiableAt_id.neg
  have hp := hRef.mdifferentiableAt.comp z (UpperHalfPlane.mdifferentiable_coe z)
  apply ((coe_mdifferentiableAt (gRef (z : ℂ))).comp z hp).congr_of_eventuallyEq
  have hc : Continuous (fun w : ℍ => f (mirror w)) :=
    hf.continuous.comp ThetaFamily.Reflection.conjugation.continuous
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (finiteChart.open_source.mem_nhds hfinite)] with w hw
  have hv : ((finiteChart (f (mirror w)) : ℂ) : OnePoint ℂ) = f (mirror w) :=
    (finiteChart_symm_apply _).symm.trans (finiteChart.left_inv hw)
  have hcv : gRef (w : ℂ) = conj (finiteChart (f (mirror w))) := by
    change conj (finiteChart (f (UpperHalfPlane.ofComplex (conj (-(w : ℂ)))))) = _
    rw [← mirror_coe, UpperHalfPlane.ofComplex_apply]
  change lineAction (N.map (axisTriangle (pTriangle w))) = (gRef (w : ℂ) : OnePoint ℂ)
  rw [axisTriangle_proj]
  change lineAction (f (mirror w)) = (gRef (w : ℂ) : OnePoint ℂ)
  rw [← hv, lineAction_coe, hcv]

private theorem reflectedPullback_analytic (N : Normalization) :
    ContMDiff IC IC ω (reflectedPullback N) := by
  have hc : Continuous (reflectedPullback N) :=
    lineAction.continuous.comp (N.map.continuous.comp axisTriangle.continuous)
  have hD : corners.Finite := by
    unfold corners
    exact ((finite_singleton _).insert _).insert _
  refine contMDiff_of_finite_exceptional hc hD fun q hq => ?_
  have hnear := hD.isClosed.isOpen_compl.mem_nhds hq
  apply contMDiffAt_of_eventually_mdifferentiableAt
  filter_upwards [hnear] with x hx
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  exact mdifferentiableAt_of_pullback hx (ordinary_pullback N hx)

/-- Fixing the three real marks determines the reflected navigation
in the normalized target. -/
theorem normalized_axisTriangle (N : Normalization) (x : TriangleQuotient) :
    N.map (axisTriangle x) = lineAction (N.map x) := by
  let E : OnePoint ℂ ≃ₜ OnePoint ℂ := N.map.toHomeomorph.symm.trans
    (axisTriangle.trans (N.map.toHomeomorph.trans lineAction))
  have hE : ContMDiff IC IC ω (E : OnePoint ℂ → OnePoint ℂ) :=
    (reflectedPullback_analytic N).comp N.map.contMDiff_invFun
  have hval (v : TriangleQuotient) : E (N.map v) = lineAction (N.map (axisTriangle v)) := by
    change lineAction (N.map (axisTriangle (N.map.symm (N.map v)))) = _
    rw [N.map.symm_apply_apply]
  have h0 : E ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [← N.center_zero, hval, axisTriangle_center, N.center_zero, lineAction_coe, map_zero]
  have h1 : E ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    rw [← N.midpoint_one, hval, axisTriangle_midpoint, N.midpoint_one, lineAction_coe, map_one]
  have hi : E OnePoint.infty = OnePoint.infty := by
    rw [← N.vertex_infty, hval, axisTriangle_vertex, N.vertex_infty, lineAction_infty]
  obtain ⟨a, b, _, h⟩ := exists_affine_of_fixes_infty E hi hE
    (contMDiff_symm E (hE.mdifferentiable (by simp)))
  have hb : b = 0 := by
    have hh := OnePoint.coe_eq_coe.mp ((h 0).symm.trans h0)
    simpa only [mul_zero, zero_add] using hh
  have ha : a = 1 := by
    have hh := OnePoint.coe_eq_coe.mp ((h 1).symm.trans h1)
    simpa only [hb, mul_one, add_zero] using hh
  have hid (w : OnePoint ℂ) : E w = w := by
    induction w using OnePoint.rec with
    | infty => exact hi
    | coe z => simpa only [ha, hb, one_mul, add_zero] using h z
  have hx := (hval x).symm.trans (hid (N.map x))
  exact (lineAction_involutive _).symm.trans (congrArg lineAction hx)

/-- The normalized Belyi map takes the arithmetic axis reflection to
complex conjugation in the marked target. -/
theorem betaOct_axisQuotient (N : Normalization) (x : XOct) :
    betaOct N (axisQuotient x) = lineAction (betaOct N x) := by
  change N.map (triangleMap (axisQuotient x)) = lineAction (N.map (triangleMap x))
  rw [axisTriangle_commutes, normalized_axisTriangle]

end Bolza.KYBall.OctagonNormalizedReflection

#print axioms Bolza.KYBall.OctagonNormalizedReflection.normalized_axisTriangle
#print axioms Bolza.KYBall.OctagonNormalizedReflection.betaOct_axisQuotient
