/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeMemberCoverBers
import Bolza.NativeRiemannBridge
import Bolza.ThinPartCayleySchwarz
import RiemannDynamics.Uniformization.HolomorphicEquiv
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.NativeMemberCoverBersChart

open Bundle Complex GluedCurve MeasureTheory Metric Set ThinPartFermi TopologicalSpace
open WPNativeBolzaEvaluation NativeMemberCoverBers
open scoped ContDiff Manifold UpperHalfPlane

local notation "C" => 𝓘(ℂ, ℂ)
local notation "Ir" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, Plane)
local notation "direction" => T3NativeWPUnits.normalizedDirection
local notation "nativeMu" => fun G x y => T3QuadraticDictionary.mu G (direction G x y)

private def disc : Opens ℂ := ⟨ball 0 1, isOpen_ball⟩

set_option autoImplicit false in
/-- The Cayley map centered at the point I, with its holomorphic inverse on the disc. -/
private def cayley : Diffeomorph C C ℍ ↥disc ω where
  toFun z := ⟨ThinPartCayleySchwarz.toDisk UpperHalfPlane.I z,
    mem_ball_zero_iff.mpr (ThinPartCayleySchwarz.toDisk_lt UpperHalfPlane.I z)⟩
  invFun u := ThinPartCayleySchwarz.fromDisk UpperHalfPlane.I (u : ℂ)
  left_inv z := ThinPartCayleySchwarz.fromDisk_toDisk UpperHalfPlane.I z
  right_inv u := by
    apply Subtype.ext
    change ThinPartCayleySchwarz.toDisk UpperHalfPlane.I
      (ThinPartCayleySchwarz.fromDisk UpperHalfPlane.I (u : ℂ)) = (u : ℂ)
    have hu : ‖(u : ℂ)‖ < 1 := mem_ball_zero_iff.mp u.property
    have hden := ThinPartCayleySchwarz.denominator_ne UpperHalfPlane.I
      (ThinPartCayleySchwarz.fromDisk UpperHalfPlane.I (u : ℂ))
    unfold ThinPartCayleySchwarz.toDisk
    rw [ThinPartCayleySchwarz.fromDisk_coe UpperHalfPlane.I _ hu] at hden ⊢
    apply (div_eq_iff hden).mpr
    unfold ThinPartCayleySchwarz.inverseExpr
    field_simp [ThinPartCayleySchwarz.one_sub_ne _ hu] <;> ring
  contMDiff_toFun := by
    let F : ℍ → ↥disc := fun z => ⟨ThinPartCayleySchwarz.toDisk UpperHalfPlane.I z,
      mem_ball_zero_iff.mpr (ThinPartCayleySchwarz.toDisk_lt UpperHalfPlane.I z)⟩
    change ContMDiff C C ω F
    intro z
    have h : ContMDiffAt C C ω (Subtype.val ∘ F) z :=
      ThinPartCayleySchwarz.toDisk_analytic UpperHalfPlane.I z
    unfold ContMDiffAt ContMDiffWithinAt at h ⊢
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff F Set.univ z).mp h
  contMDiff_invFun u :=
    contMDiffAt_subtype_iff.mpr (ThinPartCayleySchwarz.fromDisk_analyticAt UpperHalfPlane.I
      (u : ℂ) (mem_ball_zero_iff.mp u.property))

set_option autoImplicit false in
/-- The image of the upper half-plane under the planar solution, as an open plane domain. -/
def solutionDomain (f : ℂ ≃ₜ ℂ) : Opens ℂ :=
  ⟨f '' Set.range (fun z : ℍ => (z : ℂ)),
    f.isOpenMap _ UpperHalfPlane.isOpenEmbedding_coe.isOpen_range⟩

set_option autoImplicit false in
/-- The conformal chart of the image domain follows from planar Riemann mapping. -/
theorem nonempty_imageChart (f : ℂ ≃ₜ ℂ) :
    Nonempty (Diffeomorph C C ℍ ↥(solutionDomain f) ω) := by
  have hproper : (solutionDomain f : Set ℂ) ≠ Set.univ := by
    intro he
    have hm : f 0 ∈ (solutionDomain f : Set ℂ) := by
      rw [he]
      exact Set.mem_univ _
    change f 0 ∈ f '' Set.range (fun z : ℍ => (z : ℂ)) at hm
    obtain ⟨v, ⟨z, rfl⟩, hv⟩ := hm
    have hz : (z : ℂ) = 0 := f.injective hv
    have hp : 0 < (z : ℂ).im := z.im_pos
    simpa [hz] using hp
  have hs : SimplyConnectedSpace ↥(solutionDomain f) :=
    RiemannDynamics.simplyConnectedSpace_of_homeomorph (upperImage f) inferInstance
  obtain ⟨g, hbij, hg, _⟩ := TauCeti.riemannMapping (solutionDomain f).isOpen hs hproper
  obtain ⟨e⟩ := RiemannDynamics.nonempty_diffeomorph_of_injOn_differentiableOn
    (solutionDomain f) disc g hg hbij.injOn hbij.image_eq
  exact ⟨cayley.trans e.symm⟩

set_option autoImplicit false in
/-- A choice of biholomorphism from ℍ onto the image of the planar solution. -/
def imageChart (f : ℂ ≃ₜ ℂ) : Diffeomorph C C ℍ ↥(solutionDomain f) ω :=
  (nonempty_imageChart f).some

set_option autoImplicit false in
set_option maxHeartbeats 1000000 in
/-- The solution selected by the accepted native MRMT bridge for the given member. -/
def memberSolutionMap (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) : ℂ → ℂ :=
  NativeRiemannBridge.nativeSolution MeasurableFrame.canonicalCover G.rho
    G.compatible G.positive G.measurable G.metric G.assembled G.group G.disjoint
    G.analytic G.projection G.quotient G.projection_eq G.localDiffeo G.pullback
    systole systole_pos (c1_systole_lower hSB G) G.signBase G.signPositive
    (T3QuadraticDictionary.field G (direction G x y)) (member_mrmt_small G x y hSB hsmall)

set_option autoImplicit false in
set_option maxHeartbeats 1000000 in
/-- The native MRMT solution solves the equation for the literal member coefficient. -/
theorem member_solution_spec (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) :
    let f := memberSolutionMap G x y hSB hsmall
    (RiemannDynamics.OrientationPreservingHomeo f ∧ RiemannDynamics.MemW12loc f ∧
      ∀ᵐ z ∂(MeasureTheory.volume : MeasureTheory.Measure ℂ),
        RiemannDynamics.dzbar f z = memberCoefficient G x y hSB z * RiemannDynamics.dz f z) ∧
      f 0 = 0 ∧ f 1 = 1 := by
  exact NativeRiemannBridge.nativeSolution_spec MeasurableFrame.canonicalCover G.rho
    G.compatible G.positive G.measurable G.metric G.assembled G.group G.disjoint
    G.analytic G.projection G.quotient G.projection_eq G.localDiffeo G.pullback
    systole systole_pos (c1_systole_lower hSB G) G.signBase G.signPositive
    (T3QuadraticDictionary.field G (direction G x y)) (member_mrmt_small G x y hSB hsmall)

set_option autoImplicit false in
/-- Bundle the homeomorphism furnished by the accepted solution without a new choice of solution. -/
def memberSolution (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) : ℂ ≃ₜ ℂ := by
  have hf : IsHomeomorph (memberSolutionMap G x y hSB hsmall) :=
    (member_solution_spec G x y hSB hsmall).1.1.1
  exact hf.homeomorph _

set_option autoImplicit false in
/-- The exact reparametrization using the native MRMT solution and its image chart. -/
def memberReparametrize (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) : ℍ ≃ₜ ℍ :=
  let f := memberSolution G x y hSB hsmall
  reparametrize f (imageChart f).toHomeomorph

set_option autoImplicit false in
/-- The marked projection from the reparametrized MRMT solution. -/
def memberProjection (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) : ℍ → Space :=
  G.projection ∘ (memberReparametrize G x y hSB hsmall).symm

set_option autoImplicit false in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
/-- Supply the actual MRMT reparametrization to the marked cover constructor. -/
def ofMRMTCover (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) (phi : Space → ℝ)
    (smh : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph Ir P ω (memberProjection G x y hSB hsmall))
    (hgh : ∀ (z : ℍ) (v u : TangentSpace Ir z),
      (LocalMaximalityCurveMetric.bundle (g0 := G.metric) (nativeMu G x y)
        (T3QuadraticDictionary.mu_compatible G (direction G x y))
        MeasurableFrame.canonicalCover phi
        (T3NativeAnalyticEnergyProofAlias.inputs hSB G x y hsmall).2.2.1).g.inner
          (memberProjection G x y hSB hsmall z)
          (mfderiv Ir Ir (memberProjection G x y hSB hsmall) z v)
          (mfderiv Ir Ir (memberProjection G x y hSB hsmall) z u) =
        upperMetric z (ThinPartFermiCovering.realTangent z v)
          (ThinPartFermiCovering.realTangent z u)) :
    NativeRegionTwoFamily.MemberCover G x y hSB hsmall :=
  ofTransportedCover G x y hSB hsmall (memberReparametrize G x y hSB hsmall) phi smh hgh

end Bolza.NativeMemberCoverBersChart
