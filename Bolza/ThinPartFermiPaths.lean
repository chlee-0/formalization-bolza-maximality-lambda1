/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiMetricVolume
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartFermiPaths
open Topology MeasureTheory Bundle
open scoped ContDiff Manifold ENNReal UpperHalfPlane
open ThinPartFermi ThinPartFermiQuotient ThinPartFermiTangent ThinPartFermiCovering
local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)
variable (ell : ℝ) [NeZero ell]

/-- The actual integer hyperbolic dilation action, retaining the fixed length parameter. -/
def dilationAction : AddAction ℤ ℍ where
  vadd n z := shift ell (n : ℝ) z
  zero_vadd z := by
    change shift ell ((0 : ℤ) : ℝ) z = z
    simpa only [Int.cast_zero] using shift_zero ell (NeZero.ne ell) z
  add_vadd m n z := by
    change shift ell ((m+n : ℤ) : ℝ) z = shift ell (m : ℝ) (shift ell (n : ℝ) z)
    simpa only [Int.cast_add] using shift_add ell (NeZero.ne ell) m n z

/-- Genuine open angular strips have disjoint nonidentity integer translates. -/
theorem strip_disjoint (z : ℍ) :
    ∃ U ∈ nhds z, ∀ n : ℤ, ((shift ell n) '' U ∩ U).Nonempty → n = 0 := by
  let a : ℝ := (inverse ell z).2-1/2
  let U : Set ℍ := (localProjection ell a).source
  refine ⟨U,(localProjection ell a).open_source.mem_nhds (localProjection_cover ell z),?_⟩
  intro n hn
  obtain ⟨u,⟨v,hv,rfl⟩,hu⟩ := hn
  change v ∈ (localProjection ell a).source at hv
  change shift ell n v ∈ (localProjection ell a).source at hu
  rw [localProjection_source] at hv hu
  change a < (inverse ell v).2 ∧ (inverse ell v).2 < a+1 at hv
  change a < (inverse ell (shift ell n v)).2 ∧ (inverse ell (shift ell n v)).2 < a+1 at hu
  rw [inverse_shift ell (NeZero.ne ell)] at hu
  have hn' : (-1 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 := by constructor <;> linarith [hv.1,hv.2,hu.1,hu.2]
  have hi : (-1 : ℤ) < n ∧ n < 1 := by exact_mod_cast hn'
  omega

theorem quotient_covering_action :
    letI : AddAction ℤ ℍ := dilationAction ell
    IsAddQuotientCoveringMap (quotientMap ell) ℤ := by
  letI : AddAction ℤ ℍ := dilationAction ell
  refine { toIsQuotientMap := (quotientMap_openQuotient ell (NeZero.ne ell)).isQuotientMap
           continuous_const_vadd := ?_
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · intro n
    exact (shift_isometry ell n).continuous
  · intro z u
    change quotientMap ell z = quotientMap ell u ↔ ∃ n : ℤ, shift ell n u = z
    constructor
    · intro h
      obtain ⟨n,hn⟩ := (quotientMap_eq_iff ell (NeZero.ne ell) u z).mp h.symm
      exact ⟨n,hn.symm⟩
    · rintro ⟨n,rfl⟩
      apply Eq.symm
      exact (quotientMap_eq_iff ell (NeZero.ne ell) u _).mpr ⟨n,rfl⟩
  · exact strip_disjoint ell

/-- Full covering packaging for the actual integer-dilation orbit projection. -/
theorem quotient_isCoveringMap : IsCoveringMap (quotientMap ell) := by
  letI : AddAction ℤ ℍ := dilationAction ell
  exact (quotient_covering_action ell).isCoveringMap

/-- Every actual real path has a unique actual global continuous lift with prescribed initial value. -/
theorem existsUnique_lift (gamma : C(ℝ, Space ell)) (t0 : ℝ) (z : ℍ)
    (hz : quotientMap ell z = gamma t0) :
    ∃! G : C(ℝ, ℍ), G t0 = z ∧ quotientMap ell ∘ G = gamma :=
  (quotient_isCoveringMap ell).existsUnique_continuousMap_lifts gamma t0 z hz

/-- A continuous lift agrees locally with a genuine analytic inverse projection chart. -/
theorem lift_eventually_local (G : C(ℝ, ℍ)) (t : ℝ) :
    G =ᶠ[nhds t] localLift ell ((inverse ell (G t)).2-1/2) ∘ quotientMap ell ∘ G := by
  let a : ℝ := (inverse ell (G t)).2-1/2
  have hn := G.continuous.continuousAt.preimage_mem_nhds
    ((localProjection ell a).open_source.mem_nhds (localProjection_cover ell (G t)))
  filter_upwards [hn] with s hs
  have h := (localProjection ell a).left_inv hs
  rw [localProjection_apply,localProjection_symm] at h
  exact h.symm

/-- Actual smooth inverse branches derive regularity of every continuous real-path lift. -/
theorem lift_contMDiff (n : ℕ∞ω) (gamma : ℝ → Space ell) (hg : ContMDiff 𝓘(ℝ, ℝ) P n gamma)
    (G : C(ℝ, ℍ)) (hG : quotientMap ell ∘ G = gamma) : ContMDiff 𝓘(ℝ, ℝ) C n G := by
  intro t
  let a : ℝ := (inverse ell (G t)).2-1/2
  have ht : gamma t ∈ (localChart ell (NeZero.ne ell) a).source := by
    have hh := (localProjection ell a).map_source (localProjection_cover ell (G t))
    rw [localProjection_apply,localProjection_target] at hh
    simpa only [← hG,Function.comp_apply] using hh
  have hl := ((localLift_analytic ell a (gamma t) ht).of_le le_top).comp t (hg t)
  apply hl.congr_of_eventuallyEq
  have he := lift_eventually_local ell G t
  rw [hG] at he
  exact he

/-- Smooth real paths lift smoothly through the actual covering, with no assumed lifting wrapper. -/
theorem exists_smooth_lift (gamma : ℝ → Space ell) (hg : ContMDiff 𝓘(ℝ, ℝ) P 1 gamma)
    (t0 : ℝ) (z : ℍ) (hz : quotientMap ell z = gamma t0) :
    ∃ G : C(ℝ, ℍ), ContMDiff 𝓘(ℝ, ℝ) C 1 G ∧ G t0 = z ∧ quotientMap ell ∘ G = gamma := by
  obtain ⟨G,⟨h0,hG⟩,_⟩ := existsUnique_lift ell ⟨gamma,hg.continuous⟩ t0 z hz
  exact ⟨G,lift_contMDiff ell 1 gamma hg G hG,h0,hG⟩

/-- The actual endpoint of a lifted loop differs by a genuine integer dilation. -/
theorem lift_loop_endpoint (gamma : ℝ → Space ell) (G : ℝ → ℍ)
    (hG : quotientMap ell ∘ G = gamma) (a b : ℝ) (hab : gamma a = gamma b) :
    ∃ n : ℤ, G b = shift ell n (G a) := by
  apply (quotientMap_eq_iff ell (NeZero.ne ell) (G a) (G b)).mp
  change (quotientMap ell ∘ G) a = (quotientMap ell ∘ G) b
  rwa [hG]

open scoped Bundle in
theorem projection_norm (z : ℍ) (v : TangentSpace C z) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    ‖mfderiv C P (quotientMap ell) z v‖ = Real.sqrt (upperMetric z (realTangent z v) (realTangent z v)) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  have h := ThinPartFermiRiemannian.installed_projection_inner ell z v v
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h,Real.sqrt_sq (norm_nonneg _)]

/-- Actual hyperbolic conformal speed, using the actual manifold differential. -/
def hyperbolicSpeed (G : ℝ → ℍ) (t : ℝ) : ℝ :=
  Real.sqrt (upperMetric (G t) (realTangent (G t) (mfderiv 𝓘(ℝ, ℝ) C G t 1))
    (realTangent (G t) (mfderiv 𝓘(ℝ, ℝ) C G t 1)))

open scoped Bundle in
theorem projection_speed (G : ℝ → ℍ) (hG : ContMDiff 𝓘(ℝ, ℝ) C 1 G) (t : ℝ) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    ‖mfderiv 𝓘(ℝ, ℝ) P (quotientMap ell ∘ G) t 1‖ = hyperbolicSpeed G t := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  rw [mfderiv_comp_apply_of_eq t
    ((quotientMap_analytic ell).mdifferentiable (by simp) (G t)) (hG.mdifferentiable (by simp) t) rfl]
  exact projection_norm ell (G t) _

open scoped Bundle in
/-- Actual quotient path length is the hyperbolic conformal speed integral along any smooth lift. -/
theorem projection_pathELength (G : ℝ → ℍ) (hG : ContMDiff 𝓘(ℝ, ℝ) C 1 G) (a b : ℝ) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    Manifold.pathELength P (quotientMap ell ∘ G) a b =
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal (hyperbolicSpeed G t) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr
  intro t
  rw [← ofReal_norm,projection_speed ell G hG]

open scoped Bundle in
/-- Every actual smooth quotient path has its actual length represented by a smooth hyperbolic lift. -/
theorem exists_length_lift (gamma : ℝ → Space ell) (hg : ContMDiff 𝓘(ℝ, ℝ) P 1 gamma)
    (t0 : ℝ) (z : ℍ) (hz : quotientMap ell z = gamma t0) (a b : ℝ) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    ∃ G : C(ℝ, ℍ), ContMDiff 𝓘(ℝ, ℝ) C 1 G ∧ G t0 = z ∧ quotientMap ell ∘ G = gamma ∧
      Manifold.pathELength P gamma a b = ∫⁻ t in Set.Icc a b, ENNReal.ofReal (hyperbolicSpeed G t) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  obtain ⟨G,hG,h0,hp⟩ := exists_smooth_lift ell gamma hg t0 z hz
  exact ⟨G,hG,h0,hp,hp ▸ projection_pathELength ell G hG a b⟩

open scoped Bundle in
theorem parameter_norm (p v : Plane) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    ‖mfderiv P P (parameter ell) p v‖ =
      Real.sqrt (ThinPartCollarCylinder.metric ell p.1 v v) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  have h := (ThinPartFermiRiemannian.installed_inner ell (parameter ell p)
    (mfderiv P P (parameter ell) p v) (mfderiv P P (parameter ell) p v)).trans
      (parameter_metric ell p v v)
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h,Real.sqrt_sq (norm_nonneg _)]

def affinePath (p v : Plane) (t : ℝ) : Space ell := parameter ell (p+t • v)

theorem affinePath_analytic (p v : Plane) : ContMDiff 𝓘(ℝ, ℝ) P ω (affinePath ell p v) := by
  have hf : ContDiff ℝ ω (fun t : ℝ => p+t • v) := contDiff_const.add (contDiff_id.smul contDiff_const)
  exact (parameter_analytic ell).comp hf.contMDiff

theorem affine_differential (p v : Plane) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) P (fun s : ℝ => p+s • v) t 1 = v := by
  have hf : HasFDerivAt (fun s : ℝ => p+s • v)
      (0+(ContinuousLinearMap.id ℝ ℝ).smulRight v) t :=
    (hasFDerivAt_const p t).add ((hasFDerivAt_id (𝕜 := ℝ) t).smul_const v)
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun s : ℝ => p+s • v) t 1 = v
  rw [hf.fderiv]
  simp

open scoped Bundle in
theorem affinePath_speed (p v : Plane) (t : ℝ) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    ‖mfderiv 𝓘(ℝ, ℝ) P (affinePath ell p v) t 1‖ =
      Real.sqrt (ThinPartCollarCylinder.metric ell (p+t • v).1 v v) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  have hf : ContDiff ℝ ω (fun s : ℝ => p+s • v) := contDiff_const.add (contDiff_id.smul contDiff_const)
  change ‖mfderiv 𝓘(ℝ, ℝ) P (parameter ell ∘ (fun s : ℝ => p+s • v)) t 1‖ = _
  rw [mfderiv_comp_apply_of_eq t ((parameter_analytic ell).mdifferentiable (by simp) (p+t • v))
    (hf.contMDiff.mdifferentiable (by simp) t) rfl,affine_differential,parameter_norm]

open scoped Bundle in
theorem affinePath_length_lt_top (p v : Plane) (a b : ℝ) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    Manifold.pathELength P (affinePath ell p v) a b < (⊤ : ℝ≥0∞) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  have hc : Continuous (fun t : ℝ => Real.sqrt (ThinPartCollarCylinder.metric ell (p+t • v).1 v v)) := by
    unfold ThinPartCollarCylinder.metric
    fun_prop
  have hi : IntegrableOn (fun t : ℝ => Real.sqrt (ThinPartCollarCylinder.metric ell (p+t • v).1 v v))
      (Set.Icc a b) := hc.integrableOn_Icc
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  simp_rw [← ofReal_norm,affinePath_speed ell]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun t => Real.sqrt_nonneg _))).mp hi.hasFiniteIntegral

theorem parameter_surjective : Function.Surjective (parameter ell) :=
  (quotientMap_surjective ell).comp (homeomorph ell (NeZero.ne ell)).surjective

open scoped Bundle in
theorem riemannianEDist_finite (x y : Space ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    Manifold.riemannianEDist P x y < (⊤ : ℝ≥0∞) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  obtain ⟨p,rfl⟩ := parameter_surjective ell x
  obtain ⟨q,rfl⟩ := parameter_surjective ell y
  have h := Manifold.riemannianEDist_le_pathELength (I := P) (γ := affinePath ell p (q-p))
    (x := parameter ell p) (y := parameter ell q) (a := 0) (b := 1)
    ((affinePath_analytic ell p (q-p)).of_le (by simp)).contMDiffOn
    (by simp [affinePath]) (by simp [affinePath]) (by norm_num : (0 : ℝ) ≤ 1)
  exact h.trans_lt (affinePath_length_lt_top ell p (q-p) 0 1)

open scoped Bundle in
theorem length_edist_finite (x y : Space ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    letI : EMetricSpace (Space ell) := ThinPartFermiRiemannian.lengthSpace ell
    edist x y < (⊤ : ℝ≥0∞) := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  letI : EMetricSpace (Space ell) := ThinPartFermiRiemannian.lengthSpace ell
  change Manifold.riemannianEDist P x y < (⊤ : ℝ≥0∞)
  exact riemannianEDist_finite ell x y


/-- Conformal length of an actual upper-half-plane path, without identifying native distance. -/
def conformalPathLength (G : ℝ → ℍ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (hyperbolicSpeed G t)

/-- Infimum over every integer endpoint lift and every genuine smooth hyperbolic path. -/
def liftedDistance (z u : ℍ) : ℝ≥0∞ :=
  ⨅ (n : ℤ) (G : ℝ → ℍ) (_ : ContMDiff 𝓘(ℝ, ℝ) C 1 G)
    (_ : G 0 = z) (_ : G 1 = shift ell n u), conformalPathLength G

open scoped Bundle in
/-- The actual intrinsic quotient distance equals the complete lifted conformal path infimum.
Native upper-half-plane distance identification is a separate remaining proposition. -/
theorem riemannianEDist_eq_liftedDistance (z u : ℍ) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    Manifold.riemannianEDist P (quotientMap ell z) (quotientMap ell u) = liftedDistance ell z u := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  apply le_antisymm
  · refine le_iInf fun n => le_iInf fun G => le_iInf fun hG => le_iInf fun h0 => le_iInf fun h1 => ?_
    have hp : ContMDiff 𝓘(ℝ, ℝ) P 1 (quotientMap ell ∘ G) :=
      ((quotientMap_analytic ell).of_le (by simp)).comp hG
    have he : quotientMap ell (shift ell n u) = quotientMap ell u :=
      ((quotientMap_eq_iff ell (NeZero.ne ell) u _).mpr ⟨n,rfl⟩).symm
    have hb := Manifold.riemannianEDist_le_pathELength (I := P) (γ := quotientMap ell ∘ G)
      (x := quotientMap ell z) (y := quotientMap ell u) (a := 0) (b := 1)
      hp.contMDiffOn (by simp only [Function.comp_apply,h0]) (by simp only [Function.comp_apply,h1,he]) zero_le_one
    exact hb.trans_eq (projection_pathELength ell G hG 0 1)
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨gamma,h0,h1,hg,hlen,_,_⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
    obtain ⟨G,hG,hG0,hp⟩ := exists_smooth_lift ell gamma hg 0 z h0.symm
    have he : quotientMap ell u = quotientMap ell (G 1) := by
      rw [← h1,← hp]
      rfl
    obtain ⟨n,hn⟩ := (quotientMap_eq_iff ell (NeZero.ne ell) u (G 1)).mp he
    have hb : liftedDistance ell z u ≤ conformalPathLength G :=
      iInf_le_of_le n (iInf_le_of_le (G : ℝ → ℍ) (iInf_le_of_le hG
        (iInf_le_of_le hG0 (iInf_le_of_le hn le_rfl))))
    have hl : conformalPathLength G = Manifold.pathELength P gamma 0 1 := by
      rw [← hp,projection_pathELength ell G hG]
      rfl
    exact (hb.trans_eq hl).trans_lt hlen


def axis (t : ℝ) : Space ell := parameter ell (0,t)

theorem axis_analytic : ContMDiff 𝓘(ℝ, ℝ) P ω (axis ell) :=
  (parameter_analytic ell).comp ((contDiff_const.prodMk contDiff_id).contMDiff)

theorem axis_period (t : ℝ) : axis ell (t+1) = axis ell t := by
  apply (quotientMap_eq_iff ell (NeZero.ne ell) (lift ell (0,t+1)) (lift ell (0,t))).mpr
  refine ⟨-1,?_⟩
  have h := lift_add ell 0 (t+1) (-1)
  simpa using h

open scoped Bundle in
theorem axis_speed (hell : 0 < ell) (t : ℝ) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    ‖mfderiv 𝓘(ℝ, ℝ) P (axis ell) t 1‖ = ell := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  have hc : mfderiv 𝓘(ℝ, ℝ) P (fun s : ℝ => ((0 : ℝ),s)) t 1 = (0,1) := by
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun L => L 1) (((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)).fderiv)
  change ‖mfderiv 𝓘(ℝ, ℝ) P (parameter ell ∘ (fun s : ℝ => ((0 : ℝ),s))) t 1‖ = _
  rw [mfderiv_comp_apply_of_eq t ((parameter_analytic ell).mdifferentiable (by simp) (0,t))
    (((show ContDiff ℝ ω (fun s : ℝ => ((0 : ℝ),s)) from contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable (by simp) t) rfl,hc,parameter_norm]
  simp only [ThinPartCollarCylinder.metric,Real.cosh_zero,mul_one,zero_mul,zero_add]
  exact Real.sqrt_sq hell.le

open scoped Bundle in
theorem axis_length (hell : 0 < ell) :
    letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
    Manifold.pathELength P (axis ell) 0 1 = ENNReal.ofReal ell := by
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  simp_rw [← ofReal_norm,axis_speed ell hell]
  simp

/-- Actual lifted core period is not a closed path upstairs. -/
theorem genuine_axis_lift :
    (quotientMap ell (lift ell (0,1)) = quotientMap ell (lift ell (0,0))) ∧
      lift ell (0,1) ≠ lift ell (0,0) := by
  constructor
  · simpa only [axis,parameter,zero_add] using axis_period ell 0
  · intro he
    have h := congrArg (inverse ell) he
    rw [inverse_left ell (NeZero.ne ell),inverse_left ell (NeZero.ne ell)] at h
    norm_num at h

end Bolza.ThinPartFermiPaths
