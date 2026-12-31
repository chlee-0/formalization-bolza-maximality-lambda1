/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiPaths
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartHyperbolicDistance
open Topology MeasureTheory Filter Set Bundle
open scoped ContDiff Manifold ENNReal UpperHalfPlane
open ThinPartFermi ThinPartFermiCovering ThinPartFermiPaths
local notation "C" => 𝓘(ℝ, ℂ)
local notation "R" => 𝓘(ℝ, ℝ)

def ambient (G : ℝ → ℍ) (t : ℝ) : ℂ := (G t : ℂ)
def speed (G : ℝ → ℍ) (t : ℝ) : ℝ := ‖deriv (ambient G) t‖/(G t).im

theorem ambient_contDiff (G : ℝ → ℍ) (hG : ContMDiff R C 1 G) : ContDiff ℝ 1 (ambient G) := by
  have h : ContMDiff R C 1 (ambient G) := (coe_analytic.of_le (by simp)).comp hG
  exact contMDiff_iff_contDiff.mp h

theorem tangent_velocity (G : ℝ → ℍ) (hG : ContMDiff R C 1 G) (t : ℝ) :
    realTangent (G t) (mfderiv R C G t 1) = Complex.equivRealProdCLM (deriv (ambient G) t) := by
  have h := mfderiv_comp_apply_of_eq t (coe_analytic.mdifferentiable (by simp) (G t))
    (hG.mdifferentiable (by simp) t) rfl (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h
  change deriv (ambient G) t = complexTangent (G t) (mfderiv R C G t 1) at h
  change Complex.equivRealProdCLM (complexTangent (G t) (mfderiv R C G t 1)) = _
  rw [← h]

theorem hyperbolicSpeed_eq_speed (G : ℝ → ℍ) (hG : ContMDiff R C 1 G) (t : ℝ) :
    hyperbolicSpeed G t = speed G t := by
  rw [hyperbolicSpeed,tangent_velocity G hG t]
  let v := deriv (ambient G) t
  have hv : v.re*v.re+v.im*v.im = ‖v‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
  change Real.sqrt ((v.re*v.re+v.im*v.im)/(G t).im^2) = ‖v‖/(G t).im
  rw [hv,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (G t).im_pos.le]

theorem speed_nonneg (G : ℝ → ℍ) (t : ℝ) : 0 ≤ speed G t :=
  div_nonneg (norm_nonneg _) (G t).im_pos.le

theorem speed_continuous (G : ℝ → ℍ) (hG : ContMDiff R C 1 G) : Continuous (speed G) :=
  (ambient_contDiff G hG).continuous_deriv_one.norm.div
    (UpperHalfPlane.continuous_im.comp hG.continuous) (fun t => (G t).im_ne_zero)

/-- Pointwise native-distance slope control requires no differentiability of distance at the anchor. -/
theorem distance_slope_le (G : ℝ → ℍ) (z : ℍ) (t s : ℝ) (hts : t < s) :
    slope (fun u => dist z (G u)) t s ≤
      ‖slope (ambient G) t s‖/Real.sqrt ((G t).im*(G s).im) := by
  have hd : 0 ≤ (s-t)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hts).le
  change (s-t)⁻¹*(dist z (G s)-dist z (G t)) ≤
    ‖(s-t)⁻¹ • ((G s : ℂ)-(G t : ℂ))‖/Real.sqrt ((G t).im*(G s).im)
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (sub_pos.mpr hts)]
  calc
    _ ≤ (s-t)⁻¹*dist (G t) (G s) := mul_le_mul_of_nonneg_left (by linarith [dist_triangle z (G t) (G s)]) hd
    _ ≤ (s-t)⁻¹*(dist (G t : ℂ) (G s : ℂ)/Real.sqrt ((G t).im*(G s).im)) :=
      mul_le_mul_of_nonneg_left (UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _) hd
    _ = _ := by rw [dist_eq_norm,norm_sub_rev]; ring

theorem norm_slope_limit (G : ℝ → ℍ) (hG : ContMDiff R C 1 G) (t : ℝ) :
    Tendsto (fun s => ‖slope (ambient G) t s‖/Real.sqrt ((G t).im*(G s).im)) (nhdsWithin t (Ioi t))
      (nhds (speed G t)) := by
  have hd := ((ambient_contDiff G hG).differentiable (by simp) t).hasDerivAt
  have hi := (UpperHalfPlane.continuous_im.comp hG.continuous).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : nhdsWithin t (Ioi t) ≤ nhds t)
  have hy : Tendsto (fun s => Real.sqrt ((G t).im*(G s).im)) (nhdsWithin t (Ioi t)) (nhds (G t).im) := by
    have hh := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (G t).im) (nhdsWithin t (Ioi t)) (nhds (G t).im)).mul hi).sqrt
    simpa only [Function.comp_apply,Real.sqrt_mul_self (G t).im_pos.le] using hh
  exact (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).norm.div hy (G t).im_ne_zero

theorem distance_slope_bound (G : ℝ → ℍ) (hG : ContMDiff R C 1 G) (z : ℍ) (t r : ℝ)
    (hr : speed G t < r) : ∃ᶠ s in nhdsWithin t (Ioi t), slope (fun u => dist z (G u)) t s < r := by
  have hq := (norm_slope_limit G hG t) (isOpen_Iio.mem_nhds hr)
  have he : ∀ᶠ s in nhdsWithin t (Ioi t), slope (fun u => dist z (G u)) t s < r := by
    filter_upwards [hq,self_mem_nhdsWithin] with s hs hts
    exact (distance_slope_le G z t s hts).trans_lt hs
  exact he.frequently

/-- Integrating the native-distance Dini slope gives the exact conformal speed budget. -/
theorem dist_le_integral_speed (G : ℝ → ℍ) (hG : ContMDiff R C 1 G) (a b : ℝ) (hab : a ≤ b) :
    dist (G a) (G b) ≤ ∫ t in a..b, speed G t := by
  have hc := speed_continuous G hG
  have hB (t : ℝ) : HasDerivAt (fun u => ∫ s in a..u, speed G s) (speed G t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hBc : Continuous (fun u => ∫ s in a..u, speed G s) :=
    continuous_iff_continuousAt.mpr (fun t => (hB t).continuousAt)
  have hb := image_le_of_liminf_slope_right_le_deriv_boundary (a := a) (b := b)
    ((continuous_const.dist hG.continuous).continuousOn)
    (by simp : dist (G a) (G a) ≤ ∫ s in a..a, speed G s) hBc.continuousOn
    (fun t _ => (hB t).hasDerivWithinAt)
    (fun t _ r hr => distance_slope_bound G hG (G a) t r hr)
  exact hb ⟨hab,le_rfl⟩

theorem conformalPathLength_eq_integral (G : ℝ → ℍ) (hG : ContMDiff R C 1 G) :
    conformalPathLength G = ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1, speed G t) := by
  unfold conformalPathLength
  simp_rw [hyperbolicSpeed_eq_speed G hG]
  exact (ofReal_integral_eq_lintegral_ofReal (speed_continuous G hG).integrableOn_Icc
    (ae_of_all _ (speed_nonneg G))).symm

/-- Every actual C1 hyperbolic path has conformal length at least its native endpoint distance. -/
theorem edist_le_conformalPathLength (G : ℝ → ℍ) (hG : ContMDiff R C 1 G) :
    edist (G 0) (G 1) ≤ conformalPathLength G := by
  rw [edist_dist,conformalPathLength_eq_integral G hG]
  apply ENNReal.ofReal_le_ofReal
  have h := dist_le_integral_speed G hG 0 1 zero_le_one
  rw [intervalIntegral.integral_of_le zero_le_one,restrict_Ioc_eq_restrict_Icc] at h
  exact h

/-- The precise remaining upper-bound adapter is existence of paths attaining this infimum. -/
def pathDistance (z u : ℍ) : ℝ≥0∞ :=
  ⨅ (G : ℝ → ℍ) (_ : ContMDiff R C 1 G) (_ : G 0 = z) (_ : G 1 = u), conformalPathLength G

theorem edist_le_pathDistance (z u : ℍ) : edist z u ≤ pathDistance z u := by
  refine le_iInf fun G => le_iInf fun hG => le_iInf fun h0 => le_iInf fun h1 => ?_
  simpa only [h0,h1] using edist_le_conformalPathLength G hG

/-- Real translations are analytic in the actual library upper-half-plane atlas. -/
theorem translate_analytic (a : ℝ) : ContMDiff C C ω (fun z : ℍ => a +ᵥ z) := by
  intro z
  refine contMDiffAt_iff_target.mpr ⟨(UpperHalfPlane.isometry_real_vadd a).continuous.continuousAt,?_⟩
  change ContMDiffAt C C ω (fun z : ℍ => (a : ℂ)+(z : ℂ)) z
  exact contMDiffAt_const.add (coe_analytic z)

theorem translate_speed (a : ℝ) (G : ℝ → ℍ) (hG : ContMDiff R C 1 G) (t : ℝ) :
    hyperbolicSpeed (fun s => a +ᵥ G s) t = hyperbolicSpeed G t := by
  have ht : ContMDiff R C 1 (fun s => a +ᵥ G s) := ((translate_analytic a).of_le (by simp)).comp hG
  rw [hyperbolicSpeed_eq_speed _ ht,hyperbolicSpeed_eq_speed G hG]
  have hh : ambient (fun s => a +ᵥ G s) = (fun s => (a : ℂ)+ambient G s) := by
    funext s; exact UpperHalfPlane.coe_vadd a (G s)
  unfold speed
  rw [hh]
  simp only [deriv_const_add,UpperHalfPlane.vadd_im]

def fermiPath (a : ℝ) (p v : Plane) (t : ℝ) : ℍ := a +ᵥ lift 1 (p+t • v)

theorem fermiPath_analytic (a : ℝ) (p v : Plane) : ContMDiff R C ω (fermiPath a p v) := by
  have hf : ContDiff ℝ ω (fun t : ℝ => p+t • v) := contDiff_const.add (contDiff_id.smul contDiff_const)
  exact (translate_analytic a).comp ((lift_analytic 1).comp hf.contMDiff)

open scoped Bundle in
theorem fermiPath_speed (a : ℝ) (p v : Plane) (t : ℝ) :
    hyperbolicSpeed (fermiPath a p v) t = Real.sqrt (ThinPartCollarCylinder.metric 1 (p+t • v).1 v v) := by
  have hf : ContDiff ℝ ω (fun t : ℝ => p+t • v) := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hG : ContMDiff R C 1 (fun t => lift 1 (p+t • v)) := ((lift_analytic 1).comp hf.contMDiff).of_le (by simp)
  change hyperbolicSpeed (fun s => a +ᵥ lift 1 (p+s • v)) t = _
  rw [translate_speed a _ hG]
  letI : RiemannianBundle (fun q : ThinPartFermiQuotient.Space 1 => TangentSpace 𝓘(ℝ,Plane) q) := ThinPartFermiRiemannian.bundle 1
  have hp := projection_speed 1 (fun t => lift 1 (p+t • v)) hG t
  rw [← hp]
  change ‖mfderiv R 𝓘(ℝ,Plane) (ThinPartFermiPaths.affinePath 1 p v) t 1‖ = _
  exact affinePath_speed 1 p v t

/-- A radial Fermi line has native distance equal to radial parameter displacement. -/
theorem radial_dist (r s theta : ℝ) : dist (lift 1 (r,theta)) (lift 1 (s,theta)) = |r-s| := by
  apply Real.cosh_strictMonoOn.injOn dist_nonneg (abs_nonneg _)
  rw [Real.cosh_abs,UpperHalfPlane.cosh_dist',Real.cosh_sub]
  simp only [lift_re,lift_im,x,y,scale,Real.tanh_eq_sinh_div_cosh]
  field_simp [ne_of_gt (Real.cosh_pos r),ne_of_gt (Real.cosh_pos s),ne_of_gt (Real.exp_pos (1*theta))]
  linear_combination -(Real.cosh s)^2 * Real.cosh_sq_sub_sinh_sq r -
    (Real.cosh r)^2 * Real.cosh_sq_sub_sinh_sq s

/-- The inverse angular coordinate measures the Euclidean circle radius. -/
theorem inverse_scale_sq (z : ℍ) : (z.im*Real.cosh (radius z))^2 = z.re^2+z.im^2 := by
  have hs : Real.sinh (radius z) = z.re/z.im := Real.sinh_arsinh _
  have hh := Real.cosh_sq_sub_sinh_sq (radius z)
  rw [hs] at hh
  field_simp [z.im_ne_zero] at hh
  nlinarith

/-- Each pair is on a translated vertical Fermi line or a translated radial Fermi line. -/
theorem exists_fermi_line (z u : ℍ) :
    ∃ (a : ℝ) (p q : Plane), a +ᵥ lift 1 p = z ∧ a +ᵥ lift 1 q = u ∧
      ((p.1 = 0 ∧ q.1 = 0) ∨ p.2 = q.2) := by
  by_cases hre : z.re = u.re
  · let a := z.re
    let z0 : ℍ := (-a) +ᵥ z
    let u0 : ℍ := (-a) +ᵥ u
    have hz : radius z0 = 0 := by simp [radius,z0,a,UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im]
    have hu : radius u0 = 0 := by simp [radius,u0,a,UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im,hre]
    refine ⟨a,inverse 1 z0,inverse 1 u0,?_,?_,Or.inl ⟨hz,hu⟩⟩
    · rw [inverse_right 1 one_ne_zero]; simp [z0]
    · rw [inverse_right 1 one_ne_zero]; simp [u0]
  · let a := (z.re^2+z.im^2-(u.re^2+u.im^2))/(2*(z.re-u.re))
    let z0 : ℍ := (-a) +ᵥ z
    let u0 : ℍ := (-a) +ᵥ u
    have hc : z0.re^2+z0.im^2 = u0.re^2+u0.im^2 := by
      dsimp [z0,u0,a]
      simp only [UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im]
      field_simp [sub_ne_zero.mpr hre]
      <;> ring
    have hs : z0.im*Real.cosh (radius z0) = u0.im*Real.cosh (radius u0) := by
      have hz := inverse_scale_sq z0
      have hu := inverse_scale_sq u0
      have hp := mul_pos z0.im_pos (Real.cosh_pos (radius z0))
      have hq := mul_pos u0.im_pos (Real.cosh_pos (radius u0))
      nlinarith
    refine ⟨a,inverse 1 z0,inverse 1 u0,?_,?_,Or.inr ?_⟩
    · rw [inverse_right 1 one_ne_zero]; simp [z0]
    · rw [inverse_right 1 one_ne_zero]; simp [u0]
    · change Real.log (z0.im*Real.cosh (radius z0))/1 = Real.log (u0.im*Real.cosh (radius u0))/1
      rw [hs]

theorem vertical_dist (theta phi : ℝ) : dist (lift 1 (0,theta)) (lift 1 (0,phi)) = |theta-phi| := by
  rw [UpperHalfPlane.dist_of_re_eq (by simp [lift_re,x]),Real.dist_eq]
  simp [lift_im,y,scale]

theorem fermiPath_length_const (a : ℝ) (p v : Plane) (c : ℝ)
    (hc : ∀ t : ℝ, Real.sqrt (ThinPartCollarCylinder.metric 1 (p+t • v).1 v v) = c) :
    conformalPathLength (fermiPath a p v) = ENNReal.ofReal c := by
  unfold conformalPathLength
  simp_rw [fermiPath_speed,hc]
  simp

/-- Actual translated vertical/radial Fermi paths attain the native endpoint distance. -/
theorem fermi_line_length (a : ℝ) (p q : Plane)
    (hline : (p.1 = 0 ∧ q.1 = 0) ∨ p.2 = q.2) :
    conformalPathLength (fermiPath a p (q-p)) = edist (a +ᵥ lift 1 p) (a +ᵥ lift 1 q) := by
  rw [edist_dist,(UpperHalfPlane.isometry_real_vadd a).dist_eq]
  rcases p with ⟨r,theta⟩
  rcases q with ⟨s,phi⟩
  rcases hline with ⟨hr,hs⟩ | htheta
  · dsimp only at hr hs
    subst r; subst s
    rw [vertical_dist]
    apply fermiPath_length_const
    intro t
    simp [ThinPartCollarCylinder.metric,Real.sqrt_mul_self_eq_abs,abs_sub_comm]
  · dsimp only at htheta
    subst phi
    rw [radial_dist]
    apply fermiPath_length_const
    intro t
    simp [ThinPartCollarCylinder.metric,Real.sqrt_mul_self_eq_abs,abs_sub_comm]

/-- A concrete globally analytic path attains native distance between every pair. -/
theorem exists_minimizing_path (z u : ℍ) :
    ∃ G : ℝ → ℍ, ContMDiff R C ω G ∧ G 0 = z ∧ G 1 = u ∧ conformalPathLength G = edist z u := by
  obtain ⟨a,p,q,hz,hu,hl⟩ := exists_fermi_line z u
  refine ⟨fermiPath a p (q-p),fermiPath_analytic a p (q-p),?_,?_,?_⟩
  · simpa only [fermiPath,zero_smul,add_zero] using hz
  · simpa [fermiPath] using hu
  · simpa only [hz,hu] using fermi_line_length a p q hl

/-- Native hyperbolic edistance is precisely the actual C1 conformal path infimum. -/
theorem pathDistance_eq_edist (z u : ℍ) : pathDistance z u = edist z u := by
  apply le_antisymm
  · obtain ⟨G,hG,h0,h1,hlen⟩ := exists_minimizing_path z u
    have hb : pathDistance z u ≤ conformalPathLength G :=
      iInf_le_of_le G (iInf_le_of_le (hG.of_le (by simp))
        (iInf_le_of_le h0 (iInf_le_of_le h1 le_rfl)))
    exact hb.trans_eq hlen
  · exact edist_le_pathDistance z u

open scoped Bundle in
/-- The constructed quotient intrinsic metric is the native hyperbolic integer-orbit metric. -/
theorem quotient_riemannianEDist (ell : ℝ) [NeZero ell] (z u : ℍ) :
    letI : RiemannianBundle (fun q : ThinPartFermiQuotient.Space ell => TangentSpace 𝓘(ℝ,Plane) q) := ThinPartFermiRiemannian.bundle ell
    Manifold.riemannianEDist 𝓘(ℝ,Plane) (ThinPartFermiQuotient.quotientMap ell z)
      (ThinPartFermiQuotient.quotientMap ell u) = ⨅ n : ℤ, edist z (ThinPartFermiQuotient.shift ell n u) := by
  letI : RiemannianBundle (fun q : ThinPartFermiQuotient.Space ell => TangentSpace 𝓘(ℝ,Plane) q) := ThinPartFermiRiemannian.bundle ell
  rw [riemannianEDist_eq_liftedDistance]
  change (⨅ n : ℤ, pathDistance z (ThinPartFermiQuotient.shift ell n u)) = _
  simp_rw [pathDistance_eq_edist]

/-- Nontrivial vertical data test the exact conformal/native length identity. -/
theorem genuine_vertical_distance :
    conformalPathLength (fermiPath 0 (0,0) (0,1)) = ENNReal.ofReal 1 ∧
      edist (lift 1 (0,0)) (lift 1 (0,1)) = ENNReal.ofReal 1 := by
  have hh := fermi_line_length 0 (0,0) (0,1) (Or.inl ⟨rfl,rfl⟩)
  have hd : edist (lift 1 (0,0)) (lift 1 (0,1)) = ENNReal.ofReal 1 := by
    rw [edist_dist,vertical_dist]; norm_num
  constructor
  · simpa using hh.trans (by simpa using hd)
  · exact hd

end Bolza.ThinPartHyperbolicDistance
