/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0RealHolomorphicInverse
public import Bolza.WPDiskHarmonicPullback
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Bolza.WPDiskRealHarmonicPullback
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane
def alpha (A B : ℂ) : ℂ := (A-I*B)/2
def beta (A B : ℂ) : ℂ := (A+I*B)/2
def recover (q A B : ℂ) : ℂ := ((q*A^2).re:ℂ)-I*((q*A*B).re:ℂ)

theorem alpha_beta (A B : ℂ) : alpha A B+beta A B=A := by
  unfold alpha beta
  ring

theorem beta_zero (A B : ℂ) : beta A B=0 ↔ B=I*A := by
  constructor
  · intro h
    have hh : A+I*B=0 := (div_eq_zero_iff.mp h).resolve_right (by norm_num)
    have hr := congrArg Complex.re hh
    have hi := congrArg Complex.im hh
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] at * <;> linarith
  · intro h
    apply Complex.ext <;> simp [beta,h,Complex.mul_re,Complex.mul_im]

theorem alpha_zero (A B : ℂ) : alpha A B=0 ↔ B= -I*A := by
  constructor
  · intro h
    have hh : A-I*B=0 := (div_eq_zero_iff.mp h).resolve_right (by norm_num)
    have hr := congrArg Complex.re hh
    have hi := congrArg Complex.im hh
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] at * <;> linarith
  · intro h
    apply Complex.ext <;> simp [alpha,h,Complex.mul_re,Complex.mul_im]

theorem wirtinger_product (A B : ℂ) (he : ‖A‖^2=‖B‖^2)
    (ho : A.re*B.re+A.im*B.im=0) : alpha A B*conj (beta A B)=0 := by
  have hs := he
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hs
  apply Complex.ext <;> simp [alpha,beta,map_ofNat,Complex.mul_re,Complex.mul_im] <;> nlinarith

theorem branches (A B : ℂ) (he : ‖A‖^2=‖B‖^2)
    (ho : A.re*B.re+A.im*B.im=0) : B=I*A ∨ B= -I*A := by
  rcases mul_eq_zero.mp (wirtinger_product A B he ho) with h|h
  · exact Or.inr ((alpha_zero A B).mp h)
  · left
    apply (beta_zero A B).mp
    have hh := congrArg (conj : ℂ → ℂ) h
    simpa only [Complex.conj_conj,map_zero] using hh

theorem recover_positive (q A : ℂ) : recover q A (I*A)=q*A^2 := by
  apply Complex.ext <;> simp [recover,pow_two,Complex.mul_re,Complex.mul_im] <;> ring

theorem recover_negative (q A : ℂ) : recover q A (-I*A)=conj (q*A^2) := by
  apply Complex.ext <;> simp [recover,pow_two,Complex.mul_re,Complex.mul_im] <;> ring

theorem recover_norm (q A B : ℂ) (he : ‖A‖^2=‖B‖^2)
    (ho : A.re*B.re+A.im*B.im=0) : ‖recover q A B‖=‖q‖*‖A‖^2 := by
  rcases branches A B he ho with rfl|rfl
  · rw [recover_positive,norm_mul,norm_pow]
  · rw [recover_negative,norm_conj,norm_mul,norm_pow]

theorem linear_formula (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    L v=v.re • L 1+v.im • L I := by
  have h : v=v.re • (1:ℂ)+v.im • I := by
    simpa only [Complex.real_smul,mul_one] using (Complex.re_add_im v).symm
  conv_lhs => rw [h]
  simp only [map_add,map_smul]

theorem linear_positive (L : ℂ →L[ℝ] ℂ) (h : L I=I*L 1) (v : ℂ) : L v=L 1*v := by
  rw [linear_formula L v,h]
  apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

theorem linear_negative (L : ℂ →L[ℝ] ℂ) (h : L I= -I*L 1) (v : ℂ) : L v=L 1*conj v := by
  rw [linear_formula L v,h]
  apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

theorem full_reconstruction (q : ℂ) (L : ℂ →L[ℝ] ℂ)
    (he : ‖L 1‖^2=‖L I‖^2) (ho : (L 1).re*(L I).re+(L 1).im*(L I).im=0) (v w : ℂ) :
    (q*L v*L w).re=(recover q (L 1) (L I)*v*w).re := by
  rcases branches (L 1) (L I) he ho with h|h
  · rw [h,recover_positive,linear_positive L h v,linear_positive L h w]
    congr 1
    ring
  · rw [h,recover_negative,linear_negative L h v,linear_negative L h w]
    apply Eq.trans (b := (conj (q*(L 1)^2*(conj v)*(conj w))).re)
    · simp only [Complex.conj_re]
      congr 1
      ring
    · simp only [map_mul,Complex.conj_conj]

theorem inner_components (A B : ℂ) : inner ℝ A B=A.re*B.re+A.im*B.im := by
  rw [Complex.inner]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem columns_of_metric (r d : ℝ) (L : ℂ →L[ℝ] ℂ) (hr : 0<r) (hd : 0<d)
    (hm : ∀ v w : ℂ,r*inner ℝ (L v) (L w)=d*(v.re*w.re+v.im*w.im)) :
    r*‖L 1‖^2=d ∧ ‖L 1‖^2=‖L I‖^2 ∧
      (L 1).re*(L I).re+(L 1).im*(L I).im=0 ∧ L 1 ≠ 0 := by
  have h1 := hm 1 1
  have hI := hm I I
  have hc := hm 1 I
  simp only [real_inner_self_eq_norm_sq,Complex.one_re,Complex.one_im,Complex.I_re,
    Complex.I_im,one_mul,mul_one,mul_zero,zero_mul,add_zero,zero_add] at h1 hI hc
  have he : ‖L 1‖^2=‖L I‖^2 := (mul_left_cancel₀ (ne_of_gt hr)) (h1.trans hI.symm)
  have ho : inner ℝ (L 1) (L I)=0 := (mul_eq_zero.mp hc).resolve_left (ne_of_gt hr)
  rw [inner_components] at ho
  refine ⟨h1,he,ho,?_⟩
  intro hz
  rw [hz,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] at h1
  linarith

theorem normalized_norm (q A B : ℂ) (r d : ℝ) (hr : 0<r) (hd : 0<d)
    (he : ‖A‖^2=‖B‖^2) (ho : A.re*B.re+A.im*B.im=0) (hm : r*‖A‖^2=d) :
    ‖conj (recover q A B)/(d:ℂ)‖=‖q‖/r := by
  have ha : ‖A‖^2 ≠ 0 := by intro hz;rw [hz,mul_zero] at hm;linarith
  rw [norm_div,norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,recover_norm q A B he ho,← hm]
  have hn : ‖A‖ ≠ 0 := by intro hz;apply ha;simp [hz]
  field_simp [hn,ne_of_gt hr]


open GluedCurve CurveAtlas H0RealHolomorphic
open Bolza.ThinPartCayleySchwarz
local notation "Ir" => 𝓘(ℝ,ℂ)
attribute [local instance] H0RealTensorBundle.canonicalCotAdd

/-- Recover from BOTH actual real tangent inputs, without choosing a complex orientation. -/
def realPullCoefficient (H : NativeRealSection) (f : ℂ → Space) (u : ℂ) : ℂ :=
  (H (f u) (mfderiv Ir Ir f u (1:ℂ)) (mfderiv Ir Ir f u (1:ℂ)) : ℂ)-
    Complex.I*(H (f u) (mfderiv Ir Ir f u (1:ℂ)) (mfderiv Ir Ir f u Complex.I) : ℂ)

def chartDerivative (f : ℂ → Space) (u : ℂ) (i : Bool) (k : Kind)
    (hp : f u∈(chart i k).source) : ℂ →L[ℝ] ℂ :=
  (LocalConformalFrame.coordinates i k (f u) hp).toContinuousLinearMap.comp (mfderiv Ir Ir f u)

theorem chartDerivative_apply (f : ℂ → Space) (u : ℂ) (i : Bool) (k : Kind)
    (hp : f u∈(chart i k).source) (v : ℂ) :
    chartDerivative f u i k hp v = LocalConformalFrame.coordinates i k (f u) hp (mfderiv Ir Ir f u v) := rfl

/-- Actual scalar real derivative in the SAME original chart; no complex regularity input. -/
theorem chartDerivative_fderiv (f : ℂ → Space) (u : ℂ) (hf : MDifferentiableAt Ir Ir f u)
    (i : Bool) (k : Kind) (hp : f u∈(chart i k).source) (v : ℂ) :
    chartDerivative f u i k hp v=fderiv ℝ ((chart i k) ∘ f) u v := by
  have h := mfderiv_comp_apply_of_eq u
    ((mdifferentiable_of_mem_atlas (I := Ir) (chart_mem i k)).mdifferentiableAt hp) hf rfl v
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ ((chart i k) ∘ f) u v =
    LocalConformalFrame.coordinates i k (f u) hp (mfderiv Ir Ir f u v) at h
  exact h.symm

theorem realPull_in_chart (H : NativeRealSection) (hs : FiberSymmetric H)
    (ht : CoordinateTraceFree H) (f : ℂ → Space) (u : ℂ) (i : Bool) (k : Kind)
    (hp : f u∈(chart i k).source) :
    realPullCoefficient H f u = recover (coefficientAtR H i k (f u))
      (chartDerivative f u i k hp 1) (chartDerivative f u i k hp Complex.I) := by
  unfold realPullCoefficient recover
  rw [H0RealHolomorphicInverse.local_reconstruct H hs ht i k (f u) hp,
    H0RealHolomorphicInverse.local_reconstruct H hs ht i k (f u) hp]
  simp only [chartDerivative_apply,pow_two,mul_assoc]

theorem actual_chart_metric (C : MeasurableFrame.Cover)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (f : ℂ → Space) (u : ℂ) (i : Bool) (k : Kind) (hp : f u∈(chart i k).source)
    (d : ℝ) (hm : ∀ v w : ℂ,g0.g.inner (f u) (mfderiv Ir Ir f u v) (mfderiv Ir Ir f u w)=
      d*(v.re*w.re+v.im*w.im)) (v w : ℂ) :
    rho i k ⟨f u,hp⟩ * inner ℝ (chartDerivative f u i k hp v) (chartDerivative f u i k hp w)=
      d*(v.re*w.re+v.im*w.im) := by
  have h := hm v w
  rw [hbase,FrameChange.assembledMetric_in_chart C rho hr i k _ hp,LocalConformalFrame.metric_apply] at h
  exact h

theorem realPull_full (H : NativeRealSection) (hs : FiberSymmetric H) (ht : CoordinateTraceFree H)
    (f : ℂ → Space) (u : ℂ) (i : Bool) (k : Kind) (hp : f u∈(chart i k).source)
    (he : ‖chartDerivative f u i k hp 1‖^2=‖chartDerivative f u i k hp Complex.I‖^2)
    (ho : (chartDerivative f u i k hp 1).re*(chartDerivative f u i k hp Complex.I).re+
      (chartDerivative f u i k hp 1).im*(chartDerivative f u i k hp Complex.I).im=0)
    (v w : ℂ) :
    H (f u) (mfderiv Ir Ir f u v) (mfderiv Ir Ir f u w) = (realPullCoefficient H f u*v*w).re := by
  rw [H0RealHolomorphicInverse.local_reconstruct H hs ht i k (f u) hp,realPull_in_chart H hs ht f u i k hp]
  exact full_reconstruction _ (chartDerivative f u i k hp) he ho v w

/-- The real cover input is only MDifferentiable, not complex ContMDiff. -/
theorem disk_real_metric
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (pr : ℍ → Space) (hpr : MDifferentiable Ir Ir pr)
    (hg : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr z)
      (mfderiv Ir Ir pr z v) (mfderiv Ir Ir pr z w)=
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))
    (z : ℍ) (u v w : ℂ) (hu : ‖u‖<1) :
    g0.g.inner (pr (fromDisk z u)) (mfderiv Ir Ir (pr ∘ fromDisk z) u v)
      (mfderiv Ir Ir (pr ∘ fromDisk z) u w)=WPDiskMeanValue.density u*(v.re*w.re+v.im*w.im) := by
  have hc (t : ℂ) : mfderiv Ir Ir (pr ∘ fromDisk z) u t=
      mfderiv Ir Ir pr (fromDisk z u) (mfderiv Ir Ir (fromDisk z) u t) :=
    mfderiv_comp_apply_of_eq u (hpr _) ((WPDiskVolume.fromDisk_real_analyticAt z u hu).mdifferentiableAt (by simp)) rfl t
  rw [hc v,hc w]
  exact (hg (fromDisk z u) _ _).trans (WPDiskVolume.cayley_metric z u v w hu)

theorem disk_density_positive (u : ℂ) (hu : ‖u‖<1) : 0<WPDiskMeanValue.density u := by
  unfold WPDiskMeanValue.density
  have hn := norm_nonneg u
  exact div_pos (by norm_num) (sq_pos_of_ne_zero (by nlinarith))

def diskRecovered (H : NativeRealSection) (pr : ℍ → Space) (z : ℍ) (u : ℂ) : ℂ :=
  realPullCoefficient H (pr ∘ fromDisk z) u

theorem inverse_coefficient (H : RealHolomorphicSection) (i : Bool) (k : Kind)
    (p : Space) (hp : p∈(chart i k).source) :
    H0ComplexRegularBundle.coefficientAt (H0RealHolomorphicInverse.fromRealHolomorphic H) i k p=
      coefficientAtR H.val i k p := by
  have h := coefficientAtR_toRealSection (H0RealHolomorphicInverse.fromRealHolomorphic H) i k p hp
  have hc := congrArg (fun K : RealHolomorphicSection => coefficientAtR K.val i k p)
    (H0RealHolomorphicInverse.toRealHolomorphic_fromRealHolomorphic H)
  exact h.symm.trans hc

section Native
variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (pr : ℍ → Space) (hpr : MDifferentiable Ir Ir pr)
    (hg : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr z)
      (mfderiv Ir Ir pr z v) (mfderiv Ir Ir pr z w)=
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))
include hr hpos hbase hpr hg

theorem disk_columns (z : ℍ) (u : ℂ) (hu : ‖u‖<1) (i : Bool) (k : Kind)
    (hp : pr (fromDisk z u)∈(chart i k).source) :
    let L := chartDerivative (pr ∘ fromDisk z) u i k hp
    rho i k ⟨pr (fromDisk z u),hp⟩*‖L 1‖^2=WPDiskMeanValue.density u ∧
      ‖L 1‖^2=‖L Complex.I‖^2 ∧ (L 1).re*(L Complex.I).re+(L 1).im*(L Complex.I).im=0 ∧ L 1 ≠ 0 := by
  apply columns_of_metric _ _ _ (hpos i k _) (disk_density_positive u hu)
  exact actual_chart_metric C rho hr g0 hbase (pr ∘ fromDisk z) u i k hp _
    (fun v w => disk_real_metric g0 pr hpr hg z u v w hu)

theorem disk_full_reconstruction (H : RealHolomorphicSection) (z : ℍ) (u : ℂ)
    (hu : ‖u‖<1) (v w : ℂ) :
    H.val (pr (fromDisk z u)) (mfderiv Ir Ir (pr ∘ fromDisk z) u v)
      (mfderiv Ir Ir (pr ∘ fromDisk z) u w)=(diskRecovered H.val pr z u*v*w).re := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr (fromDisk z u))
  have hc := disk_columns C rho hr hpos g0 hbase pr hpr hg z u hu i k hp
  exact realPull_full H.val H.property.1 H.property.2.1 _ u i k hp hc.2.1 hc.2.2.1 v w

theorem disk_norm_native (H : RealHolomorphicSection) (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    ‖WPDiskMeanValue.coefficient (diskRecovered H.val pr z) u‖=
      ‖BeltramiEnergy.selected C (WPDiskHarmonicPullback.localBeltrami
        (H0RealHolomorphicInverse.fromRealHolomorphic H) rho) (pr (fromDisk z u))‖ := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr (fromDisk z u))
  have hc := disk_columns C rho hr hpos g0 hbase pr hpr hg z u hu i k hp
  have hs := WPDiskHarmonicPullback.selected_norm_in_chart
    (H0RealHolomorphicInverse.fromRealHolomorphic H) C rho hr hpos i k _ hp
  rw [inverse_coefficient H i k _ hp] at hs
  rw [hs,WPDiskHarmonicPullback.coefficient_eq_div]
  unfold diskRecovered
  rw [realPull_in_chart H.val H.property.1 H.property.2.1 _ u i k hp]
  exact normalized_norm _ _ _ _ _ (hpos i k _) (disk_density_positive u hu) hc.2.1 hc.2.2.1 hc.1
end Native

end Bolza.WPDiskRealHarmonicPullback

run_cmd do
  for n in [
      ``Bolza.WPDiskRealHarmonicPullback.alpha,
      ``Bolza.WPDiskRealHarmonicPullback.beta,
      ``Bolza.WPDiskRealHarmonicPullback.recover,
      ``Bolza.WPDiskRealHarmonicPullback.alpha_beta,
      ``Bolza.WPDiskRealHarmonicPullback.beta_zero,
      ``Bolza.WPDiskRealHarmonicPullback.alpha_zero,
      ``Bolza.WPDiskRealHarmonicPullback.wirtinger_product,
      ``Bolza.WPDiskRealHarmonicPullback.branches,
      ``Bolza.WPDiskRealHarmonicPullback.recover_positive,
      ``Bolza.WPDiskRealHarmonicPullback.recover_negative,
      ``Bolza.WPDiskRealHarmonicPullback.recover_norm,
      ``Bolza.WPDiskRealHarmonicPullback.linear_formula,
      ``Bolza.WPDiskRealHarmonicPullback.linear_positive,
      ``Bolza.WPDiskRealHarmonicPullback.linear_negative,
      ``Bolza.WPDiskRealHarmonicPullback.full_reconstruction,
      ``Bolza.WPDiskRealHarmonicPullback.inner_components,
      ``Bolza.WPDiskRealHarmonicPullback.columns_of_metric,
      ``Bolza.WPDiskRealHarmonicPullback.normalized_norm,
      ``Bolza.WPDiskRealHarmonicPullback.realPullCoefficient,
      ``Bolza.WPDiskRealHarmonicPullback.chartDerivative,
      ``Bolza.WPDiskRealHarmonicPullback.chartDerivative_apply,
      ``Bolza.WPDiskRealHarmonicPullback.chartDerivative_fderiv,
      ``Bolza.WPDiskRealHarmonicPullback.realPull_in_chart,
      ``Bolza.WPDiskRealHarmonicPullback.actual_chart_metric,
      ``Bolza.WPDiskRealHarmonicPullback.realPull_full,
      ``Bolza.WPDiskRealHarmonicPullback.disk_real_metric,
      ``Bolza.WPDiskRealHarmonicPullback.disk_density_positive,
      ``Bolza.WPDiskRealHarmonicPullback.diskRecovered,
      ``Bolza.WPDiskRealHarmonicPullback.inverse_coefficient,
      ``Bolza.WPDiskRealHarmonicPullback.disk_columns,
      ``Bolza.WPDiskRealHarmonicPullback.disk_full_reconstruction,
      ``Bolza.WPDiskRealHarmonicPullback.disk_norm_native] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPDiskRealHarmonicPullback.alpha
#print axioms Bolza.WPDiskRealHarmonicPullback.alpha
#print Bolza.WPDiskRealHarmonicPullback.beta
#print axioms Bolza.WPDiskRealHarmonicPullback.beta
#print Bolza.WPDiskRealHarmonicPullback.recover
#print axioms Bolza.WPDiskRealHarmonicPullback.recover
#print Bolza.WPDiskRealHarmonicPullback.alpha_beta
#print axioms Bolza.WPDiskRealHarmonicPullback.alpha_beta
#print Bolza.WPDiskRealHarmonicPullback.beta_zero
#print axioms Bolza.WPDiskRealHarmonicPullback.beta_zero
#print Bolza.WPDiskRealHarmonicPullback.alpha_zero
#print axioms Bolza.WPDiskRealHarmonicPullback.alpha_zero
#print Bolza.WPDiskRealHarmonicPullback.wirtinger_product
#print axioms Bolza.WPDiskRealHarmonicPullback.wirtinger_product
#print Bolza.WPDiskRealHarmonicPullback.branches
#print axioms Bolza.WPDiskRealHarmonicPullback.branches
#print Bolza.WPDiskRealHarmonicPullback.recover_positive
#print axioms Bolza.WPDiskRealHarmonicPullback.recover_positive
#print Bolza.WPDiskRealHarmonicPullback.recover_negative
#print axioms Bolza.WPDiskRealHarmonicPullback.recover_negative
#print Bolza.WPDiskRealHarmonicPullback.recover_norm
#print axioms Bolza.WPDiskRealHarmonicPullback.recover_norm
#print Bolza.WPDiskRealHarmonicPullback.linear_formula
#print axioms Bolza.WPDiskRealHarmonicPullback.linear_formula
#print Bolza.WPDiskRealHarmonicPullback.linear_positive
#print axioms Bolza.WPDiskRealHarmonicPullback.linear_positive
#print Bolza.WPDiskRealHarmonicPullback.linear_negative
#print axioms Bolza.WPDiskRealHarmonicPullback.linear_negative
#print Bolza.WPDiskRealHarmonicPullback.full_reconstruction
#print axioms Bolza.WPDiskRealHarmonicPullback.full_reconstruction
#print Bolza.WPDiskRealHarmonicPullback.inner_components
#print axioms Bolza.WPDiskRealHarmonicPullback.inner_components
#print Bolza.WPDiskRealHarmonicPullback.columns_of_metric
#print axioms Bolza.WPDiskRealHarmonicPullback.columns_of_metric
#print Bolza.WPDiskRealHarmonicPullback.normalized_norm
#print axioms Bolza.WPDiskRealHarmonicPullback.normalized_norm
#print Bolza.WPDiskRealHarmonicPullback.realPullCoefficient
#print axioms Bolza.WPDiskRealHarmonicPullback.realPullCoefficient
#print Bolza.WPDiskRealHarmonicPullback.chartDerivative
#print axioms Bolza.WPDiskRealHarmonicPullback.chartDerivative
#print Bolza.WPDiskRealHarmonicPullback.chartDerivative_apply
#print axioms Bolza.WPDiskRealHarmonicPullback.chartDerivative_apply
#print Bolza.WPDiskRealHarmonicPullback.chartDerivative_fderiv
#print axioms Bolza.WPDiskRealHarmonicPullback.chartDerivative_fderiv
#print Bolza.WPDiskRealHarmonicPullback.realPull_in_chart
#print axioms Bolza.WPDiskRealHarmonicPullback.realPull_in_chart
#print Bolza.WPDiskRealHarmonicPullback.actual_chart_metric
#print axioms Bolza.WPDiskRealHarmonicPullback.actual_chart_metric
#print Bolza.WPDiskRealHarmonicPullback.realPull_full
#print axioms Bolza.WPDiskRealHarmonicPullback.realPull_full
#print Bolza.WPDiskRealHarmonicPullback.disk_real_metric
#print axioms Bolza.WPDiskRealHarmonicPullback.disk_real_metric
#print Bolza.WPDiskRealHarmonicPullback.disk_density_positive
#print axioms Bolza.WPDiskRealHarmonicPullback.disk_density_positive
#print Bolza.WPDiskRealHarmonicPullback.diskRecovered
#print axioms Bolza.WPDiskRealHarmonicPullback.diskRecovered
#print Bolza.WPDiskRealHarmonicPullback.inverse_coefficient
#print axioms Bolza.WPDiskRealHarmonicPullback.inverse_coefficient
#print Bolza.WPDiskRealHarmonicPullback.disk_columns
#print axioms Bolza.WPDiskRealHarmonicPullback.disk_columns
#print Bolza.WPDiskRealHarmonicPullback.disk_full_reconstruction
#print axioms Bolza.WPDiskRealHarmonicPullback.disk_full_reconstruction
#print Bolza.WPDiskRealHarmonicPullback.disk_norm_native
#print axioms Bolza.WPDiskRealHarmonicPullback.disk_norm_native
