/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEllipseCenterError

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexResidualDensity
open Set Complex MeasureTheory
open scoped ContDiff
open ThinPartFermi (Plane)
open ThinPartComplexVertex (safe height data ofReal project)
local notation "CP" => ℂ × ℂ
local notation "CV" => Fin 3 → ℂ
local notation "CW" => CV × CV
local notation "T" => ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain

def radius (p : CP) : ℂ := p.1/cos p.2
/-- Inverse round metric coefficient, not a metric length factor. -/
def conf (p : CP) : ℂ := (1+(project p).1^2+(project p).2^2)^2/4
/-- Literal source area factor before multiplication by radius*conf. -/
def core (p : CP) : ℂ := 1/((1+radius p^2)*height p*cos p.2)
def areaJacobian (p : CP) : ℂ := radius p*conf p*core p

/-- The source density input P is rho²*R,where R=r/(height+1) on the real rectangle. -/
def mass (P : CP → ℂ) (p : CP) : ℂ := P p*(height p+1)*conf p*core p

/-- Literal vertex residual with its selected-root pole already cancelled.
P remains the independent, as yet unidentified density factor. -/
def residual (P : CP → ℂ) (sigma : ℂ) (F : CW → ℂ) (p : CP) : ℂ :=
  (-height p/(height p+1)*ThinPartComplexResidual.flatExtension F p+
    sigma*P p*F (data p))^2*(height p+1)*conf p*core p/P p

theorem height_analytic (p : CP) (hp : p∈safe) : AnalyticAt ℂ height p := by
  have hs : ContDiffAt ℂ ω (fun q : CP => q.1) p := contDiff_fst.contDiffAt
  have ht : ContDiffAt ℂ ω (fun q : CP => tan q.2) p :=
    (Complex.contDiffAt_tan.mpr hp.1).comp p contDiff_snd.contDiffAt
  exact ((ThinPartComplexVertex.root_analytic _ (ThinPartComplexVertex.safe_slit p hp).1).contDiffAt.comp p
    (((contDiffAt_const (c:=(1 : ℂ))).add (hs.pow 2)).add ((hs.mul ht).pow 2))).analyticAt

theorem radius_analytic (p : CP) (hp : p∈safe) : AnalyticAt ℂ radius p := by
  have hs : ContDiffAt ℂ ω (fun q : CP => q.1) p := contDiff_fst.contDiffAt
  have ht : ContDiffAt ℂ ω (fun q : CP => cos q.2) p := Complex.contDiff_cos.contDiffAt.comp p contDiff_snd.contDiffAt
  exact (hs.mul (ht.inv hp.1)).analyticAt

theorem conf_analytic (p : CP) (hp : p∈safe) : AnalyticAt ℂ conf p := by
  have h := (ThinPartComplexVertex.project_analytic p hp).contDiffAt (n:=ω)
  exact (((((contDiffAt_const (c:=(1 : ℂ))).add (h.fst.pow 2)).add (h.snd.pow 2)).pow 2).div_const 4).analyticAt

theorem height_radius (p : CP) (hp : p∈safe) : height p^2=1+radius p^2 := by
  rw [ThinPartComplexVertex.height_sq p hp,ThinPartComplexVertex.radicand_polar p hp.1];rfl

theorem conf_height (p : CP) (hp : p∈safe) : conf p=height p^2/(height p+1)^2 := by
  rw [conf,ThinPartComplexVertex.project_denominator p hp]
  field_simp;ring

theorem conf_round (p : CP) (hp : p∈safe) : conf p*ThinPartComplexVertex.round p=1 := by
  unfold conf ThinPartComplexVertex.round
  field_simp [ThinPartComplexVertex.round_denominator_ne p hp]

theorem core_analytic (p : CP) (hp : p∈safe) : AnalyticAt ℂ core p := by
  have hn : 1+radius p^2≠0 := by
    rw [←height_radius p hp];exact pow_ne_zero _ (ThinPartComplexVertex.denominators p hp).1
  have hd := ((((analyticAt_const (v:=(1 : ℂ))).add ((radius_analytic p hp).pow 2)).mul
    (height_analytic p hp)).mul (Complex.analyticAt_cos.comp (analyticAt_snd : AnalyticAt ℂ (fun q : CP => q.2) p)))
  exact analyticAt_const.div hd (mul_ne_zero (mul_ne_zero hn
    (ThinPartComplexVertex.denominators p hp).1) hp.1)

theorem mass_analytic (P : CP → ℂ) (p : CP) (hp : p∈safe) (hP : AnalyticAt ℂ P p) :
    AnalyticAt ℂ (mass P) p :=
  (((hP.mul ((height_analytic p hp).add analyticAt_const)).mul
    (conf_analytic p hp)).mul (core_analytic p hp))

theorem residual_analytic (P : CP → ℂ) (sigma : ℂ) (F : CW → ℂ) (p : CP)
    (hp : p∈safe) (hP : AnalyticAt ℂ P p) (hn : P p≠0)
    (hF : AnalyticAt ℂ F (data p)) : AnalyticAt ℂ (residual P sigma F) p := by
  have hH := height_analytic p hp
  have hterm := (((hH.neg.div (hH.add analyticAt_const)
    (ThinPartComplexVertex.denominators p hp).2.1).mul
    (ThinPartComplexResidual.flat_analytic F p hp hF)).add
    (((analyticAt_const (v:=sigma)).mul hP).mul
      (hF.comp (ThinPartComplexVertex.data_analytic p hp))))
  exact (((((hterm.pow 2).mul (hH.add analyticAt_const)).mul
    (conf_analytic p hp)).mul (core_analytic p hp)).div hP hn)

/-- Exact source qL=Q_Z*L form off the selected pole; the continued expression
is defined and analytic at the pole as well. -/
theorem source_formula (P : CP → ℂ) (sigma : ℂ) (F : CW → ℂ) (p : CP)
    (hp : p∈safe) (hs : p.1≠0) (hF : ContDiffAt ℂ 2 F (data p)) :
    residual P sigma F p=
      (((data p).2 2*ThinPartComplexResidual.sourceOperator F (data p))*
        height p/(height p+1)/conf p+sigma*P p*F (data p))^2*
        (height p+1)*conf p*core p/P p := by
  have hflat := ThinPartComplexResidual.flat_source F p hp hs hF
  have hc : conf p≠0 := by
    intro he;have hh := conf_round p hp;rw [he,zero_mul] at hh;norm_num at hh
  unfold residual
  rw [hflat]
  congr 1
  have hw : ThinPartComplexVertex.round p=1/conf p := by
    apply (eq_div_iff hc).mpr
    simpa only [mul_comm] using conf_round p hp
  rw [hw]
  ring

/-- The source vertex scaling is exactly the original density-weighted residual,
with the positive planar Laplacian sign retained. -/
theorem vertex_algebra (H r C J P q L f sigma : ℂ)
    (hH : H≠0) (hD : H+1≠0) (hr : r≠0) (hq : q≠0)
    (hP : P=q*r/(H+1)) :
    (-H/(H+1)*((r/H)*L)+sigma*P*f)^2*(H+1)*C*J/P=
      (r*C*J)*(q*(L/q-sigma*f)^2) := by
  rw [hP]
  field_simp;ring

theorem areaJacobian_ofReal (p : Plane) (hp : p∈ThinPartGnomonicChamber.rectangle) :
    areaJacobian (ofReal p)=(ThinPartGnomonicJacobian.jacobian p : ℂ) := by
  have hs := height_radius (ofReal p) (ThinPartComplexVertex.ofReal_safe p
    (ThinPartGnomonicJacobian.cos_pos p hp).ne')
  have hc := conf_height (ofReal p) (ThinPartComplexVertex.ofReal_safe p
    (ThinPartGnomonicJacobian.cos_pos p hp).ne')
  unfold areaJacobian core
  rw [hc,←hs,ThinPartComplexVertex.height_ofReal]
  simp only [radius,ThinPartComplexVertex.ofReal,←Complex.ofReal_cos]
  have hcos : (Real.cos p.2 : ℂ)≠0 := by exact_mod_cast (ThinPartGnomonicJacobian.cos_pos p hp).ne'
  have hH : (ThinPartGnomonicJacobian.H (ThinPartGnomonicJacobian.polarPlane p) : ℂ)≠0 := by
    exact_mod_cast (ThinPartGnomonicJacobian.H_pos _).ne'
  have hD : (ThinPartGnomonicJacobian.H (ThinPartGnomonicJacobian.polarPlane p) : ℂ)+1≠0 := by
    exact_mod_cast (ne_of_gt (by linarith [ThinPartGnomonicJacobian.H_pos (ThinPartGnomonicJacobian.polarPlane p)]) :
      ThinPartGnomonicJacobian.H (ThinPartGnomonicJacobian.polarPlane p)+1≠0)
  unfold ThinPartGnomonicJacobian.jacobian
  push_cast
  field_simp

theorem finite_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3)
    (P : CP → ℂ) (sigma : ℂ) (p : CP) (hp : p∈safe)
    (hP : AnalyticAt ℂ P p) (hn : P p≠0) :
    AnalyticAt ℂ (residual P sigma (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) p :=
  residual_analytic P sigma _ p hp hP hn
    (ThinPartComplexResidual.finiteTrial_smooth s coef a b c d i j k).contDiffAt.analyticAt


/-- The actual real finite trial in the original stereographic coordinates. -/
def realTrial {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) : Plane → ℝ :=
  ThinPartCertificateFactors.evaluate (fun P Q => ∑ l∈s,coef l*
    (P k^(2*a l+1)*(P i^2*P j^2)^(b l)*Q k^(c l : ℕ)*(Q i*Q j)^(d l : ℕ)))

theorem finite_value_matching {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : Plane)
    (hp : p∈ThinPartGnomonicChamber.rectangle) :
    ThinPartComplexResidual.finiteTrial s (fun l => (coef l : ℂ)) a b c d i j k (data (ofReal p))=
      (realTrial s coef a b c d i j k (ThinPartGnomonicJacobian.point p) : ℂ) := by
  unfold ThinPartComplexResidual.finiteTrial realTrial ThinPartCertificateFactors.evaluate
  rw [ThinPartComplexVertex.data_ofReal,ThinPartCertificateFactors.sphere_point p hp,
    ThinPartCertificateFactors.roots_point p hp]
  simp only [ThinPartVertexParameter.codeData]
  push_cast;rfl

theorem selected_root_matching (p : Plane) (hp : p∈ThinPartGnomonicChamber.rectangle) :
    (ThinPartCertificateFactors.roots (ThinPartGnomonicJacobian.point p) 2 : ℂ)=
      radius (ofReal p)/height (ofReal p) := by
  rw [ThinPartCertificateFactors.roots_point p hp,ThinPartComplexVertex.height_ofReal]
  simp [radius,ThinPartComplexVertex.ofReal,ThinPartCertificateFactors.codeRoots,←Complex.ofReal_cos]

/-- Exact match to the actual planar density-weighted residual on the real chamber.
The sole density identification P=q*r/(height+1) remains explicit. -/
theorem finite_real_matching {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3)
    (P : CP → ℂ) (q : Plane → ℝ) (sigma : ℝ) (p : Plane)
    (hp : p∈ThinPartGnomonicChamber.rectangle)
    (hq : q (ThinPartGnomonicJacobian.point p)≠0)
    (hP : P (ofReal p)=(q (ThinPartGnomonicJacobian.point p) : ℂ)*radius (ofReal p)/(height (ofReal p)+1)) :
    residual P sigma (ThinPartComplexResidual.finiteTrial s (fun l => (coef l : ℂ)) a b c d i j k) (ofReal p)=
      (ThinPartGnomonicJacobian.jacobian p*(q (ThinPartGnomonicJacobian.point p)*
        (ThinPartConformalLaplacian.flatLaplacian (realTrial s coef a b c d i j k)
          (ThinPartGnomonicJacobian.point p)/q (ThinPartGnomonicJacobian.point p)-
            sigma*realTrial s coef a b c d i j k (ThinPartGnomonicJacobian.point p))^2) : ℂ) := by
  have hc := (ThinPartGnomonicJacobian.cos_pos p hp).ne'
  have hsafe := ThinPartComplexVertex.ofReal_safe p hc
  have hden := ThinPartComplexVertex.denominators (ofReal p) hsafe
  have hr : radius (ofReal p)≠0 := by
    apply div_ne_zero
    · change (p.1 : ℂ)≠0
      exact_mod_cast hp.1.1.ne'
    · simpa only [ThinPartComplexVertex.ofReal,←Complex.ofReal_cos] using
        (show (Real.cos p.2 : ℂ)≠0 by exact_mod_cast hc)
  have hq' : (q (ThinPartGnomonicJacobian.point p) : ℂ)≠0 := by exact_mod_cast hq
  have hflat := ThinPartComplexResidual.finite_rectangle_matching s coef a b c d i j k p hp
  dsimp only at hflat
  change _=(ThinPartCertificateFactors.roots (ThinPartGnomonicJacobian.point p) 2*
    ThinPartConformalLaplacian.flatLaplacian (realTrial s coef a b c d i j k)
      (ThinPartGnomonicJacobian.point p) : ℂ) at hflat
  rw [selected_root_matching p hp] at hflat
  unfold residual
  rw [hflat,finite_value_matching s coef a b c d i j k p hp]
  rw [vertex_algebra _ _ _ _ _ _ _ _ _ hden.1 hden.2.1 hr hq' hP]
  change areaJacobian (ofReal p)*_= _
  rw [areaJacobian_ofReal p hp]

theorem mass_real_matching (P : CP → ℂ) (q : Plane → ℝ) (p : Plane)
    (hp : p∈ThinPartGnomonicChamber.rectangle)
    (hP : P (ofReal p)=(q (ThinPartGnomonicJacobian.point p) : ℂ)*radius (ofReal p)/(height (ofReal p)+1)) :
    mass P (ofReal p)=(ThinPartGnomonicJacobian.jacobian p*q (ThinPartGnomonicJacobian.point p) : ℂ) := by
  have hD := (ThinPartComplexVertex.denominators (ofReal p)
    (ThinPartComplexVertex.ofReal_safe p (ThinPartGnomonicJacobian.cos_pos p hp).ne')).2.1
  have he : mass P (ofReal p)=areaJacobian (ofReal p)*(q (ThinPartGnomonicJacobian.point p) : ℂ) := by
    unfold mass areaJacobian
    rw [hP]
    field_simp [hD]
  rw [he,areaJacobian_ofReal p hp]

/-- Actual planar Bochner substitution identifies the entire residual integral.
No supplied Jacobian, trial regularity or Laplacian law occurs. -/
theorem finite_residual_integral {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3)
    (P : CP → ℂ) (q : Plane → ℝ) (sigma : ℝ)
    (hq : ∀ p∈ThinPartGnomonicChamber.rectangle,q (ThinPartGnomonicJacobian.point p)≠0)
    (hP : ∀ p∈ThinPartGnomonicChamber.rectangle,
      P (ofReal p)=(q (ThinPartGnomonicJacobian.point p) : ℂ)*radius (ofReal p)/(height (ofReal p)+1)) :
    (∫ z in T,q z*(ThinPartConformalLaplacian.flatLaplacian (realTrial s coef a b c d i j k) z/q z-
      sigma*realTrial s coef a b c d i j k z)^2)=
    ∫ p in ThinPartGnomonicChamber.rectangle,
      (residual P sigma (ThinPartComplexResidual.finiteTrial s (fun l => (coef l : ℂ)) a b c d i j k)
        (ofReal p)).re := by
  rw [ThinPartGnomonicJacobian.coordinate_integral]
  apply setIntegral_congr_fun ThinPartGnomonicJacobian.rectangle_open.measurableSet
  intro p hp
  simpa only [←Complex.ofReal_mul,←Complex.ofReal_div,←Complex.ofReal_sub,←Complex.ofReal_pow,Complex.ofReal_re] using
    (congrArg Complex.re (finite_real_matching s coef a b c d i j k P q sigma p hp
    (hq p hp) (hP p hp))).symm

theorem finite_residual_on {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3)
    (P : CP → ℂ) (sigma : ℂ) (D : Set CP) (hD : D⊆safe)
    (hP : AnalyticOnNhd ℂ P D) (hn : ∀ p∈D,P p≠0) :
    AnalyticOnNhd ℂ (residual P sigma (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) D :=
  fun p hp => finite_residual_analytic s coef a b c d i j k P sigma p (hD hp) (hP p hp) (hn p hp)

/-- The same continued residual, with explicit density-domain and true frontier
norm inputs, enters the exact integrable endpoint correction. -/
theorem finite_residual_correction {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (u v : ι → ℕ) (e f : ι → Fin 2) (i j k : Fin 3)
    (P : CP → ℂ) (sigma : ℂ) (a b c d rho t M : ℝ)
    (hab : a<b) (hcd : c<d) (hr : 1<rho)
    (hD : ((Complex.ofReal '' Icc a b) ×ˢ ThinPartEllipseDomain.ellipse c d rho)⊆safe)
    (hP : AnalyticOnNhd ℂ P ((Complex.ofReal '' Icc a b) ×ˢ ThinPartEllipseDomain.ellipse c d rho))
    (hn : ∀ p∈((Complex.ofReal '' Icc a b) ×ˢ ThinPartEllipseDomain.ellipse c d rho),P p≠0)
    (hM : ∀ x∈Icc a b,∀ z∈frontier (ThinPartEllipseDomain.ellipse c d rho),
      ‖residual P sigma (ThinPartComplexResidual.finiteTrial s coef u v e f i j k) (x,z)‖≤M)
    (hdt : |t-d|≤ThinPartEllipseEndpoint.margin c d rho) :
    let F := residual P sigma (ThinPartComplexResidual.finiteTrial s coef u v e f i j k)
    ‖(∫ x in a..b,∫ y in c..t,F (x,y))-(∫ x in a..b,∫ y in c..d,F (x,y))‖
      ≤|t-d| *(b-a)*M := by
  dsimp only
  exact ThinPartEllipseCorrection.rectangle_difference_bound _ a b c d rho t M hab hcd hr
    (finite_residual_on s coef u v e f i j k P sigma _ hD hP hn) hM hdt

/-- A genuine branch-bearing trial has a nonzero finite continued residual at
its vanishing selected root, for an explicit model density P=1. -/
theorem vertex_model :
    let p := ofReal (0,0)
    let F := fun z : CW => z.1 2*z.2 2
    (data p).2 2=0 ∧ residual (fun _ => 1) 0 F p=2 ∧
      mass (fun _ => 1) p=1/2 ∧ AnalyticAt ℂ (residual (fun _ => 1) 0 F) p := by
  dsimp only
  have hc : Real.cos (0 : ℝ)≠0 := by norm_num
  have hp := ThinPartComplexVertex.ofReal_safe ((0,0) : Plane) hc
  have hC : ContDiff ℂ ω (fun z : CW => z.1 2*z.2 2) :=
    (ThinPartComplexResidual.Pproj 2).contDiff.mul (ThinPartComplexResidual.Qproj 2).contDiff
  have hR : ContDiff ℝ 2 (fun z : ThinPartCoordinateChambers.V × ThinPartCoordinateChambers.V => z.1 2*z.2 2) :=
    (ThinPartResidualPole.Pproj 2).contDiff.mul (ThinPartResidualPole.Qproj 2).contDiff
  have hflat := ThinPartComplexResidual.flat_cast _ _ ((0,0) : Plane) hR (hC.of_le (by simp))
    (by intro z;simp [ThinPartComplexResidual.castW_apply])
  have hv : ThinPartVertexParameter.flatExtension (fun z => z.1 2*z.2 2) (0,0)= -4 := by
    rw [ThinPartVertexParameter.flatExtension,ThinPartVertexParameter.cleared,
      ThinPartVertexParameter.vertex_data,ThinPartResidualPole.product_regularized]
    norm_num [ThinPartGnomonicJacobian.projectPlane,ThinPartGnomonicJacobian.polarPlane,
      ThinPartGnomonicJacobian.H,ThinPartStereographicDerivatives.roundCoefficient,
      ThinPartStereographicDerivatives.reciprocal,ThinPartStereographicDerivatives.denominator]
  have hf : ThinPartComplexResidual.flatExtension (fun z : CW => z.1 2*z.2 2) (ofReal (0,0))= -4 := by
    simpa [hv] using hflat
  refine ⟨(ThinPartComplexVertex.vertex_analytic 0 hc).2,?_,?_,
    residual_analytic _ _ _ _ hp analyticAt_const (by norm_num) hC.contDiffAt.analyticAt⟩
  · rw [residual,hf]
    norm_num [height,ThinPartComplexVertex.radicand,ThinPartComplexVertex.root,
      ThinPartComplexVertex.ofReal,conf,project,core,radius]
  · norm_num [mass,height,ThinPartComplexVertex.radicand,ThinPartComplexVertex.root,
      ThinPartComplexVertex.ofReal,conf,project,core,radius]


/-- Actual positive metric density preserves the physical residual-square sign. -/
theorem finite_residual_nonnegative {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3)
    (P : CP → ℂ) (q : Plane → ℝ) (sigma : ℝ) (p : Plane)
    (hp : p∈ThinPartGnomonicChamber.rectangle)
    (hq : 0<q (ThinPartGnomonicJacobian.point p))
    (hP : P (ofReal p)=(q (ThinPartGnomonicJacobian.point p) : ℂ)*radius (ofReal p)/(height (ofReal p)+1)) :
    0≤(residual P sigma (ThinPartComplexResidual.finiteTrial s (fun l => (coef l : ℂ)) a b c d i j k) (ofReal p)).re := by
  rw [finite_real_matching s coef a b c d i j k P q sigma p hp hq.ne' hP]
  simpa only [←ofReal_mul,←ofReal_div,←ofReal_sub,←ofReal_pow,ofReal_re] using
    mul_nonneg (ThinPartGnomonicJacobian.jacobian_pos p hp).le (mul_nonneg hq.le (sq_nonneg _))

/-- The corresponding actual mass integral uses the same density and trial. -/
theorem finite_mass_integral {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3)
    (P : CP → ℂ) (q : Plane → ℝ)
    (hP : ∀ p∈ThinPartGnomonicChamber.rectangle,
      P (ofReal p)=(q (ThinPartGnomonicJacobian.point p) : ℂ)*radius (ofReal p)/(height (ofReal p)+1)) :
    (∫ z in T,q z*(realTrial s coef a b c d i j k z)^2)=
    ∫ p in ThinPartGnomonicChamber.rectangle,
      (mass P (ofReal p)*(ThinPartComplexResidual.finiteTrial s (fun l => (coef l : ℂ)) a b c d i j k
        (data (ofReal p)))^2).re := by
  rw [ThinPartGnomonicJacobian.coordinate_integral]
  apply setIntegral_congr_fun ThinPartGnomonicJacobian.rectangle_open.measurableSet
  intro p hp
  dsimp only
  rw [mass_real_matching P q p hp (hP p hp),finite_value_matching s coef a b c d i j k p hp]
  simp only [←ofReal_mul,←ofReal_pow,ofReal_re]
  ring

end Bolza.ThinPartVertexResidualDensity
