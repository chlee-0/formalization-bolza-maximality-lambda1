/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEllipseDomain

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartComplexResidual
open Set Topology Filter Complex
open scoped ContDiff
open ThinPartCoordinateChambers (V)
local notation "W" => V × V
local notation "CV" => Fin 3 → ℂ
local notation "CW" => CV × CV
local notation "CP" => ℂ × ℂ

/-- The actual coordinatewise real inclusion, as a continuous real-linear map. -/
def castV : V →L[ℝ] CV := ContinuousLinearMap.pi
  (fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))
def castW : W →L[ℝ] CW :=
  (castV.comp (ContinuousLinearMap.fst ℝ V V)).prod
    (castV.comp (ContinuousLinearMap.snd ℝ V V))
def Pdir (i : Fin 3) : CW := castW (ThinPartResidualPole.Pdir i)
def Qdir (i : Fin 3) : CW := castW (ThinPartResidualPole.Qdir i)
def Pproj (i : Fin 3) : CW →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i : CV →L[ℂ] ℂ).comp (ContinuousLinearMap.fst ℂ CV CV)
def Qproj (i : Fin 3) : CW →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i : CV →L[ℂ] ℂ).comp (ContinuousLinearMap.snd ℂ CV CV)

theorem castW_apply (z : W) : castW z=((fun i => (z.1 i : ℂ)),(fun i => (z.2 i : ℂ))) := rfl

/-- Uniqueness of the two real derivatives gives actual complex/real first
partial compatibility along the real inclusion. -/
theorem first_cast (FR : W → ℝ) (FC : CW → ℂ) (x u : W)
    (hR : DifferentiableAt ℝ FR x) (hC : DifferentiableAt ℂ FC (castW x))
    (he : ∀ y : W,FC (castW y)=(FR y : ℂ)) :
    fderiv ℂ FC (castW x) (castW u)=(fderiv ℝ FR x u : ℂ) := by
  have h1 := (hC.hasFDerivAt.restrictScalars ℝ).comp x castW.hasFDerivAt
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp x hR.hasFDerivAt
  have hf : FC ∘ castW=Complex.ofRealCLM ∘ FR := funext he
  rw [hf] at h1
  have hh := h1.unique h2
  have hv := congrArg (fun f : W →L[ℝ] ℂ => f u) hh
  simpa using hv

/-- Ordered Hessian entries match without assuming symmetry or a supplied
second-derivative correctness law. -/
theorem second_cast (FR : W → ℝ) (FC : CW → ℂ) (x u v : W)
    (hR : ContDiff ℝ 2 FR) (hC : ContDiff ℂ 2 FC)
    (he : ∀ y : W,FC (castW y)=(FR y : ℂ)) :
    fderiv ℂ (fderiv ℂ FC) (castW x) (castW u) (castW v)=
      (fderiv ℝ (fderiv ℝ FR) x u v : ℂ) := by
  have hdR : Differentiable ℝ (fderiv ℝ FR) :=
    (hR.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)
  have hdC : Differentiable ℂ (fderiv ℂ FC) :=
    (hC.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)
  have hr : DifferentiableAt ℝ (fun y => fderiv ℝ FR y v) x :=
    (hdR x).clm_apply (differentiableAt_const v)
  have hc : DifferentiableAt ℂ (fun y => fderiv ℂ FC y (castW v)) (castW x) :=
    (hdC _).clm_apply (differentiableAt_const (castW v))
  have hh := first_cast (fun y => fderiv ℝ FR y v)
    (fun y => fderiv ℂ FC y (castW v)) x u hr hc
    (fun y => first_cast FR FC y v (hR.differentiable (by norm_num) y)
      (hC.differentiable (by norm_num) _) he)
  rw [fderiv_clm_apply (hdC _) (differentiableAt_const _),
    fderiv_clm_apply (hdR _) (differentiableAt_const _)] at hh
  simpa using hh

def single (k i : Fin 3) (z : CW) : ℂ := if i=k then 1 else z.2 k/z.2 i
/-- Q_k/(Q_i Q_j) for distinct i,j,after cancelling the selected factor. -/
def pair (k i j : Fin 3) (z : CW) : ℂ :=
  if i=k then 1/z.2 j else if j=k then 1/z.2 i else z.2 k/(z.2 i*z.2 j)

def regularized (k : Fin 3) (F : CW → ℂ) (z : CW) : ℂ :=
  ∑ i,(z.2 k*z.2 i^2*fderiv ℂ (fderiv ℂ F) z (Pdir i) (Pdir i)-
    z.2 k*z.1 i*z.2 i*(fderiv ℂ (fderiv ℂ F) z (Pdir i) (Qdir i)+
      fderiv ℂ (fderiv ℂ F) z (Qdir i) (Pdir i))+
    z.2 k*z.1 i^2*fderiv ℂ (fderiv ℂ F) z (Qdir i) (Qdir i)+
    (z.1 i^2*single k i z-z.2 k*z.2 i)*fderiv ℂ F z (Qdir i)-
    2*z.2 k*z.1 i*fderiv ℂ F z (Pdir i)-
    ∑ j,if i≠j then z.1 i*z.1 j*(
      z.2 k*fderiv ℂ (fderiv ℂ F) z (Pdir i) (Pdir j)-
      z.1 j*single k j z*fderiv ℂ (fderiv ℂ F) z (Pdir i) (Qdir j)-
      z.1 i*single k i z*fderiv ℂ (fderiv ℂ F) z (Qdir i) (Pdir j)+
      z.1 i*z.1 j*pair k i j z*fderiv ℂ (fderiv ℂ F) z (Qdir i) (Qdir j)) else 0)

theorem single_contDiffAt (k i : Fin 3) (z : CW) (hQ : ∀ n,n≠k → z.2 n≠0) :
    ContDiffAt ℂ ω (single k i) z := by
  change ContDiffAt ℂ ω (fun y : CW => if i=k then (1 : ℂ) else y.2 k/y.2 i) z
  have hc (n : Fin 3) : ContDiffAt ℂ ω (fun y : CW => y.2 n) z :=
    (Qproj n).contDiff.contDiffAt
  by_cases hi : i=k
  · simp only [single,hi,ite_true]; exact contDiffAt_const
  · simp only [single,hi,ite_false,div_eq_mul_inv]
    exact (hc k).mul ((hc i).inv (hQ i hi))

theorem pair_contDiffAt (k i j : Fin 3) (z : CW) (hij : i≠j)
    (hQ : ∀ n,n≠k → z.2 n≠0) : ContDiffAt ℂ ω (pair k i j) z := by
  change ContDiffAt ℂ ω (fun y : CW => if i=k then 1/y.2 j else if j=k then 1/y.2 i else y.2 k/(y.2 i*y.2 j)) z
  have hc (n : Fin 3) : ContDiffAt ℂ ω (fun y : CW => y.2 n) z :=
    (Qproj n).contDiff.contDiffAt
  by_cases hi : i=k
  · subst i
    simp only [pair,ite_true,one_div]
    exact (hc j).inv (hQ j (Ne.symm hij))
  · by_cases hj : j=k
    · subst j
      simp only [pair,hi,ite_false,ite_true,one_div]
      exact (hc i).inv (hQ i hi)
    · simp only [pair,hi,hj,ite_false,div_eq_mul_inv]
      exact (hc k).mul (((hc i).mul (hc j)).inv (mul_ne_zero (hQ i hi) (hQ j hj)))

/-- Independent holomorphic trial formulas have a holomorphic cleared source expression at
Q_k=0. Nonvanishing is required only for the other two Q coordinates. -/
theorem regularized_contDiffAt (k : Fin 3) (F : CW → ℂ) (z : CW)
    (hF : ContDiffAt ℂ ω F z) (hQ : ∀ n,n≠k → z.2 n≠0) :
    ContDiffAt ℂ ω (regularized k F) z := by
  have hD : ContDiffAt ℂ ω (fderiv ℂ F) z := hF.fderiv_right (by simp)
  have hH : ContDiffAt ℂ ω (fderiv ℂ (fderiv ℂ F)) z := hD.fderiv_right (by simp)
  have hP (i : Fin 3) : ContDiffAt ℂ ω (fun y : CW => y.1 i) z := (Pproj i).contDiff.contDiffAt
  have hR (i : Fin 3) : ContDiffAt ℂ ω (fun y : CW => y.2 i) z := (Qproj i).contDiff.contDiffAt
  have hd (u : CW) : ContDiffAt ℂ ω (fun y => fderiv ℂ F y u) z :=
    hD.clm_apply contDiffAt_const
  have hh (u v : CW) : ContDiffAt ℂ ω (fun y => fderiv ℂ (fderiv ℂ F) y u v) z :=
    (hH.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  unfold regularized
  apply ContDiffAt.sum
  intro i hi
  have hA := (((hR k).mul ((hR i).pow 2)).mul (hh (Pdir i) (Pdir i))).sub
    ((((hR k).mul (hP i)).mul (hR i)).mul ((hh (Pdir i) (Qdir i)).add (hh (Qdir i) (Pdir i))))
  have hB := hA.add (((hR k).mul ((hP i).pow 2)).mul (hh (Qdir i) (Qdir i)))
  have hC := hB.add (((((hP i).pow 2).mul (single_contDiffAt k i z hQ)).sub
    ((hR k).mul (hR i))).mul (hd (Qdir i)))
  have hE := hC.sub (((((contDiffAt_const (c:=(2 : ℂ))).mul (hR k)).mul (hP i))).mul (hd (Pdir i)))
  apply hE.sub
  apply ContDiffAt.sum
  intro j hj
  by_cases hij : i≠j
  · simp only [if_pos hij]
    exact ((hP i).mul (hP j)).mul
      (((((hR k).mul (hh (Pdir i) (Pdir j))).sub
        (((hP j).mul (single_contDiffAt k j z hQ)).mul (hh (Pdir i) (Qdir j)))).sub
        (((hP i).mul (single_contDiffAt k i z hQ)).mul (hh (Qdir i) (Pdir j)))).add
        ((((hP i).mul (hP j)).mul (pair_contDiffAt k i j z hij hQ)).mul (hh (Qdir i) (Qdir j))))
  · simp only [if_neg hij]; exact contDiffAt_const


/-- The algebraic cancelled coefficients commute with real inclusion even when
some real coordinates vanish. -/
theorem single_cast (k i : Fin 3) (z : W) :
    single k i (castW z)=(ThinPartResidualPole.single k i z : ℂ) := by
  by_cases hi : i=k <;> simp [single,ThinPartResidualPole.single,hi,castW_apply]

theorem pair_cast (k i j : Fin 3) (z : W) :
    pair k i j (castW z)=(ThinPartResidualPole.pair k i j z : ℂ) := by
  by_cases hi : i=k <;> by_cases hj : j=k <;>
    simp [pair,ThinPartResidualPole.pair,hi,hj,castW_apply]

/-- Exact real restriction of the actual derivative-defined complex source
expression. No Hessian symmetry or nonzero selected root is assumed. -/
theorem regularized_cast (k : Fin 3) (FR : W → ℝ) (FC : CW → ℂ) (x : W)
    (hR : ContDiff ℝ 2 FR) (hC : ContDiff ℂ 2 FC)
    (he : ∀ y : W,FC (castW y)=(FR y : ℂ)) :
    regularized k FC (castW x)=(ThinPartResidualPole.regularized k FR x : ℂ) := by
  have hd (u : W) := first_cast FR FC x u (hR.differentiable (by norm_num) x)
    (hC.differentiable (by norm_num) _) he
  have hh (u v : W) := second_cast FR FC x u v hR hC he
  unfold regularized ThinPartResidualPole.regularized
  dsimp only [Pdir,Qdir]
  simp_rw [hd,hh,single_cast,pair_cast]
  rw [castW_apply]
  push_cast
  simp only [apply_ite,Complex.ofReal_zero]
  push_cast
  rfl

/-- Holomorphic continuation of the selected-root weighted positive planar
Laplacian, using the actual complex derivatives in the cleared source formula. -/
def flatExtension (F : CW → ℂ) (p : CP) : ℂ :=
  -ThinPartComplexVertex.round p*regularized 2 F (ThinPartComplexVertex.data p)

theorem flat_analytic (F : CW → ℂ) (p : CP) (hp : p∈ThinPartComplexVertex.safe)
    (hF : AnalyticAt ℂ F (ThinPartComplexVertex.data p)) :
    AnalyticAt ℂ (flatExtension F) p := by
  have hq (n : Fin 3) (hn : n≠2) : (ThinPartComplexVertex.data p).2 n≠0 := by
    obtain ⟨_,_,h0,h1⟩ := ThinPartComplexVertex.denominators p hp
    fin_cases n
    · exact h0
    · exact h1
    · contradiction
  have h := (regularized_contDiffAt 2 F _ hF.contDiffAt hq).analyticAt.comp
    (ThinPartComplexVertex.data_analytic p hp)
  exact (ThinPartComplexVertex.round_analytic p hp).neg.mul h

theorem flat_cast (FR : W → ℝ) (FC : CW → ℂ) (p : ThinPartFermi.Plane)
    (hR : ContDiff ℝ 2 FR) (hC : ContDiff ℂ 2 FC)
    (he : ∀ y : W,FC (castW y)=(FR y : ℂ)) :
    flatExtension FC (ThinPartComplexVertex.ofReal p)=
      (ThinPartVertexParameter.flatExtension FR p : ℂ) := by
  unfold flatExtension ThinPartVertexParameter.flatExtension ThinPartVertexParameter.cleared
  rw [ThinPartComplexVertex.round_ofReal,ThinPartComplexVertex.data_ofReal]
  change -_*regularized 2 FC (castW (ThinPartVertexParameter.codeData p))=_
  rw [regularized_cast 2 FR FC _ hR hC he]
  push_cast
  rfl

/-- Literal finite axial polynomial in six independent complex variables. -/
def finiteTrial {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (z : CW) : ℂ :=
  ∑ l∈s,coef l*(z.1 k^(2*a l+1)*(z.1 i^2*z.1 j^2)^(b l)*
    z.2 k^(c l : ℕ)*(z.2 i*z.2 j)^(d l : ℕ))

theorem finiteTrial_smooth {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) :
    ContDiff ℂ ω (finiteTrial s coef a b c d i j k) := by
  have hP (n : Fin 3) : ContDiff ℂ ω (fun z : CW => z.1 n) := (Pproj n).contDiff
  have hQ (n : Fin 3) : ContDiff ℂ ω (fun z : CW => z.2 n) := (Qproj n).contDiff
  unfold finiteTrial
  apply ContDiff.sum
  intro l hl
  exact (contDiff_const (c:=coef l)).mul
    (((((hP k).pow _).mul ((((hP i).pow 2).mul ((hP j).pow 2)).pow _)).mul
      ((hQ k).pow _)).mul (((hQ i).mul (hQ j)).pow _))

theorem finiteTrial_cast {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (z : W) :
    finiteTrial s (fun l => (coef l : ℂ)) a b c d i j k (castW z)=
      ((∑ l∈s,coef l*(z.1 k^(2*a l+1)*(z.1 i^2*z.1 j^2)^(b l)*
        z.2 k^(c l : ℕ)*(z.2 i*z.2 j)^(d l : ℕ))) : ℝ) := by
  unfold finiteTrial
  rw [castW_apply]
  push_cast
  rfl

/-- Actual finite coefficients require no supplied real/complex trial regularity
or first/second derivative matching premise. -/
theorem finite_flat_cast {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : ThinPartFermi.Plane) :
    flatExtension (finiteTrial s (fun l => (coef l : ℂ)) a b c d i j k) (ThinPartComplexVertex.ofReal p)=
      (ThinPartVertexParameter.flatExtension (fun z : W => ∑ l∈s,coef l*
        (z.1 k^(2*a l+1)*(z.1 i^2*z.1 j^2)^(b l)*z.2 k^(c l : ℕ)*
          (z.2 i*z.2 j)^(d l : ℕ))) p : ℂ) := by
  apply flat_cast
  · exact (ThinPartResidualPole.finite_six_smooth s coef a b c d i j k).of_le (by simp)
  · exact (finiteTrial_smooth s _ a b c d i j k).of_le (by simp)
  · exact finiteTrial_cast s coef a b c d i j k

/-- Neighborhood holomorphy of the actual finite cleared Laplacian on any
proved safe domain, including a filled product or mixed ellipse domain. -/
theorem finite_flat_on {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3)
    (D : Set CP) (hD : D⊆ThinPartComplexVertex.safe) :
    AnalyticOnNhd ℂ (flatExtension (finiteTrial s coef a b c d i j k)) D := by
  intro p hp
  exact flat_analytic _ p (hD hp) (finiteTrial_smooth s coef a b c d i j k).contDiffAt.analyticAt


/-- The holomorphic continuation agrees with the actual selected-root weighted
positive planar Laplacian on every point of the real certificate rectangle. -/
theorem finite_rectangle_matching {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : ThinPartFermi.Plane)
    (hp : p∈ThinPartGnomonicChamber.rectangle) :
    let F := fun (P Q : V) => ∑ l∈s,coef l*
      (P k^(2*a l+1)*(P i^2*P j^2)^(b l)*Q k^(c l : ℕ)*(Q i*Q j)^(d l : ℕ))
    flatExtension (finiteTrial s (fun l => (coef l : ℂ)) a b c d i j k)
      (ThinPartComplexVertex.ofReal p)=
      (ThinPartCertificateFactors.roots (ThinPartGnomonicJacobian.point p) 2*
        ThinPartConformalLaplacian.flatLaplacian (ThinPartCertificateFactors.evaluate F)
          (ThinPartGnomonicJacobian.point p) : ℂ) := by
  dsimp only
  rw [finite_flat_cast s coef a b c d i j k p]
  have hc : Real.cos p.2≠0 := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩).ne'
  have h := (ThinPartVertexParameter.finite_parameter_extension s coef a b c d i j k p hc).2 p hp
  simpa only [Complex.ofReal_mul] using congrArg Complex.ofReal h

/-- The actual cleared finite Laplacian, not merely the trial value, extends to
some nondegenerate filled product ellipse surrounding the full north rectangle. -/
theorem finite_north_ellipse {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) :
    ∃ rho : ℝ,1<rho ∧ AnalyticOnNhd ℂ
      (flatExtension (finiteTrial s coef a b c d i j k))
      (ThinPartEllipseDomain.ellipse 0 1 rho ×ˢ ThinPartEllipseDomain.ellipse 0 (Real.pi/4) rho) := by
  obtain ⟨rho,hr,hD,_⟩ := ThinPartEllipseDomain.exists_north_product_ellipse
  exact ⟨rho,hr,finite_flat_on s coef a b c d i j k _ hD⟩

/-- A branch-bearing nonconstant trial tests the genuine vanishing selected
root and the nonzero extended value -4 at an actual north vertex. -/
theorem vertex_product_model :
    let p := ThinPartComplexVertex.ofReal (0,Real.pi/8)
    let F := fun z : CW => z.1 2*z.2 2
    (ThinPartComplexVertex.data p).2 2=0 ∧ flatExtension F p= -4 ∧
      AnalyticAt ℂ (flatExtension F) p := by
  dsimp only
  have hc : Real.cos (Real.pi/8)≠0 := (Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩).ne'
  have hC : ContDiff ℂ ω (fun z : CW => z.1 2*z.2 2) :=
    (Pproj 2).contDiff.mul (Qproj 2).contDiff
  have hR : ContDiff ℝ 2 (fun z : W => z.1 2*z.2 2) :=
    (ThinPartResidualPole.Pproj 2).contDiff.mul (ThinPartResidualPole.Qproj 2).contDiff
  have he (z : W) : (castW z).1 2*(castW z).2 2=(z.1 2*z.2 2 : ℝ) := by
    simp [castW_apply]
  have hflat := flat_cast _ _ (0,Real.pi/8) hR (hC.of_le (by simp)) he
  have hv : ThinPartVertexParameter.flatExtension (fun z : W => z.1 2*z.2 2) (0,Real.pi/8)= -4 :=
    (ThinPartVertexParameter.vertex_model).2.1
  refine ⟨(ThinPartComplexVertex.vertex_analytic (Real.pi/8) hc).2,?_,?_⟩
  · simpa [hv] using hflat
  · exact flat_analytic _ _ (ThinPartComplexVertex.ofReal_safe _ hc) hC.contDiffAt.analyticAt

/-- The same genuine branch-bearing cleared Laplacian is holomorphic at a
nonreal point of the explicit complex domain. -/
theorem nonreal_product_model :
    AnalyticAt ℂ (flatExtension (fun z : CW => z.1 2*z.2 2)) ((I/4,0) : CP) := by
  have hC : ContDiff ℂ ω (fun z : CW => z.1 2*z.2 2) :=
    (Pproj 2).contDiff.mul (Qproj 2).contDiff
  exact flat_analytic _ _ ThinPartComplexVertex.nonreal_model.1 hC.contDiffAt.analyticAt


/-- Actual complex independent-variable source differential rule. -/
def D (i : Fin 3) (F : CW → ℂ) (z : CW) : ℂ :=
  fderiv ℂ F z (Pdir i)-fderiv ℂ F z (Qdir i)*z.1 i/z.2 i
/-- The ordered source spherical expression, without replacing its derivatives
by generated symbolic files. -/
def sourceOperator (F : CW → ℂ) (z : CW) : ℂ :=
  ∑ i,(z.2 i^2*D i (D i F) z-2*z.1 i*D i F z-
    ∑ j,if i≠j then z.1 i*z.1 j*D i (D j F) z else 0)

theorem partial_hasFDerivAt (F : CW → ℂ) (z u : CW) (hF : ContDiffAt ℂ 2 F z) :
    HasFDerivAt (𝕜:=ℂ) (fun y => fderiv ℂ F y u)
      ((fderiv ℂ (fderiv ℂ F) z).flip u) z := by
  have hD : DifferentiableAt ℂ (fderiv ℂ F) z :=
    (hF.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  convert hD.hasFDerivAt.clm_apply (hasFDerivAt_const u z) using 1 <;> simp

theorem Pproj_hasFDerivAt (i : Fin 3) (z : CW) :
    HasFDerivAt (𝕜:=ℂ) (fun y : CW => y.1 i) (Pproj i) z :=
  (ContinuousLinearMap.proj i : CV →L[ℂ] ℂ).hasFDerivAt.comp z hasFDerivAt_fst

theorem Qproj_hasFDerivAt (i : Fin 3) (z : CW) :
    HasFDerivAt (𝕜:=ℂ) (fun y : CW => y.2 i) (Qproj i) z :=
  (ContinuousLinearMap.proj i : CV →L[ℂ] ℂ).hasFDerivAt.comp z hasFDerivAt_snd

/-- The genuine derivative of D_j F in all six independent variables. -/
theorem D_hasFDerivAt (F : CW → ℂ) (z : CW) (j : Fin 3)
    (hF : ContDiffAt ℂ 2 F z) (hQ : z.2 j≠0) :
    HasFDerivAt (𝕜:=ℂ) (D j F)
      ((fderiv ℂ (fderiv ℂ F) z).flip (Pdir j)-
        ((z.1 j/z.2 j) • (fderiv ℂ (fderiv ℂ F) z).flip (Qdir j)+
          (fderiv ℂ F z (Qdir j)) •
            ((z.2 j)⁻¹ • Pproj j-(z.1 j/z.2 j^2) • Qproj j))) z := by
  have hP := partial_hasFDerivAt F z (Pdir j) hF
  have hR := partial_hasFDerivAt F z (Qdir j) hF
  have hX := Pproj_hasFDerivAt j z
  have hY := Qproj_hasFDerivAt j z
  have hinv := (hasDerivAt_inv hQ).comp_hasFDerivAt z hY
  have hh := hP.fun_sub (hR.fun_mul (hX.fun_mul hinv))
  have he : D j F=(fun y : CW => fderiv ℂ F y (Pdir j)-
      fderiv ℂ F y (Qdir j)*(y.1 j*(y.2 j)⁻¹)) := by
    funext y; simp [D,Pdir,Qdir,div_eq_mul_inv,mul_assoc]
  rw [he]
  convert hh using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [sub_apply,add_apply,smul_apply,smul_eq_mul]
  ring

/-- Multiplication by Q_i² leaves at most a single Q_i denominator in the full
source diagonal contribution, including its drift term. -/
theorem diagonal (F : CW → ℂ) (z : CW) (i : Fin 3)
    (hF : ContDiffAt ℂ 2 F z) (hQ : z.2 i≠0) :
    z.2 i^2*D i (D i F) z-2*z.1 i*D i F z=
      z.2 i^2*fderiv ℂ (fderiv ℂ F) z (Pdir i) (Pdir i)-
      z.1 i*z.2 i*(fderiv ℂ (fderiv ℂ F) z (Pdir i) (Qdir i)+
        fderiv ℂ (fderiv ℂ F) z (Qdir i) (Pdir i))+
      z.1 i^2*fderiv ℂ (fderiv ℂ F) z (Qdir i) (Qdir i)+
      (z.1 i^2/z.2 i-z.2 i)*fderiv ℂ F z (Qdir i)-
      2*z.1 i*fderiv ℂ F z (Pdir i) := by
  change z.2 i^2*(fderiv ℂ (D i F) z (Pdir i)-
    fderiv ℂ (D i F) z (Qdir i)*z.1 i/z.2 i)-2*z.1 i*D i F z=_
  rw [(D_hasFDerivAt F z i hF hQ).fderiv]
  unfold D
  simp [Pproj,Qproj,Pdir,Qdir,castW_apply,ThinPartResidualPole.Pdir,ThinPartResidualPole.Qdir,ThinPartStereographicDerivatives.unit,Pi.single_apply,smul_eq_mul]
  field_simp
  ring

/-- Each ordered mixed derivative has only the two distinct simple denominators. -/
theorem mixed (F : CW → ℂ) (z : CW) (i j : Fin 3) (hij : i≠j)
    (hF : ContDiffAt ℂ 2 F z) (hQi : z.2 i≠0) (hQj : z.2 j≠0) :
    D i (D j F) z=fderiv ℂ (fderiv ℂ F) z (Pdir i) (Pdir j)-
      z.1 j/z.2 j*fderiv ℂ (fderiv ℂ F) z (Pdir i) (Qdir j)-
      z.1 i/z.2 i*fderiv ℂ (fderiv ℂ F) z (Qdir i) (Pdir j)+
      z.1 i*z.1 j/(z.2 i*z.2 j)*fderiv ℂ (fderiv ℂ F) z (Qdir i) (Qdir j) := by
  change fderiv ℂ (D j F) z (Pdir i)-fderiv ℂ (D j F) z (Qdir i)*z.1 i/z.2 i=_
  rw [(D_hasFDerivAt F z j hF hQj).fderiv]
  simp [Pproj,Qproj,Pdir,Qdir,castW_apply,ThinPartResidualPole.Pdir,ThinPartResidualPole.Qdir,ThinPartStereographicDerivatives.unit,Pi.single_apply,hij,Ne.symm hij,smul_eq_mul]
  field_simp
  ring

theorem single_eq (k i : Fin 3) (z : CW) (hQ : ∀ n,z.2 n≠0) :
    single k i z=z.2 k/z.2 i := by
  by_cases hi : i=k
  · subst i; simp [single,hQ]
  · simp [single,hi]

theorem pair_eq (k i j : Fin 3) (z : CW) (hij : i≠j) (hQ : ∀ n,z.2 n≠0) :
    pair k i j z=z.2 k/(z.2 i*z.2 j) := by
  by_cases hi : i=k
  · subst i; simp only [pair,ite_true]; field_simp [hQ]
  · by_cases hj : j=k
    · subst j; simp only [pair,hi,ite_false,ite_true]; field_simp [hQ]
    · simp [pair,hi,hj]

theorem weighted_source (k : Fin 3) (F : CW → ℂ) (z : CW)
    (hF : ContDiffAt ℂ 2 F z) (hQ : ∀ n,z.2 n≠0) :
    z.2 k*sourceOperator F z=regularized k F z := by
  unfold sourceOperator regularized
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_sub,diagonal F z i hF (hQ i),Finset.mul_sum]
  simp_rw [single_eq k _ z hQ]
  have hh : ∑ j,z.2 k*(if i≠j then z.1 i*z.1 j*D i (D j F) z else 0)=
      ∑ j,if i≠j then z.1 i*z.1 j*(
        z.2 k*fderiv ℂ (fderiv ℂ F) z (Pdir i) (Pdir j)-
        z.1 j*(z.2 k/z.2 j)*fderiv ℂ (fderiv ℂ F) z (Pdir i) (Qdir j)-
        z.1 i*(z.2 k/z.2 i)*fderiv ℂ (fderiv ℂ F) z (Qdir i) (Pdir j)+
        z.1 i*z.1 j*pair k i j z*fderiv ℂ (fderiv ℂ F) z (Qdir i) (Qdir j)) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i≠j
    · rw [if_pos hij,if_pos hij,mixed F z i j hij hF (hQ i) (hQ j),pair_eq k i j z hij hQ]
      ring
    · simp [hij]
  rw [hh]
  ring


/-- Off the selected pole, the continued weighted Laplacian is literally the
complex source D expression with the retained positive-Laplacian sign. -/
theorem flat_source (F : CW → ℂ) (p : CP) (hp : p∈ThinPartComplexVertex.safe)
    (hs : p.1≠0) (hF : ContDiffAt ℂ 2 F (ThinPartComplexVertex.data p)) :
    flatExtension F p= -ThinPartComplexVertex.round p*(ThinPartComplexVertex.data p).2 2*
      sourceOperator F (ThinPartComplexVertex.data p) := by
  obtain ⟨hh,_,h0,h1⟩ := ThinPartComplexVertex.denominators p hp
  have h2 : (ThinPartComplexVertex.data p).2 2≠0 := div_ne_zero (div_ne_zero hs hp.1) hh
  have hq (n : Fin 3) : (ThinPartComplexVertex.data p).2 n≠0 := by
    fin_cases n
    · exact h0
    · exact h1
    · exact h2
  unfold flatExtension
  rw [←weighted_source 2 F _ hF hq]
  ring

end Bolza.ThinPartComplexResidual
