/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartBranchDifferentiation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartResidualPole
open Set Topology Filter MeasureTheory
open scoped ContDiff
open ThinPartCoordinateChambers (V)
open ThinPartStereographicDerivatives (unit)
open ThinPartBranchDifferentiation (D sourceOperator)
local notation "W" => V × V

def Pdir (i : Fin 3) : W := (unit i,0)
def Qdir (i : Fin 3) : W := (0,unit i)
def Pproj (i : Fin 3) : W →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ V V)
def Qproj (i : Fin 3) : W →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ V V)

/-- Actual differentiation of an independent-variable first partial. -/
theorem partial_hasFDerivAt (F : W → ℝ) (z u : W) (hF : ContDiffAt ℝ 2 F z) :
    HasFDerivAt (𝕜:=ℝ) (fun y => fderiv ℝ F y u)
      ((fderiv ℝ (fderiv ℝ F) z).flip u) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  convert hD.hasFDerivAt.clm_apply (hasFDerivAt_const u z) using 1 <;> simp

theorem Pproj_hasFDerivAt (i : Fin 3) (z : W) :
    HasFDerivAt (𝕜:=ℝ) (fun y : W => y.1 i) (Pproj i) z :=
  (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp z hasFDerivAt_fst

theorem Qproj_hasFDerivAt (i : Fin 3) (z : W) :
    HasFDerivAt (𝕜:=ℝ) (fun y : W => y.2 i) (Qproj i) z :=
  (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp z hasFDerivAt_snd

/-- The genuine derivative of D_j F in all six independent variables. -/
theorem D_hasFDerivAt (F : W → ℝ) (z : W) (j : Fin 3)
    (hF : ContDiffAt ℝ 2 F z) (hQ : z.2 j≠0) :
    HasFDerivAt (𝕜:=ℝ) (D j F)
      ((fderiv ℝ (fderiv ℝ F) z).flip (Pdir j)-
        ((z.1 j/z.2 j) • (fderiv ℝ (fderiv ℝ F) z).flip (Qdir j)+
          (fderiv ℝ F z (Qdir j)) •
            ((z.2 j)⁻¹ • Pproj j-(z.1 j/z.2 j^2) • Qproj j))) z := by
  have hP := partial_hasFDerivAt F z (Pdir j) hF
  have hR := partial_hasFDerivAt F z (Qdir j) hF
  have hX := Pproj_hasFDerivAt j z
  have hY := Qproj_hasFDerivAt j z
  have hinv := (hasDerivAt_inv hQ).comp_hasFDerivAt z hY
  have hh := hP.fun_sub (hR.fun_mul (hX.fun_mul hinv))
  have he : D j F=(fun y : W => fderiv ℝ F y (Pdir j)-
      fderiv ℝ F y (Qdir j)*(y.1 j*(y.2 j)⁻¹)) := by
    funext y; simp [D,Pdir,Qdir,div_eq_mul_inv,mul_assoc]
  rw [he]
  convert hh using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [sub_apply,add_apply,smul_apply,smul_eq_mul]
  ring

/-- Multiplication by Q_i² leaves at most a single Q_i denominator in the full
source diagonal contribution, including its drift term. -/
theorem diagonal (F : W → ℝ) (z : W) (i : Fin 3)
    (hF : ContDiffAt ℝ 2 F z) (hQ : z.2 i≠0) :
    z.2 i^2*D i (D i F) z-2*z.1 i*D i F z=
      z.2 i^2*fderiv ℝ (fderiv ℝ F) z (Pdir i) (Pdir i)-
      z.1 i*z.2 i*(fderiv ℝ (fderiv ℝ F) z (Pdir i) (Qdir i)+
        fderiv ℝ (fderiv ℝ F) z (Qdir i) (Pdir i))+
      z.1 i^2*fderiv ℝ (fderiv ℝ F) z (Qdir i) (Qdir i)+
      (z.1 i^2/z.2 i-z.2 i)*fderiv ℝ F z (Qdir i)-
      2*z.1 i*fderiv ℝ F z (Pdir i) := by
  change z.2 i^2*(fderiv ℝ (D i F) z (Pdir i)-
    fderiv ℝ (D i F) z (Qdir i)*z.1 i/z.2 i)-2*z.1 i*D i F z=_
  rw [(D_hasFDerivAt F z i hF hQ).fderiv]
  unfold D
  simp [Pproj,Qproj,Pdir,Qdir,unit,Pi.single_apply,smul_eq_mul]
  field_simp
  ring

/-- Each ordered mixed derivative has only the two distinct simple denominators. -/
theorem mixed (F : W → ℝ) (z : W) (i j : Fin 3) (hij : i≠j)
    (hF : ContDiffAt ℝ 2 F z) (hQi : z.2 i≠0) (hQj : z.2 j≠0) :
    D i (D j F) z=fderiv ℝ (fderiv ℝ F) z (Pdir i) (Pdir j)-
      z.1 j/z.2 j*fderiv ℝ (fderiv ℝ F) z (Pdir i) (Qdir j)-
      z.1 i/z.2 i*fderiv ℝ (fderiv ℝ F) z (Qdir i) (Pdir j)+
      z.1 i*z.1 j/(z.2 i*z.2 j)*fderiv ℝ (fderiv ℝ F) z (Qdir i) (Qdir j) := by
  change fderiv ℝ (D j F) z (Pdir i)-fderiv ℝ (D j F) z (Qdir i)*z.1 i/z.2 i=_
  rw [(D_hasFDerivAt F z j hF hQj).fderiv]
  simp [Pproj,Qproj,Pdir,Qdir,unit,Pi.single_apply,hij,Ne.symm hij,smul_eq_mul]
  field_simp
  ring


/-- Q_k/Q_i after cancellation: the selected Q_k is never in a denominator. -/
def single (k i : Fin 3) (z : W) : ℝ := if i=k then 1 else z.2 k/z.2 i
/-- Q_k/(Q_i Q_j) for distinct i,j,after cancelling the selected factor. -/
def pair (k i j : Fin 3) (z : W) : ℝ :=
  if i=k then 1/z.2 j else if j=k then 1/z.2 i else z.2 k/(z.2 i*z.2 j)

theorem single_eq (k i : Fin 3) (z : W) (hQ : ∀ n,z.2 n≠0) :
    single k i z=z.2 k/z.2 i := by
  by_cases hi : i=k
  · subst i; simp [single,hQ]
  · simp [single,hi]

theorem pair_eq (k i j : Fin 3) (z : W) (hij : i≠j) (hQ : ∀ n,z.2 n≠0) :
    pair k i j z=z.2 k/(z.2 i*z.2 j) := by
  by_cases hi : i=k
  · subst i; simp only [pair,ite_true]; field_simp [hQ]
  · by_cases hj : j=k
    · subst j; simp only [pair,hi,ite_false,ite_true]; field_simp [hQ]
    · simp [pair,hi,hj]

/-- The source spherical expression times Q_k,with every Q_k denominator removed.
Only the other branch coordinates occur in denominators. -/
def regularized (k : Fin 3) (F : W → ℝ) (z : W) : ℝ :=
  ∑ i,(z.2 k*z.2 i^2*fderiv ℝ (fderiv ℝ F) z (Pdir i) (Pdir i)-
    z.2 k*z.1 i*z.2 i*(fderiv ℝ (fderiv ℝ F) z (Pdir i) (Qdir i)+
      fderiv ℝ (fderiv ℝ F) z (Qdir i) (Pdir i))+
    z.2 k*z.1 i^2*fderiv ℝ (fderiv ℝ F) z (Qdir i) (Qdir i)+
    (z.1 i^2*single k i z-z.2 k*z.2 i)*fderiv ℝ F z (Qdir i)-
    2*z.2 k*z.1 i*fderiv ℝ F z (Pdir i)-
    ∑ j,if i≠j then z.1 i*z.1 j*(
      z.2 k*fderiv ℝ (fderiv ℝ F) z (Pdir i) (Pdir j)-
      z.1 j*single k j z*fderiv ℝ (fderiv ℝ F) z (Pdir i) (Qdir j)-
      z.1 i*single k i z*fderiv ℝ (fderiv ℝ F) z (Qdir i) (Pdir j)+
      z.1 i*z.1 j*pair k i j z*fderiv ℝ (fderiv ℝ F) z (Qdir i) (Qdir j)) else 0)

/-- Exact cancellation for the actual derivative-defined source operator. -/
theorem weighted_source (k : Fin 3) (F : W → ℝ) (z : W)
    (hF : ContDiffAt ℝ 2 F z) (hQ : ∀ n,z.2 n≠0) :
    z.2 k*sourceOperator F z=regularized k F z := by
  unfold sourceOperator regularized
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_sub,diagonal F z i hF (hQ i),Finset.mul_sum]
  simp_rw [single_eq k _ z hQ]
  have hh : ∑ j,z.2 k*(if i≠j then z.1 i*z.1 j*D i (D j F) z else 0)=
      ∑ j,if i≠j then z.1 i*z.1 j*(
        z.2 k*fderiv ℝ (fderiv ℝ F) z (Pdir i) (Pdir j)-
        z.1 j*(z.2 k/z.2 j)*fderiv ℝ (fderiv ℝ F) z (Pdir i) (Qdir j)-
        z.1 i*(z.2 k/z.2 i)*fderiv ℝ (fderiv ℝ F) z (Qdir i) (Pdir j)+
        z.1 i*z.1 j*pair k i j z*fderiv ℝ (fderiv ℝ F) z (Qdir i) (Qdir j)) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i≠j
    · rw [if_pos hij,if_pos hij,mixed F z i j hij hF (hQ i) (hQ j),pair_eq k i j z hij hQ]
      ring
    · simp [hij]
  rw [hh]
  ring

/-- The cleared single coefficient is real analytic even at Q_k=0. -/
theorem single_contDiffAt (k i : Fin 3) (z : W) (hQ : ∀ n,n≠k → z.2 n≠0) :
    ContDiffAt ℝ ω (single k i) z := by
  change ContDiffAt ℝ ω (fun y : W => if i=k then (1 : ℝ) else y.2 k/y.2 i) z
  have hc (n : Fin 3) : ContDiffAt ℝ ω (fun y : W => y.2 n) z :=
    (Qproj n).contDiff.contDiffAt
  by_cases hi : i=k
  · simp only [single,hi,ite_true]; exact contDiffAt_const
  · simp only [single,hi,ite_false,div_eq_mul_inv]
    exact (hc k).mul ((hc i).inv (hQ i hi))

theorem pair_contDiffAt (k i j : Fin 3) (z : W) (hij : i≠j)
    (hQ : ∀ n,n≠k → z.2 n≠0) : ContDiffAt ℝ ω (pair k i j) z := by
  change ContDiffAt ℝ ω (fun y : W => if i=k then 1/y.2 j else if j=k then 1/y.2 i else y.2 k/(y.2 i*y.2 j)) z
  have hc (n : Fin 3) : ContDiffAt ℝ ω (fun y : W => y.2 n) z :=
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

/-- Independent real-analytic trial formulas have a real-analytic cleared source expression at
Q_k=0. Nonvanishing is required only for the other two Q coordinates. -/
theorem regularized_contDiffAt (k : Fin 3) (F : W → ℝ) (z : W)
    (hF : ContDiffAt ℝ ω F z) (hQ : ∀ n,n≠k → z.2 n≠0) :
    ContDiffAt ℝ ω (regularized k F) z := by
  have hD : ContDiffAt ℝ ω (fderiv ℝ F) z := hF.fderiv_right (by simp)
  have hH : ContDiffAt ℝ ω (fderiv ℝ (fderiv ℝ F)) z := hD.fderiv_right (by simp)
  have hP (i : Fin 3) : ContDiffAt ℝ ω (fun y : W => y.1 i) z := (Pproj i).contDiff.contDiffAt
  have hR (i : Fin 3) : ContDiffAt ℝ ω (fun y : W => y.2 i) z := (Qproj i).contDiff.contDiffAt
  have hd (u : W) : ContDiffAt ℝ ω (fun y => fderiv ℝ F y u) z :=
    hD.clm_apply contDiffAt_const
  have hh (u v : W) : ContDiffAt ℝ ω (fun y => fderiv ℝ (fderiv ℝ F) y u v) z :=
    (hH.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  unfold regularized
  apply ContDiffAt.sum
  intro i hi
  have hA := (((hR k).mul ((hR i).pow 2)).mul (hh (Pdir i) (Pdir i))).sub
    ((((hR k).mul (hP i)).mul (hR i)).mul ((hh (Pdir i) (Qdir i)).add (hh (Qdir i) (Pdir i))))
  have hB := hA.add (((hR k).mul ((hP i).pow 2)).mul (hh (Qdir i) (Qdir i)))
  have hC := hB.add (((((hP i).pow 2).mul (single_contDiffAt k i z hQ)).sub
    ((hR k).mul (hR i))).mul (hd (Qdir i)))
  have hE := hC.sub (((((contDiffAt_const (c:=(2 : ℝ))).mul (hR k)).mul (hP i))).mul (hd (Pdir i)))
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

/-- The literal finite polynomial formulas are independently real analytic in six variables. -/
theorem finite_six_smooth {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) :
    ContDiff ℝ ω (fun z : W => ∑ l∈s,coef l*
      (z.1 k^(2*a l+1)*(z.1 i^2*z.1 j^2)^(b l)*z.2 k^(c l : ℕ)*
        (z.2 i*z.2 j)^(d l : ℕ))) := by
  have hP (n : Fin 3) : ContDiff ℝ ω (fun z : W => z.1 n) := (Pproj n).contDiff
  have hQ (n : Fin 3) : ContDiff ℝ ω (fun z : W => z.2 n) := (Qproj n).contDiff
  apply ContDiff.sum
  intro l hl
  exact (contDiff_const (c:=coef l)).mul
    (((((hP k).pow _).mul ((((hP i).pow 2).mul ((hP j).pow 2)).pow _)).mul
      ((hQ k).pow _)).mul (((hQ i).mul (hQ j)).pow _))

theorem finite_regularized_smooth {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k pole : Fin 3) (z : W)
    (hQ : ∀ n,n≠pole → z.2 n≠0) :
    ContDiffAt ℝ ω (regularized pole (fun y : W => ∑ l∈s,coef l*
      (y.1 k^(2*a l+1)*(y.1 i^2*y.1 j^2)^(b l)*y.2 k^(c l : ℕ)*
        (y.2 i*y.2 j)^(d l : ℕ)))) z :=
  regularized_contDiffAt pole _ z (finite_six_smooth s coef a b c d i j k).contDiffAt hQ

theorem finite_regularized_laplacian {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k pole : Fin 3) (p : ThinPartFermi.Plane)
    (hp : p∈ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain) :
    let F := fun (P Q : V) => ∑ l∈s,coef l*
      (P k^(2*a l+1)*(P i^2*P j^2)^(b l)*Q k^(c l : ℕ)*(Q i*Q j)^(d l : ℕ))
    ThinPartCertificateFactors.roots p pole*
      ThinPartConformalLaplacian.flatLaplacian (ThinPartCertificateFactors.evaluate F) p=
      -ThinPartStereographicDerivatives.roundCoefficient p*
        regularized pole (fun z : W => F z.1 z.2)
          (ThinPartBranchDifferentiation.embed (ThinPartCertificateFactors.sphere p)) := by
  dsimp only
  rw [ThinPartBranchDifferentiation.finite_source_laplacian s coef a b c d i j k p hp]
  have hx := ThinPartBranchDifferentiation.sphere_mem_cube p hp
  have h := weighted_source pole _ (ThinPartBranchDifferentiation.embed (ThinPartCertificateFactors.sphere p))
    (ThinPartBranchDifferentiation.finite_six_contDiff s coef a b c d i j k).contDiffAt
    (fun n => (ThinPartBranchDifferentiation.branch_pos _ hx n).ne')
  change ThinPartCertificateFactors.roots p pole*_=_
  have he : ThinPartCertificateFactors.roots p pole=
      (ThinPartBranchDifferentiation.embed (ThinPartCertificateFactors.sphere p)).2 pole := rfl
  rw [he,←h]
  ring


/-- Actual first and second derivative maps of a branch-bearing basis trial. -/
theorem product_derivatives (i : Fin 3) (z : W) :
    fderiv ℝ (fun y : W => y.1 i*y.2 i) z=z.1 i • Qproj i+z.2 i • Pproj i ∧
    fderiv ℝ (fderiv ℝ (fun y : W => y.1 i*y.2 i)) z=
      (Pproj i).smulRight (Qproj i)+(Qproj i).smulRight (Pproj i) := by
  have hh (y : W) := (Pproj_hasFDerivAt i y).fun_mul (Qproj_hasFDerivAt i y)
  have he : fderiv ℝ (fun y : W => y.1 i*y.2 i)=(fun y => y.1 i • Qproj i+y.2 i • Pproj i) := by
    funext y; exact (hh y).fderiv
  refine ⟨(hh z).fderiv,?_⟩
  rw [he]
  exact (((Pproj_hasFDerivAt i z).smul_const (Qproj i)).add
    ((Qproj_hasFDerivAt i z).smul_const (Pproj i))).fderiv

/-- A literal nonconstant generated entry is checked directly by actual derivatives.
This holds at the pole too, without a nonzero Q_2 hypothesis. -/
theorem product_regularized (z : W) :
    regularized 2 (fun y : W => y.1 2*y.2 2) z=z.1 2^3-5*z.1 2*z.2 2^2 := by
  unfold regularized
  rw [(product_derivatives 2 z).1,(product_derivatives 2 z).2]
  simp [Fin.sum_univ_succ,Pproj,Qproj,Pdir,Qdir,unit,single,pair,smul_eq_mul]
  ring

/-- A nonzero value at the genuine normalized north-pole data witnesses that
cancellation is meaningful at Q_Z=0,not a vacuous interior identity. -/
theorem vertex_model :
    let z : W := (![0,0,1],![1,1,0])
    z.2 2=0 ∧ regularized 2 (fun y : W => y.1 2*y.2 2) z=1 ∧
      ContDiffAt ℝ ω (regularized 2 (fun y : W => y.1 2*y.2 2)) z := by
  dsimp only
  refine ⟨rfl,?_,?_⟩
  · rw [product_regularized]; norm_num
  · apply regularized_contDiffAt
    · exact ((Pproj 2).contDiff.mul (Qproj 2).contDiff).contDiffAt
    · intro n hn
      fin_cases n <;> norm_num at *


/-- The model pole data are the actual stereographic north pole and positive roots. -/
theorem vertex_data :
    ThinPartBranchDifferentiation.embed (ThinPartCertificateFactors.sphere (0,0))=
      ((![0,0,1],![1,1,0]) : W) := by
  have hs : ThinPartCertificateFactors.sphere (0,0)=![0,0,1] := by
    rw [ThinPartStereographicDerivatives.sphere_formula]
    norm_num [ThinPartStereographicDerivatives.reciprocal,ThinPartStereographicDerivatives.denominator]
  rw [ThinPartBranchDifferentiation.embed,hs]
  apply Prod.ext
  · rfl
  · ext i; fin_cases i <;> norm_num [ThinPartBranchDifferentiation.branch]

/-- Root substitution is continuous at the pole although it need not be C2 there. -/
theorem embed_continuous : Continuous ThinPartBranchDifferentiation.embed :=
  continuous_id.prodMk (continuous_pi (fun i => Real.continuous_sqrt.comp
    (continuous_const.sub ((continuous_apply i).pow 2))))

theorem finite_weighted_flat_extension {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) :
    let F := fun (P Q : V) => ∑ l∈s,coef l*
      (P k^(2*a l+1)*(P i^2*P j^2)^(b l)*Q k^(c l : ℕ)*(Q i*Q j)^(d l : ℕ))
    let g := fun p : ThinPartFermi.Plane => -ThinPartStereographicDerivatives.roundCoefficient p*
      regularized 2 (fun z : W => F z.1 z.2)
        (ThinPartBranchDifferentiation.embed (ThinPartCertificateFactors.sphere p))
    ContinuousAt g (0,0) ∧ ∀ p∈ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain,
      g p=ThinPartCertificateFactors.roots p 2*
        ThinPartConformalLaplacian.flatLaplacian (ThinPartCertificateFactors.evaluate F) p := by
  dsimp only
  constructor
  · have hr := finite_regularized_smooth s coef a b c d i j k 2
      (ThinPartBranchDifferentiation.embed (ThinPartCertificateFactors.sphere (0,0)))
      (by rw [vertex_data]; intro n hn; fin_cases n <;> norm_num at *)
    have hS := (ThinPartStereographicDerivatives.sphere_hasFDerivAt (0,0)).continuousAt
    have hE : ContinuousAt (fun p : ThinPartFermi.Plane =>
        ThinPartBranchDifferentiation.embed (ThinPartCertificateFactors.sphere p)) (0,0) :=
      embed_continuous.continuousAt.comp hS
    have hR := hr.continuousAt.comp (f := fun p : ThinPartFermi.Plane =>
      ThinPartBranchDifferentiation.embed (ThinPartCertificateFactors.sphere p)) hE
    have hw : ContinuousAt ThinPartStereographicDerivatives.roundCoefficient (0,0) := by
      have hd := (ThinPartStereographicDerivatives.reciprocal_hasFDerivAt (0,0)).continuousAt
      exact continuousAt_const.mul (hd.pow 2)
    exact hw.neg.mul hR
  · intro p hp
    exact (finite_regularized_laplacian s coef a b c d i j k 2 p hp).symm


/-- In this pin the ordinal omega means real analyticity, not merely C infinity. -/
theorem regularized_analyticAt (k : Fin 3) (F : W → ℝ) (z : W)
    (hF : AnalyticAt ℝ F z) (hQ : ∀ n,n≠k → z.2 n≠0) :
    AnalyticAt ℝ (regularized k F) z :=
  (regularized_contDiffAt k F z hF.contDiffAt hQ).analyticAt

theorem finite_regularized_analyticAt {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k pole : Fin 3) (z : W)
    (hQ : ∀ n,n≠pole → z.2 n≠0) :
    AnalyticAt ℝ (regularized pole (fun y : W => ∑ l∈s,coef l*
      (y.1 k^(2*a l+1)*(y.1 i^2*y.1 j^2)^(b l)*y.2 k^(c l : ℕ)*
        (y.2 i*y.2 j)^(d l : ℕ)))) z :=
  (finite_regularized_smooth s coef a b c d i j k pole z hQ).analyticAt

end Bolza.ThinPartResidualPole
