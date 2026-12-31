/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCertificateJets

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartStereographicDerivatives
open Set Topology Filter MeasureTheory
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (V)
open ThinPartCertificateFactors (sphere)
local notation "ex" => ((1,0) : Plane)
local notation "ey" => ((0,1) : Plane)

/-- The actual positive stereographic denominator and its reciprocal. -/
def denominator (p : Plane) : ℝ := 1+p.1^2+p.2^2
def reciprocal (p : Plane) : ℝ := (denominator p)⁻¹

theorem denominator_pos (p : Plane) : 0<denominator p := by
  unfold denominator; positivity

theorem sphere_formula (p : Plane) :
    sphere p=![2*p.1*reciprocal p,2*p.2*reciprocal p,
      (1-p.1^2-p.2^2)*reciprocal p] := by
  ext i
  fin_cases i <;> simp [sphere,ThinPartStereographicWalls.stereo,ThinPartRealModel.coordinates,
    Complex.normSq_apply,denominator,reciprocal,div_eq_mul_inv,pow_two,sub_sub,add_assoc]

/-- Literal first columns of the actual stereographic derivative. -/
def dx (p : Plane) : V := ![2*reciprocal p-4*p.1^2*reciprocal p^2,
  -4*p.1*p.2*reciprocal p^2,-4*p.1*reciprocal p^2]
def dy (p : Plane) : V := ![-4*p.1*p.2*reciprocal p^2,
  2*reciprocal p-4*p.2^2*reciprocal p^2,-4*p.2*reciprocal p^2]
def differential (p : Plane) : Plane →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (dx p)+
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dy p)

theorem denominator_hasFDerivAt (p : Plane) :
    HasFDerivAt (𝕜:=ℝ) denominator ((2*p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ+
      (2*p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hx := hasFDerivAt_fst (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=p)
  have hy := hasFDerivAt_snd (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=p)
  have he : denominator=(fun q : Plane => 1+q.1*q.1+q.2*q.2) := by
    funext q; simp [denominator,pow_two]
  rw [he]
  convert ((hx.fun_mul hx).const_add 1).fun_add (hy.fun_mul hy) using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [add_apply,smul_apply,smul_eq_mul]
  ring

theorem reciprocal_hasFDerivAt (p : Plane) :
    HasFDerivAt (𝕜:=ℝ) reciprocal
      (-reciprocal p^2 • ((2*p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ+
        (2*p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h := (hasDerivAt_inv (denominator_pos p).ne').comp_hasFDerivAt p (denominator_hasFDerivAt p)
  have he : -reciprocal p^2=-(denominator p^2)⁻¹ := by simp [reciprocal,inv_pow]
  rw [he]
  exact h

/-- The actual round metric/area coefficient is4/(1+|z|²)². -/
def roundCoefficient (p : Plane) : ℝ := 4*reciprocal p^2

theorem sphere_hasFDerivAt (p : Plane) : HasFDerivAt (𝕜:=ℝ) sphere (differential p) p := by
  have hx := hasFDerivAt_fst (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=p)
  have hy := hasFDerivAt_snd (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=p)
  have hr := reciprocal_hasFDerivAt p
  have h0 := (hx.const_mul 2).fun_mul hr
  have h1 := (hy.const_mul 2).fun_mul hr
  have h2 := (((hx.fun_mul hx).const_sub 1).fun_sub (hy.fun_mul hy)).fun_mul hr
  have he : sphere=(fun q => ![2*q.1*reciprocal q,2*q.2*reciprocal q,
      (1-q.1*q.1-q.2*q.2)*reciprocal q]) := by
    funext q; simpa only [pow_two] using sphere_formula q
  rw [he]
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · convert h0 using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro v
    simp [differential,dx,dy,add_apply,smul_apply,smul_eq_mul]
    ring
  · convert h1 using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro v
    simp [differential,dx,dy,add_apply,smul_apply,smul_eq_mul]
    ring
  · convert h2 using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro v
    simp [differential,dx,dy,add_apply,smul_apply,smul_eq_mul]
    simp only [reciprocal,denominator]
    field_simp
    ring

theorem sphere_columns (p : Plane) :
    fderiv ℝ sphere p ex=dx p ∧ fderiv ℝ sphere p ey=dy p := by
  rw [(sphere_hasFDerivAt p).fderiv]
  simp [differential]

/-- Actual diagonal second partials of the coordinate columns. -/
def dxx (p : Plane) : V :=
  ![-12*p.1*reciprocal p^2+16*p.1^3*reciprocal p^3,
    -4*p.2*reciprocal p^2+16*p.1^2*p.2*reciprocal p^3,
    -4*reciprocal p^2+16*p.1^2*reciprocal p^3]
def dyy (p : Plane) : V :=
  ![-4*p.1*reciprocal p^2+16*p.1*p.2^2*reciprocal p^3,
    -12*p.2*reciprocal p^2+16*p.2^3*reciprocal p^3,
    -4*reciprocal p^2+16*p.2^2*reciprocal p^3]

/-- Assemble three actual scalar derivative statements into their genuine vector map. -/
theorem triple_hasFDerivAt {f0 f1 f2 : Plane → ℝ} {d0 d1 d2 : Plane →L[ℝ] ℝ}
    (p : Plane) (h0 : HasFDerivAt (𝕜:=ℝ) f0 d0 p) (h1 : HasFDerivAt (𝕜:=ℝ) f1 d1 p)
    (h2 : HasFDerivAt (𝕜:=ℝ) f2 d2 p) :
    HasFDerivAt (𝕜:=ℝ) (fun q => ![f0 q,f1 q,f2 q]) (ContinuousLinearMap.pi ![d0,d1,d2]) p := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i <;> assumption

/-- First-column regularity and actual second partials are obtained by differentiating
its literal polynomial in x,y and the genuine reciprocal denominator. -/
theorem dx_partials (p : Plane) :
    DifferentiableAt ℝ dx p ∧ fderiv ℝ dx p ex=dxx p := by
  have hx := hasFDerivAt_fst (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=p)
  have hy := hasFDerivAt_snd (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=p)
  have hr := reciprocal_hasFDerivAt p
  have h0 := (hr.const_mul 2).fun_sub (((hx.fun_mul hx).const_mul 4).fun_mul (hr.fun_mul hr))
  have h1 := (((hx.const_mul (-4)).fun_mul hy).fun_mul (hr.fun_mul hr))
  have h2 := (hx.const_mul (-4)).fun_mul (hr.fun_mul hr)
  have hD := triple_hasFDerivAt p h0 h1 h2
  have he : dx =ᶠ[nhds p] (fun q : Plane => ![2*reciprocal q-4*(q.1*q.1)*(reciprocal q*reciprocal q),-4*q.1*q.2*(reciprocal q*reciprocal q),-4*q.1*(reciprocal q*reciprocal q)]) := by
    filter_upwards [] with q
    ext i
    fin_cases i <;> simp [dx,pow_two]
  have ht := hD.congr_of_eventuallyEq he
  refine ⟨ht.differentiableAt,?_⟩
  rw [ht.fderiv]
  ext i
  fin_cases i <;> simp [dxx,add_apply,smul_apply,smul_eq_mul] <;> ring

theorem dy_partials (p : Plane) :
    DifferentiableAt ℝ dy p ∧ fderiv ℝ dy p ey=dyy p := by
  have hx := hasFDerivAt_fst (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=p)
  have hy := hasFDerivAt_snd (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=p)
  have hr := reciprocal_hasFDerivAt p
  have h0 := (((hx.const_mul (-4)).fun_mul hy).fun_mul (hr.fun_mul hr))
  have h1 := (hr.const_mul 2).fun_sub (((hy.fun_mul hy).const_mul 4).fun_mul (hr.fun_mul hr))
  have h2 := (hy.const_mul (-4)).fun_mul (hr.fun_mul hr)
  have hD := triple_hasFDerivAt p h0 h1 h2
  have he : dy =ᶠ[nhds p] (fun q : Plane => ![-4*q.1*q.2*(reciprocal q*reciprocal q),2*reciprocal q-4*(q.2*q.2)*(reciprocal q*reciprocal q),-4*q.2*(reciprocal q*reciprocal q)]) := by
    filter_upwards [] with q
    ext i
    fin_cases i <;> simp [dy,pow_two]
  have ht := hD.congr_of_eventuallyEq he
  refine ⟨ht.differentiableAt,?_⟩
  rw [ht.fderiv]
  ext i
  fin_cases i <;> simp [dyy,add_apply,smul_apply,smul_eq_mul] <;> ring

/-- The actual coordinate Laplacian trace is minus twice the sphere coordinate,
with exactly the round coefficient, not the physical hyperbolic metric coefficient. -/
theorem coordinate_trace (p : Plane) : dxx p+dyy p=(-2*roundCoefficient p) • sphere p := by
  rw [sphere_formula]
  have hd := (denominator_pos p).ne'
  ext i
  fin_cases i <;> simp [dxx,dyy,roundCoefficient,reciprocal,denominator,smul_eq_mul] <;>
    field_simp <;> ring

/-- The actual first-column contraction is the round coefficient times the
orthogonal tangent projection I-X X^T. -/
theorem coordinate_gram (p : Plane) (i j : Fin 3) :
    dx p i*dx p j+dy p i*dy p j=
      roundCoefficient p*((if i=j then 1 else 0)-sphere p i*sphere p j) := by
  rw [sphere_formula]
  have hd := (denominator_pos p).ne'
  fin_cases i <;> fin_cases j <;>
    simp [dx,dy,roundCoefficient,reciprocal,denominator] <;> field_simp <;> ring

theorem roundCoefficient_pos (p : Plane) : 0<roundCoefficient p := by
  unfold roundCoefficient reciprocal
  exact mul_pos (by norm_num) (sq_pos_of_pos (inv_pos.mpr (denominator_pos p)))

theorem roundCoefficient_eq (p : Plane) :
    roundCoefficient p=ThinPartGnomonicJacobian.roundDensity p := by
  simp [roundCoefficient,reciprocal,denominator,ThinPartGnomonicJacobian.roundDensity,
    ThinPartRealModel.coordinates,Complex.normSq_apply,pow_two,div_eq_mul_inv,add_assoc]

theorem first_comp (G : V → ℝ) (p : Plane) (v : Plane)
    (hG : DifferentiableAt ℝ G (sphere p)) :
    fderiv ℝ (G ∘ sphere) p v=fderiv ℝ G (sphere p) (differential p v) := by
  rw [fderiv_comp p hG (sphere_hasFDerivAt p).differentiableAt,(sphere_hasFDerivAt p).fderiv]
  rfl

theorem second_comp_x (G : V → ℝ) (p : Plane) (hG : ContDiffAt ℝ 2 G (sphere p)) :
    fderiv ℝ (fun q => fderiv ℝ (G ∘ sphere) q ex) p ex=
      fderiv ℝ G (sphere p) (dxx p)+
      fderiv ℝ (fderiv ℝ G) (sphere p) (dx p) (dx p) := by
  have hnear : ∀ᶠ q in nhds p,DifferentiableAt ℝ G (sphere q) := by
    have hh := (sphere_hasFDerivAt p).continuousAt.eventually (hG.eventually (by norm_num))
    filter_upwards [hh] with q hq
    exact hq.differentiableAt (by norm_num)
  have he : (fun q => fderiv ℝ (G ∘ sphere) q ex) =ᶠ[nhds p]
      (fun q => fderiv ℝ G (sphere q) (dx q)) := by
    filter_upwards [hnear] with q hq
    rw [first_comp G q ex hq]
    simp [differential]
  have hD : DifferentiableAt ℝ (fderiv ℝ G) (sphere p) :=
    ((hG.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
  have hc : HasFDerivAt (𝕜:=ℝ) (fun q => fderiv ℝ G (sphere q))
      ((fderiv ℝ (fderiv ℝ G) (sphere p)).comp (differential p)) p :=
    hD.hasFDerivAt.comp p (sphere_hasFDerivAt p)
  have hd := (hc.clm_apply (dx_partials p).1.hasFDerivAt).fderiv
  rw [he.fderiv_eq,hd]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  rw [(dx_partials p).2]
  simp [differential]

theorem second_comp_y (G : V → ℝ) (p : Plane) (hG : ContDiffAt ℝ 2 G (sphere p)) :
    fderiv ℝ (fun q => fderiv ℝ (G ∘ sphere) q ey) p ey=
      fderiv ℝ G (sphere p) (dyy p)+
      fderiv ℝ (fderiv ℝ G) (sphere p) (dy p) (dy p) := by
  have hnear : ∀ᶠ q in nhds p,DifferentiableAt ℝ G (sphere q) := by
    have hh := (sphere_hasFDerivAt p).continuousAt.eventually (hG.eventually (by norm_num))
    filter_upwards [hh] with q hq
    exact hq.differentiableAt (by norm_num)
  have he : (fun q => fderiv ℝ (G ∘ sphere) q ey) =ᶠ[nhds p]
      (fun q => fderiv ℝ G (sphere q) (dy q)) := by
    filter_upwards [hnear] with q hq
    rw [first_comp G q ey hq]
    simp [differential]
  have hD : DifferentiableAt ℝ (fderiv ℝ G) (sphere p) :=
    ((hG.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
  have hc : HasFDerivAt (𝕜:=ℝ) (fun q => fderiv ℝ G (sphere q))
      ((fderiv ℝ (fderiv ℝ G) (sphere p)).comp (differential p)) p :=
    hD.hasFDerivAt.comp p (sphere_hasFDerivAt p)
  have hd := (hc.clm_apply (dy_partials p).1.hasFDerivAt).fderiv
  rw [he.fderiv_eq,hd]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  rw [(dy_partials p).2]
  simp [differential]

/-- The actual ambient coordinate vectors used in the code's three derivatives. -/
def unit (i : Fin 3) : V := Pi.single i 1

theorem vector_expansion (v : V) : (∑ i,v i • unit i)=v := by
  ext j
  simp [unit,Finset.sum_apply,Pi.single_apply]

theorem linear_components (L : V →L[ℝ] ℝ) (v : V) : L v=∑ i,v i*L (unit i) := by
  conv_lhs => rw [←vector_expansion v]
  simp [map_sum,map_smul,smul_eq_mul]

theorem bilinear_components (H : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) :
    H u v=∑ i,∑ j,u i*v j*H (unit i) (unit j) := by
  conv_lhs => rw [←vector_expansion u,←vector_expansion v]
  simp only [map_sum,map_smul,smul_eq_mul,sum_apply,smul_apply,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem hessian_contraction (H : V →L[ℝ] V →L[ℝ] ℝ) (p : Plane) :
    H (dx p) (dx p)+H (dy p) (dy p)=
      roundCoefficient p*∑ i,∑ j,((if i=j then 1 else 0)-sphere p i*sphere p j)*H (unit i) (unit j) := by
  rw [bilinear_components,bilinear_components]
  calc
    _ = ∑ i,∑ j,(dx p i*dx p j+dy p i*dy p j)*H (unit i) (unit j) := by
      simp [add_mul,Finset.sum_add_distrib]
    _ = _ := by simp_rw [coordinate_gram]; simp [Finset.mul_sum,mul_assoc]

theorem drift_contraction (L : V →L[ℝ] ℝ) (p : Plane) :
    L (dxx p)+L (dyy p)= -2*roundCoefficient p*∑ i,sphere p i*L (unit i) := by
  rw [←map_add,coordinate_trace,map_smul,smul_eq_mul,linear_components]

/-- Analyst-sign ambient sphere formula, using genuine first and second derivatives.
This is the I-X X^T expression before separating diagonal and off-diagonal entries. -/
def ambientOperator (G : V → ℝ) (x : V) : ℝ :=
  (∑ i,∑ j,((if i=j then 1 else 0)-x i*x j)*
    fderiv ℝ (fderiv ℝ G) x (unit i) (unit j))-
    2*∑ i,x i*fderiv ℝ G x (unit i)

theorem flat_composition (G : V → ℝ) (p : Plane) (hG : ContDiffAt ℝ 2 G (sphere p)) :
    ThinPartConformalLaplacian.flatLaplacian (G ∘ sphere) p=
      -roundCoefficient p*ambientOperator G (sphere p) := by
  rw [ThinPartConformalLaplacian.flatLaplacian,second_comp_x G p hG,second_comp_y G p hG]
  have hh := hessian_contraction (fderiv ℝ (fderiv ℝ G) (sphere p)) p
  have hd := drift_contraction (fderiv ℝ G (sphere p)) p
  unfold ambientOperator
  nlinarith [hh,hd]

/-- The sign in the actual positive hyperbolic coordinate residual becomes a plus
inside its square, as in the source residual_integrand. -/
theorem residual_square (G : V → ℝ) (p : Plane) (hG : ContDiffAt ℝ 2 G (sphere p))
    (q sigma : ℝ) (hq : q≠0) :
    q*(ThinPartConformalLaplacian.flatLaplacian (G ∘ sphere) p/q-sigma*G (sphere p))^2=
      (roundCoefficient p*ambientOperator G (sphere p)+sigma*q*G (sphere p))^2/q := by
  rw [flat_composition G p hG]
  field_simp
  ring

/-- Exact ordered diagonal/off-diagonal form used by the residual source.
Its derivatives are actual ambient derivatives, not a symbolic-differentiation premise. -/
theorem ambientOperator_code (G : V → ℝ) (x : V) :
    ambientOperator G x=∑ i,((1-x i^2)*fderiv ℝ (fderiv ℝ G) x (unit i) (unit i)-
      2*x i*fderiv ℝ G x (unit i)-∑ j,if i≠j then
        x i*x j*fderiv ℝ (fderiv ℝ G) x (unit i) (unit j) else 0) := by
  simp [ambientOperator,Fin.sum_univ_succ,pow_two]
  ring

/-- At actual chamber points the source diagonal weights are precisely Q_i squared. -/
theorem ambientOperator_branch_code (G : V → ℝ) (p : Plane)
    (hp : p∈ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain) :
    ambientOperator G (sphere p)=∑ i,((ThinPartCertificateFactors.roots p i)^2*
      fderiv ℝ (fderiv ℝ G) (sphere p) (unit i) (unit i)-
      2*sphere p i*fderiv ℝ G (sphere p) (unit i)-∑ j,if i≠j then
        sphere p i*sphere p j*fderiv ℝ (fderiv ℝ G) (sphere p) (unit i) (unit j) else 0) := by
  rw [ambientOperator_code]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ThinPartCertificateFactors.roots,Real.sq_sqrt
    (by have h := ThinPartCertificateFactors.sphere_sq_lt p hp i; linarith)]

/-- The actual six-coordinate branch evaluation as a local ambient extension. -/
def ambientEval (F : V → V → ℝ) (x : V) : ℝ :=
  F x (fun i => Real.sqrt (1-x i^2))

theorem ambientEval_sphere (F : V → V → ℝ) :
    ambientEval F ∘ sphere=ThinPartCertificateFactors.evaluate F := rfl

/-- Every literal finite axial trial has actual local C2 admission on the open cube.
No ambient regularity premise is supplied for these functions. -/
theorem finite_ambient_contDiffAt {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (x : V)
    (hx : ∀ n,x n^2<1) :
    ContDiffAt ℝ 2 (ambientEval (fun P Q => ∑ l∈s,coef l*
      (P k^(2*a l+1)*(P i^2*P j^2)^(b l)*Q k^(c l : ℕ)*(Q i*Q j)^(d l : ℕ)))) x := by
  have hc (n : Fin 3) : ContDiffAt ℝ 2 (fun y : V => y n) x :=
    (ContinuousLinearMap.proj n : V →L[ℝ] ℝ).contDiff.contDiffAt
  have hr (n : Fin 3) : ContDiffAt ℝ 2 (fun y : V => Real.sqrt (1-y n^2)) x :=
    ((contDiffAt_const (c:=(1 : ℝ))).sub ((hc n).pow 2)).sqrt
      (by have hn := hx n; change 1-x n^2≠0; linarith)
  unfold ambientEval
  apply ContDiffAt.sum
  intro l hl
  exact (contDiffAt_const (c:=coef l)).mul
    (((((hc k).pow _).mul ((((hc i).pow 2).mul ((hc j).pow 2)).pow _)).mul
      ((hr k).pow _)).mul (((hr i).mul (hr j)).pow _))

theorem finite_trial_laplacian {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : Plane)
    (hp : p∈ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain) :
    let F := fun (P Q : V) => ∑ l∈s,coef l*
      (P k^(2*a l+1)*(P i^2*P j^2)^(b l)*Q k^(c l : ℕ)*(Q i*Q j)^(d l : ℕ))
    ThinPartConformalLaplacian.flatLaplacian (ThinPartCertificateFactors.evaluate F) p=
      -roundCoefficient p*ambientOperator (ambientEval F) (sphere p) := by
  dsimp only
  rw [←ambientEval_sphere]
  exact flat_composition _ p (finite_ambient_contDiffAt s coef a b c d i j k (sphere p)
    (ThinPartCertificateFactors.sphere_sq_lt p hp))

theorem finite_trial_residual {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : Plane)
    (hp : p∈ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain)
    (q sigma : ℝ) (hq : q≠0) :
    let F := fun (P Q : V) => ∑ l∈s,coef l*
      (P k^(2*a l+1)*(P i^2*P j^2)^(b l)*Q k^(c l : ℕ)*(Q i*Q j)^(d l : ℕ))
    q*(ThinPartConformalLaplacian.flatLaplacian (ThinPartCertificateFactors.evaluate F) p/q-
      sigma*ThinPartCertificateFactors.evaluate F p)^2=
      (roundCoefficient p*ambientOperator (ambientEval F) (sphere p)+
        sigma*q*ThinPartCertificateFactors.evaluate F p)^2/q := by
  dsimp only
  rw [←ambientEval_sphere]
  exact residual_square _ p (finite_ambient_contDiffAt s coef a b c d i j k (sphere p)
    (ThinPartCertificateFactors.sphere_sq_lt p hp)) q sigma hq

/-- Each actual sphere coordinate has analyst-sign round eigenvalue minus2. -/
theorem coordinate_operator (i : Fin 3) (x : V) :
    ambientOperator (fun y : V => y i) x= -2*x i := by
  have hf : fderiv ℝ (fun y : V => y i)=(fun _ => (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)) := by
    funext y
    exact (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).fderiv
  simp [ambientOperator,hf,unit,Pi.single_apply]

theorem coordinate_laplacian (i : Fin 3) (p : Plane) :
    ThinPartConformalLaplacian.flatLaplacian (fun q => sphere q i) p=
      2*roundCoefficient p*sphere p i := by
  have hc : ContDiffAt ℝ 2 (fun x : V => x i) (sphere p) :=
    (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff.contDiffAt
  have hh := flat_composition (fun x : V => x i) p hc
  rw [coordinate_operator] at hh
  change ThinPartConformalLaplacian.flatLaplacian (fun q => sphere q i) p=_ at hh
  linarith

theorem interior_model :
    let p : Plane := (1/4,1/8)
    ThinPartConformalLaplacian.flatLaplacian (fun q => sphere q 0) p=
      2*roundCoefficient p*sphere p 0 ∧
      0<ThinPartConformalLaplacian.flatLaplacian (fun q => sphere q 0) p := by
  dsimp only
  refine ⟨coordinate_laplacian 0 _,?_⟩
  rw [coordinate_laplacian,sphere_formula]
  norm_num [roundCoefficient,reciprocal,denominator]

end Bolza.ThinPartStereographicDerivatives
