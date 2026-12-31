/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCertificateFactors

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCertificateJets
open Set Topology Filter MeasureTheory
open ThinPartFermi (Plane)
open ThinPartGnomonicChamber ThinPartGnomonicJacobian ThinPartCertificateFactors
local notation "Jet" => ℝ × ℝ × ℝ
local notation "T" => ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain

/-- Actual value, s partial and theta partial divided by s at the same point. -/
def sample (f : Plane → ℝ) (p : Plane) : Jet :=
  (f p,fderiv ℝ f p (1,0),fderiv ℝ f p (0,1)/p.1)
/-- The real arithmetic of the source Jet.lift/add/neg/mul methods. -/
def lift (x : ℝ) : Jet := (x,0,0)
def add (x y : Jet) : Jet := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
def neg (x : Jet) : Jet := (-x.1,-x.2.1,-x.2.2)
def mul (x y : Jet) : Jet :=
  (x.1*y.1,x.2.1*y.1+x.1*y.2.1,x.2.2*y.1+x.1*y.2.2)
def quotient (x y : Jet) : Jet :=
  let q := x.1/y.1
  (q,(x.2.1-q*y.2.1)/y.1,(x.2.2-q*y.2.2)/y.1)
/-- The literal repeated multiplication in Jet.__pow__. -/
def power (x : Jet) : ℕ → Jet
  | 0 => lift 1
  | n+1 => mul (power x n) x
/-- The real positive-root specialization of Jet.sqrt and its _chain method. -/
def root (x : Jet) : Jet :=
  let r := Real.sqrt x.1
  (r,(1/(2*r))*x.2.1,(1/(2*r))*x.2.2)

theorem sample_lift (x : ℝ) (p : Plane) : sample (fun _ => x) p=lift x := by
  simp [sample,lift]

theorem sample_add (f g : Plane → ℝ) (p : Plane)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    sample (fun q => f q+g q) p=add (sample f p) (sample g p) := by
  simp [sample,add,fderiv_fun_add hf hg,add_div]

theorem sample_neg (f : Plane → ℝ) (p : Plane) :
    sample (fun q => -f q) p=neg (sample f p) := by
  simp [sample,neg,fderiv_fun_neg,neg_div]

theorem sample_mul (f g : Plane → ℝ) (p : Plane)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    sample (fun q => f q*g q) p=mul (sample f p) (sample g p) := by
  simp [sample,mul,fderiv_fun_mul hf hg,
    add_apply,smul_apply,smul_eq_mul]
  constructor <;> ring

theorem sample_power (f : Plane → ℝ) (p : Plane)
    (hf : DifferentiableAt ℝ f p) (n : ℕ) :
    sample (fun q => f q^n) p=power (sample f p) n := by
  induction n with
  | zero => simpa [power] using sample_lift 1 p
  | succ n ih =>
    rw [show (fun q => f q^(n+1))=(fun q => f q^n*f q) by funext q; rw [pow_succ]]
    rw [sample_mul _ _ p (hf.fun_pow n) hf,ih,power]

theorem sample_root (f : Plane → ℝ) (p : Plane)
    (hf : DifferentiableAt ℝ f p) (hn : f p≠0) :
    sample (fun q => Real.sqrt (f q)) p=root (sample f p) := by
  simp [sample,root,(hf.hasFDerivAt.sqrt hn).fderiv,
    smul_apply,smul_eq_mul]
  ring

theorem sample_quotient (f g : Plane → ℝ) (p : Plane)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hn : g p≠0) :
    sample (fun q => f q/g q) p=quotient (sample f p) (sample g p) := by
  have hi : HasFDerivAt (fun q => (g q)⁻¹) (-(g p^2)⁻¹ • fderiv ℝ g p) p :=
    (hasDerivAt_inv hn).comp_hasFDerivAt p hg.hasFDerivAt
  have hd := (hf.hasFDerivAt.fun_mul hi).fderiv
  have he : (fun q => f q/g q)=(fun q => f q*(g q)⁻¹) := by
    funext q; exact div_eq_mul_inv _ _
  simp only [sample,quotient,he,hd,add_apply,
    smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,one_apply_eq_self]
  apply Prod.ext
  · exact div_eq_mul_inv _ _
  · apply Prod.ext <;> dsimp <;> ring

/-- Mathematical Jet addition of a finite coefficient list. -/
def sum {ι : Type*} (s : Finset ι) (J : ι → Jet) : Jet :=
  (∑ i∈s,(J i).1,∑ i∈s,(J i).2.1,∑ i∈s,(J i).2.2)

theorem sample_sum {ι : Type*} (s : Finset ι) (f : ι → Plane → ℝ) (p : Plane)
    (hf : ∀ i∈s,DifferentiableAt ℝ (f i) p) :
    sample (fun q => ∑ i∈s,f i q) p=sum s (fun i => sample (f i) p) := by
  have hd := (HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt).fderiv
  simp [sample,sum,hd,sum_apply,Finset.sum_div]

/-- Exact multiplication order in component(), including the two Boolean powers. -/
def axial (a b : ℕ) (c d : Fin 2) (i j k : Fin 3) (P Q : Fin 3 → Jet) : Jet :=
  mul (mul (mul (power (P k) (2*a+1))
    (power (mul (mul (mul (P i) (P i)) (P j)) (P j)) b)) (power (Q k) c))
    (power (mul (Q i) (Q j)) d)

/-- The two source if-flags exactly agree with multiplication by Boolean powers. -/
theorem flag_mul (x y : Jet) (c : Fin 2) :
    mul x (power y c)=(if c=0 then x else mul x y) := by
  fin_cases c <;> simp [power,mul,lift]

theorem axial_flags (a b : ℕ) (c d : Fin 2) (i j k : Fin 3) (P Q : Fin 3 → Jet) :
    axial a b c d i j k P Q=
      let base := mul (power (P k) (2*a+1))
        (power (mul (mul (mul (P i) (P i)) (P j)) (P j)) b)
      let withC := if c=0 then base else mul base (Q k)
      if d=0 then withC else mul withC (mul (Q i) (Q j)) := by
  simp only [axial,flag_mul]

theorem sample_axial (a b : ℕ) (c d : Fin 2) (i j k : Fin 3)
    (P Q : Fin 3 → Plane → ℝ) (p : Plane)
    (hP : ∀ l,DifferentiableAt ℝ (P l) p) (hQ : ∀ l,DifferentiableAt ℝ (Q l) p) :
    sample (fun q => P k q^(2*a+1)*(P i q*P i q*P j q*P j q)^b*
      Q k q^(c : ℕ)*(Q i q*Q j q)^(d : ℕ)) p=
      axial a b c d i j k (fun l => sample (P l) p) (fun l => sample (Q l) p) := by
  have hh := (((hP i).fun_mul (hP i)).fun_mul (hP j)).fun_mul (hP j)
  rw [sample_mul _ _ p ((((hP k).fun_pow _).fun_mul (hh.fun_pow _)).fun_mul ((hQ k).fun_pow _))
      (((hQ i).fun_mul (hQ j)).fun_pow _),
    sample_mul _ _ p (((hP k).fun_pow _).fun_mul (hh.fun_pow _)) ((hQ k).fun_pow _),
    sample_mul _ _ p ((hP k).fun_pow _) (hh.fun_pow _)]
  rw [sample_power _ p (hP k),sample_power _ p hh,sample_power _ p (hQ k),
    sample_power _ p ((hQ i).fun_mul (hQ j)),sample_mul _ _ p (hQ i) (hQ j),
    sample_mul _ _ p (((hP i).fun_mul (hP i)).fun_mul (hP j)) (hP j),
    sample_mul _ _ p ((hP i).fun_mul (hP i)) (hP j),sample_mul _ _ p (hP i) (hP i)]
  rfl

/-- Actual differentiability of the literal code inputs is derived by local equality. -/
theorem codeSphere_differentiable (p : Plane) (hp : p∈rectangle) (i : Fin 3) :
    DifferentiableAt ℝ (fun q => codeSphere q i) p := by
  apply ((sphere_differentiable (point p) i).comp p
    (point_hasFDerivAt p hp).differentiableAt).congr_of_eventuallyEq
  filter_upwards [rectangle_open.mem_nhds hp] with q hq
  exact congrFun (sphere_point q hq).symm i

theorem codeRoots_differentiable (p : Plane) (hp : p∈rectangle) (i : Fin 3) :
    DifferentiableAt ℝ (fun q => codeRoots q i) p := by
  have hz : point p∈T := by rw [←point_image]; exact mem_image_of_mem _ hp
  apply ((roots_differentiable (point p) hz i).comp p
    (point_hasFDerivAt p hp).differentiableAt).congr_of_eventuallyEq
  filter_upwards [rectangle_open.mem_nhds hp] with q hq
  exact congrFun (roots_point q hq).symm i

/-- Jet locality uses both the actual value and actual derivative germs. -/
theorem sample_congr (f g : Plane → ℝ) (p : Plane) (he : f =ᶠ[nhds p] g) :
    sample f p=sample g p := by
  simp only [sample,he.eq_of_nhds,he.fderiv_eq]

theorem sample_fst (p : Plane) : sample (fun q : Plane => q.1) p=(p.1,1,0) := by
  simp [sample,fderiv_fst]

theorem sample_cos (p : Plane) :
    sample (fun q : Plane => Real.cos q.2) p=(Real.cos p.2,0,-Real.sin p.2/p.1) := by
  have hd : HasFDerivAt (fun q : Plane => Real.cos q.2)
      (-Real.sin p.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (p:=p))
  simp [sample,hd.fderiv]

def radius (p : Plane) : ℝ := p.1/Real.cos p.2

theorem radius_differentiable (p : Plane) (hp : p∈rectangle) :
    DifferentiableAt ℝ radius p := by
  exact differentiable_fst.differentiableAt.fun_mul
    (((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (p:=p))).differentiableAt.inv
      (cos_pos p hp).ne')

theorem sample_radius (p : Plane) (hp : p∈rectangle) :
    sample radius p=(radius p,1/Real.cos p.2,Real.tan p.2/Real.cos p.2) := by
  change sample (fun q : Plane => q.1/Real.cos q.2) p=_
  rw [sample_quotient (fun q : Plane => q.1) (fun q : Plane => Real.cos q.2) p differentiable_fst.differentiableAt
    ((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (p:=p))).differentiableAt
    (cos_pos p hp).ne',sample_fst,sample_cos]
  simp only [quotient,radius,Real.tan_eq_sin_div_cos]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> dsimp <;> field_simp [hp.1.1.ne',(cos_pos p hp).ne'] <;> ring

theorem sample_squareRoot (f : Plane → ℝ) (p : Plane) (hf : DifferentiableAt ℝ f p) :
    sample (fun q => Real.sqrt (1+f q^2)) p=
      (Real.sqrt (1+f p^2),f p*(sample f p).2.1/Real.sqrt (1+f p^2),
        f p*(sample f p).2.2/Real.sqrt (1+f p^2)) := by
  rw [sample_root _ p ((differentiableAt_const (1 : ℝ)).fun_add (hf.fun_pow 2))
    (by positivity),sample_add _ _ p (differentiableAt_const _) (hf.fun_pow 2),
    sample_lift,sample_power _ p hf]
  simp [power,root,add,mul,lift,sample]
  constructor <;> (try ring) <;> simp

theorem height_differentiable (p : Plane) (hp : p∈rectangle) :
    DifferentiableAt ℝ (fun q => H (polarPlane q)) p := by
  apply (((differentiableAt_const (1 : ℝ)).fun_add ((radius_differentiable p hp).fun_pow 2)).sqrt
    (by positivity)).congr_of_eventuallyEq
  filter_upwards [rectangle_open.mem_nhds hp] with q hq
  exact H_polar q hq

theorem sample_height (p : Plane) (hp : p∈rectangle) :
    sample (fun q => H (polarPlane q)) p=
      (H (polarPlane p),radius p/(Real.cos p.2*H (polarPlane p)),
        radius p*Real.tan p.2/(Real.cos p.2*H (polarPlane p))) := by
  have he : (fun q => H (polarPlane q)) =ᶠ[nhds p] (fun q => Real.sqrt (1+radius q^2)) := by
    filter_upwards [rectangle_open.mem_nhds hp] with q hq
    exact H_polar q hq
  rw [sample_congr _ _ p he,sample_squareRoot radius p (radius_differentiable p hp),sample_radius p hp]
  change (Real.sqrt (1+radius p^2),_,_) = _
  rw [show Real.sqrt (1+radius p^2)=H (polarPlane p) from (H_polar p hp).symm]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> dsimp <;> ring

theorem sample_v (p : Plane) (hp : p∈rectangle) :
    sample (fun q : Plane => q.1*Real.tan q.2) p=
      (p.1*Real.tan p.2,Real.tan p.2,1/Real.cos p.2^2) := by
  have ht : HasFDerivAt (fun q : Plane => Real.tan q.2)
      ((1/Real.cos p.2^2) • (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (Real.hasDerivAt_tan (cos_pos p hp).ne').comp_hasFDerivAt p (hasFDerivAt_snd (p:=p))
  have hd := (hasFDerivAt_fst (p:=p)).fun_mul ht
  simp [sample,hd.fderiv,hp.1.1.ne']

/-- The three literal hand-written sphere Jets from coordinates_scaled. -/
def scaledSphere (p : Plane) : Fin 3 → Jet :=
  let h := H (polarPlane p)
  let ns := radius p/(Real.cos p.2*h)
  let nt := radius p*Real.tan p.2/(Real.cos p.2*h)
  ![(p.1/h,1/h-p.1*ns/h^2,-p.1*nt/h^2),
    (p.1*Real.tan p.2/h,Real.tan p.2/h-p.1*Real.tan p.2*ns/h^2,
      1/(Real.cos p.2^2*h)-p.1*Real.tan p.2*nt/h^2),
    (1/h,-ns/h^2,-nt/h^2)]

/-- The three literal hand-written square-root Jets from coordinates_scaled. -/
def scaledRoots (p : Plane) : Fin 3 → Jet :=
  let h := H (polarPlane p)
  let ns := radius p/(Real.cos p.2*h)
  let nt := radius p*Real.tan p.2/(Real.cos p.2*h)
  let v := p.1*Real.tan p.2
  let w := Real.sqrt (1+v^2)
  let vroot := Real.sqrt (1+p.1^2)
  ![(w/h,(v*Real.tan p.2/w)/h-w*ns/h^2,
      (v/(Real.cos p.2^2*w))/h-w*nt/h^2),
    (vroot/h,p.1/(vroot*h)-vroot*ns/h^2,-vroot*nt/h^2),
    (radius p/h,1/(Real.cos p.2*h)-radius p*ns/h^2,
      Real.tan p.2/(Real.cos p.2*h)-radius p*nt/h^2)]

theorem scaledSphere_sample (p : Plane) (hp : p∈rectangle) :
    scaledSphere p=(fun i => sample (fun q => codeSphere q i) p) := by
  have hH := height_differentiable p hp
  have hn := (H_pos (polarPlane p)).ne'
  have hV : DifferentiableAt ℝ (fun q : Plane => q.1*Real.tan q.2) p :=
    differentiable_fst.differentiableAt.fun_mul
      ((Real.hasDerivAt_tan (cos_pos p hp).ne').comp_hasFDerivAt p (hasFDerivAt_snd (p:=p))).differentiableAt
  funext i
  symm
  fin_cases i
  · change sample (fun q : Plane => q.1/H (polarPlane q)) p=_
    rw [sample_quotient _ _ p differentiable_fst.differentiableAt hH hn,sample_fst,sample_height p hp]
    simp only [scaledSphere,quotient]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> dsimp <;> ring
  · change sample (fun q : Plane => (q.1*Real.tan q.2)/H (polarPlane q)) p=_
    rw [sample_quotient _ _ p hV hH hn,sample_v p hp,sample_height p hp]
    simp only [scaledSphere,quotient]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> dsimp <;> ring
  · change sample (fun q : Plane => 1/H (polarPlane q)) p=_
    rw [sample_quotient _ _ p (differentiableAt_const _) hH hn,sample_lift,sample_height p hp]
    simp only [scaledSphere,quotient,lift]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> dsimp <;> ring

theorem scaledRoots_sample (p : Plane) (hp : p∈rectangle) :
    scaledRoots p=(fun i => sample (fun q => codeRoots q i) p) := by
  have hH := height_differentiable p hp
  have hn := (H_pos (polarPlane p)).ne'
  have hV : DifferentiableAt ℝ (fun q : Plane => q.1*Real.tan q.2) p :=
    differentiable_fst.differentiableAt.fun_mul
      ((Real.hasDerivAt_tan (cos_pos p hp).ne').comp_hasFDerivAt p (hasFDerivAt_snd (p:=p))).differentiableAt
  have hW := ((differentiableAt_const (1 : ℝ)).fun_add (hV.fun_pow 2)).sqrt (by positivity)
  have hU : DifferentiableAt ℝ (fun q : Plane => Real.sqrt (1+q.1^2)) p :=
    ((differentiableAt_const (1 : ℝ)).fun_add
      (differentiable_fst.differentiableAt.fun_pow 2)).sqrt (by positivity)
  funext i
  symm
  fin_cases i
  · change sample (fun q : Plane => Real.sqrt (1+(q.1*Real.tan q.2)^2)/H (polarPlane q)) p=_
    rw [sample_quotient _ _ p hW hH hn,sample_squareRoot _ p hV,sample_v p hp,sample_height p hp]
    simp only [scaledRoots,quotient]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> dsimp <;> ring
  · change sample (fun q : Plane => Real.sqrt (1+q.1^2)/H (polarPlane q)) p=_
    rw [sample_quotient _ _ p hU hH hn,sample_squareRoot _ p differentiable_fst.differentiableAt,
      sample_fst,sample_height p hp]
    simp only [scaledRoots,quotient]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> dsimp <;> ring
  · change sample (fun q : Plane => radius q/H (polarPlane q)) p=_
    rw [sample_quotient _ _ p (radius_differentiable p hp) hH hn,sample_radius p hp,sample_height p hp]
    simp only [scaledRoots,quotient]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> dsimp <;> ring

/-- Execute the source finite coefficient/axial Jet arithmetic with actual inputs. -/
def trial {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : Plane) : Jet :=
  sum s (fun l => mul (axial (a l) (b l) (c l) (d l) i j k
    (fun n => sample (fun q => codeSphere q n) p)
    (fun n => sample (fun q => codeRoots q n) p)) (lift (coef l)))

theorem trial_sample {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : Plane) (hp : p∈rectangle) :
    let F := fun (P Q : Fin 3 → ℝ) => ∑ l∈s,coef l*
      (P k^(2*a l+1)*(P i^2*P j^2)^(b l)*Q k^(c l : ℕ)*(Q i*Q j)^(d l : ℕ))
    trial s coef a b c d i j k p=sample (codeEvaluate F) p := by
  dsimp only
  have hP := codeSphere_differentiable p hp
  have hQ := codeRoots_differentiable p hp
  have hg (l : ι) : DifferentiableAt ℝ (fun q =>
      codeSphere q k^(2*a l+1)*(codeSphere q i*codeSphere q i*codeSphere q j*codeSphere q j)^(b l)*
      codeRoots q k^(c l : ℕ)*(codeRoots q i*codeRoots q j)^(d l : ℕ)) p :=
    ((((hP k).fun_pow _).fun_mul (((((hP i).fun_mul (hP i)).fun_mul (hP j)).fun_mul (hP j)).fun_pow _)).mul
      ((hQ k).fun_pow _)).fun_mul (((hQ i).fun_mul (hQ j)).fun_pow _)
  have he : codeEvaluate (fun P Q => ∑ l∈s,coef l*
      (P k^(2*a l+1)*(P i^2*P j^2)^(b l)*Q k^(c l : ℕ)*(Q i*Q j)^(d l : ℕ)))=
      (fun q => ∑ l∈s,(codeSphere q k^(2*a l+1)*
        (codeSphere q i*codeSphere q i*codeSphere q j*codeSphere q j)^(b l)*
        codeRoots q k^(c l : ℕ)*(codeRoots q i*codeRoots q j)^(d l : ℕ))*coef l) := by
    funext q
    apply Finset.sum_congr rfl
    intro l hl
    simp [codeEvaluate,pow_two,mul_assoc,mul_comm,mul_left_comm]
  rw [he,sample_sum s _ p (fun l hl => (hg l).fun_mul (differentiableAt_const _))]
  unfold trial
  apply congrArg (sum s)
  funext l
  rw [sample_mul _ _ p (hg l) (differentiableAt_const _),sample_lift,
    sample_axial _ _ _ _ i j k _ _ p hP hQ]

/-- The exact scaled stiffness expression accepts the Jet theta slot directly. -/
def stiffness (p : Plane) (J : Jet) : ℂ :=
  -(p.1/ThinPartCertificateEnergy.ell p : ℝ)*
    ((J.2.1 : ℂ)*star (ThinPartCertificateEnergy.thetaFactor p)-
      (ThinPartCertificateEnergy.ell p*J.2.2 : ℝ))*
    ((ThinPartCertificateEnergy.ell p*J.2.2 : ℝ)-
      ThinPartCertificateEnergy.thetaFactor p*(J.2.1 : ℂ))

theorem trial_energy {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) :
    let F := fun (P Q : Fin 3 → ℝ) => ∑ l∈s,coef l*
      (P k^(2*a l+1)*(P i^2*P j^2)^(b l)*Q k^(c l : ℕ)*(Q i*Q j)^(d l : ℕ))
    (∫ z in T,(fderiv ℝ (evaluate F) z (1,0))^2+(fderiv ℝ (evaluate F) z (0,1))^2)=
      ∫ p in rectangle,(stiffness p (trial s coef a b c d i j k p)).re := by
  dsimp only
  rw [finite_axial_dirichlet s coef a b c d i j k]
  apply setIntegral_congr_fun rectangle_open.measurableSet
  intro p hp
  dsimp only
  rw [trial_sample s coef a b c d i j k p hp]
  rfl

/-- Run the finite source arithmetic on its six explicit scaled coordinate Jets. -/
def codeTrial {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : Plane) : Jet :=
  sum s (fun l => mul (axial (a l) (b l) (c l) (d l) i j k
    (scaledSphere p) (scaledRoots p)) (lift (coef l)))

theorem codeTrial_eq {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : Plane) (hp : p∈rectangle) :
    codeTrial s coef a b c d i j k p=trial s coef a b c d i j k p := by
  rw [codeTrial,scaledSphere_sample p hp,scaledRoots_sample p hp]
  rfl

theorem codeTrial_energy {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) :
    let F := fun (P Q : Fin 3 → ℝ) => ∑ l∈s,coef l*
      (P k^(2*a l+1)*(P i^2*P j^2)^(b l)*Q k^(c l : ℕ)*(Q i*Q j)^(d l : ℕ))
    (∫ z in T,(fderiv ℝ (evaluate F) z (1,0))^2+(fderiv ℝ (evaluate F) z (0,1))^2)=
      ∫ p in rectangle,(stiffness p (codeTrial s coef a b c d i j k p)).re := by
  dsimp only
  rw [trial_energy s coef a b c d i j k]
  apply setIntegral_congr_fun rectangle_open.measurableSet
  intro p hp
  dsimp only
  rw [codeTrial_eq s coef a b c d i j k p hp]

/-- Nonzero theta and s derivatives distinguish scaling at a genuine chamber point. -/
theorem interior_model :
    let p := unpolar (unproject (⟨1/4,1/8⟩ : ℂ))
    sample (fun q : Plane => q.1*q.2) p=(p.1*p.2,p.2,1) ∧ 0<p.1 := by
  dsimp only
  let p := unpolar (unproject (⟨1/4,1/8⟩ : ℂ))
  change sample (fun q : Plane => q.1*q.2) p=(p.1*p.2,p.2,1) ∧ 0<p.1
  have hp : p∈rectangle := ThinPartGnomonicChamber.interior_model.1
  constructor
  · rw [sample_mul _ _ p differentiable_fst.differentiableAt differentiable_snd.differentiableAt]
    simp [sample,mul,fderiv_fst,fderiv_snd,hp.1.1.ne']
  · exact hp.1.1

end Bolza.ThinPartCertificateJets
