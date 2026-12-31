/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartStereographicDerivatives

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartBranchDifferentiation
open Set Topology Filter MeasureTheory
open ThinPartCoordinateChambers (V)
open ThinPartStereographicDerivatives (unit)
local notation "W" => V × V

/-- The open cube where all three actual branch factors are positive. -/
def cube : Set V := {x | ∀ i,x i^2<1}
def branch (x : V) : V := fun i => Real.sqrt (1-x i^2)
def embed (x : V) : W := (x,branch x)

/-- The literal six-variable source differential rule, with actual partial derivatives
in the independent P and Q variables. No symbolic interpreter is assumed. -/
def D (i : Fin 3) (F : W → ℝ) (z : W) : ℝ :=
  fderiv ℝ F z (unit i,0)-fderiv ℝ F z (0,unit i)*z.1 i/z.2 i

def branchDifferential (x : V) : V →L[ℝ] V :=
  ContinuousLinearMap.pi (fun i => (-x i/branch x i) • ContinuousLinearMap.proj i)
def embedDifferential (x : V) : V →L[ℝ] W :=
  (ContinuousLinearMap.id ℝ V).prod (branchDifferential x)

theorem cube_open : IsOpen cube := by
  have he : cube=⋂ i : Fin 3,{x : V | x i^2<1} := by ext x; simp [cube]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt ((continuous_apply i).pow 2) continuous_const

theorem branch_pos (x : V) (hx : x∈cube) (i : Fin 3) : 0<branch x i := by
  apply Real.sqrt_pos.2
  have h := hx i
  linarith

theorem branch_sq (x : V) (hx : x∈cube) (i : Fin 3) : branch x i^2=1-x i^2 :=
  Real.sq_sqrt (by have h := hx i; linarith)

theorem branch_hasFDerivAt (x : V) (hx : x∈cube) :
    HasFDerivAt (𝕜:=ℝ) branch (branchDifferential x) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  have h := (((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.fun_mul
    (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt).const_sub 1).sqrt
      (by have hi := hx i; change 1-x i*x i≠0; nlinarith)
  have he : (fun y : V => Real.sqrt (1-y i^2))=(fun y => Real.sqrt (1-y i*y i)) := by
    funext y; simp [pow_two]
  change HasFDerivAt (𝕜:=ℝ) (fun y : V => Real.sqrt (1-y i^2)) _ x
  rw [he]
  convert h using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [branchDifferential,branch,smul_apply,smul_eq_mul]
  simp only [pow_two]
  ring

theorem embed_hasFDerivAt (x : V) (hx : x∈cube) :
    HasFDerivAt (𝕜:=ℝ) embed (embedDifferential x) x :=
  (hasFDerivAt_id x).prodMk (branch_hasFDerivAt x hx)

theorem embed_contDiffAt (x : V) (hx : x∈cube) : ContDiffAt ℝ 2 embed x := by
  apply contDiffAt_id.prodMk
  apply contDiffAt_pi.mpr
  intro i
  exact ((contDiffAt_const (c:=(1 : ℝ))).sub
    ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff.contDiffAt.pow 2)).sqrt
      (by have hi := hx i; change 1-x i^2≠0; linarith)

theorem embedDifferential_unit (x : V) (i : Fin 3) :
    embedDifferential x (unit i)=(unit i,(-x i/branch x i) • unit i) := by
  apply Prod.ext
  · rfl
  · ext j
    by_cases h : i=j
    · subst j; simp [embedDifferential,branchDifferential,unit,Pi.single_apply]
    · simp [embedDifferential,branchDifferential,unit,Pi.single_apply,h,Ne.symm h]

/-- One source D is the actual derivative after positive-root substitution. -/
theorem first_D (F : W → ℝ) (x : V) (hx : x∈cube)
    (hF : DifferentiableAt ℝ F (embed x)) (i : Fin 3) :
    fderiv ℝ (F ∘ embed) x (unit i)=D i F (embed x) := by
  rw [(hF.hasFDerivAt.comp x (embed_hasFDerivAt x hx)).fderiv]
  simp only [ContinuousLinearMap.comp_apply,embedDifferential_unit]
  have he : (unit i,(-x i/branch x i) • unit i)=
      (unit i,(0 : V))+(-x i/branch x i) • ((0 : V),unit i) := by simp
  rw [he,map_add,map_smul]
  simp [D,embed,smul_eq_mul]
  ring

/-- Actual C2 admission in six independent variables gives differentiability of
one D expression wherever its Q denominator is nonzero. -/
theorem D_differentiableAt (F : W → ℝ) (z : W) (i : Fin 3)
    (hF : ContDiffAt ℝ 2 F z) (hQ : z.2 i≠0) : DifferentiableAt ℝ (D i F) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hP : DifferentiableAt ℝ (fun y : W => y.1 i) z :=
    (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).differentiableAt.comp z differentiableAt_fst
  have hQd : DifferentiableAt ℝ (fun y : W => y.2 i) z :=
    (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).differentiableAt.comp z differentiableAt_snd
  unfold D
  simp only [div_eq_mul_inv]
  exact (hD.clm_apply (differentiableAt_const (unit i,(0 : V)))).fun_sub
    (((hD.clm_apply (differentiableAt_const ((0 : V),unit i))).fun_mul hP).fun_mul (hQd.inv hQ))

/-- Applying D twice is the actual ordered Hessian entry. The first-D equality
holds in a neighborhood, not merely at the point where it is differentiated. -/
theorem second_D (F : W → ℝ) (x : V) (hx : x∈cube)
    (hF : ContDiffAt ℝ 2 F (embed x)) (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ (F ∘ embed)) x (unit i) (unit j)=D i (D j F) (embed x) := by
  have hG : ContDiffAt ℝ 2 (F ∘ embed) x := hF.comp x (embed_contDiffAt x hx)
  have hDG : DifferentiableAt ℝ (fderiv ℝ (F ∘ embed)) x :=
    (hG.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have ha := (hDG.hasFDerivAt.clm_apply
    (hasFDerivAt_const (unit j) x)).fderiv
  have hh := (embed_hasFDerivAt x hx).continuousAt.eventually
    (hF.eventually (by norm_num))
  have he : (fun y => fderiv ℝ (F ∘ embed) y (unit j)) =ᶠ[nhds x]
      ((D j F) ∘ embed) := by
    filter_upwards [cube_open.mem_nhds hx,hh] with y hy hFy
    exact first_D F y hy (hFy.differentiableAt (by norm_num)) j
  have hf := first_D (D j F) x hx
    (D_differentiableAt F (embed x) j hF (branch_pos x hx j).ne') i
  rw [←he.fderiv_eq] at hf
  rw [ha] at hf
  simpa using hf


/-- The source ordered spherical expression in the six independent variables. -/
def sourceOperator (F : W → ℝ) (z : W) : ℝ :=
  ∑ i,(z.2 i^2*D i (D i F) z-2*z.1 i*D i F z-
    ∑ j,if i≠j then z.1 i*z.1 j*D i (D j F) z else 0)

/-- The six-variable rule gives exactly the actual ambient spherical operator,
including its ordered mixed derivatives and the actual positive-root weights. -/
theorem sourceOperator_eq (F : W → ℝ) (x : V) (hx : x∈cube)
    (hF : ContDiffAt ℝ 2 F (embed x)) :
    sourceOperator F (embed x)=
      ThinPartStereographicDerivatives.ambientOperator (F ∘ embed) x := by
  rw [ThinPartStereographicDerivatives.ambientOperator_code]
  unfold sourceOperator
  apply Finset.sum_congr rfl
  intro i hi
  rw [first_D F x hx (hF.differentiableAt (by norm_num)) i,second_D F x hx hF i i]
  simp only [embed]
  rw [branch_sq x hx i]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [second_D F x hx hF i j]
  rfl

/-- Root substitution is literally the retained ambient evaluation, without a
second definition of the compact-curve trial. -/
theorem evaluation_eq (F : V → V → ℝ) :
    (fun z : W => F z.1 z.2) ∘ embed=ThinPartStereographicDerivatives.ambientEval F := rfl

theorem sphere_mem_cube (p : ThinPartFermi.Plane)
    (hp : p∈ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain) :
    ThinPartCertificateFactors.sphere p∈cube :=
  ThinPartCertificateFactors.sphere_sq_lt p hp

/-- Actual local C2 admission for a polynomial in all six independent variables.
In particular, no regularity hypothesis is needed for the finite axial formulas. -/
theorem finite_six_contDiff {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) :
    ContDiff ℝ 2 (fun z : W => ∑ l∈s,coef l*
      (z.1 k^(2*a l+1)*(z.1 i^2*z.1 j^2)^(b l)*z.2 k^(c l : ℕ)*
        (z.2 i*z.2 j)^(d l : ℕ))) := by
  have hP (n : Fin 3) : ContDiff ℝ 2 (fun z : W => z.1 n) :=
    (ContinuousLinearMap.proj n : V →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hQ (n : Fin 3) : ContDiff ℝ 2 (fun z : W => z.2 n) :=
    (ContinuousLinearMap.proj n : V →L[ℝ] ℝ).contDiff.comp contDiff_snd
  apply ContDiff.sum
  intro l hl
  exact (contDiff_const (c:=coef l)).mul
    (((((hP k).pow _).mul ((((hP i).pow 2).mul ((hP j).pow 2)).pow _)).mul
      ((hQ k).pow _)).mul (((hQ i).mul (hQ j)).pow _))

/-- The literal source D expression is the actual planar Laplacian after the
already proved stereographic substitution. The project positive sign is explicit. -/
theorem source_laplacian (F : W → ℝ) (p : ThinPartFermi.Plane)
    (hp : p∈ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain)
    (hF : ContDiffAt ℝ 2 F (embed (ThinPartCertificateFactors.sphere p))) :
    ThinPartConformalLaplacian.flatLaplacian
      (F ∘ embed ∘ ThinPartCertificateFactors.sphere) p=
      -ThinPartStereographicDerivatives.roundCoefficient p*
        sourceOperator F (embed (ThinPartCertificateFactors.sphere p)) := by
  rw [sourceOperator_eq F _ (sphere_mem_cube p hp) hF]
  exact ThinPartStereographicDerivatives.flat_composition (F ∘ embed) p
    (hF.comp _ (embed_contDiffAt _ (sphere_mem_cube p hp)))

theorem source_residual (F : W → ℝ) (p : ThinPartFermi.Plane)
    (hp : p∈ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain)
    (hF : ContDiffAt ℝ 2 F (embed (ThinPartCertificateFactors.sphere p)))
    (q sigma : ℝ) (hq : q≠0) :
    q*(ThinPartConformalLaplacian.flatLaplacian
      (F ∘ embed ∘ ThinPartCertificateFactors.sphere) p/q-
      sigma*F (embed (ThinPartCertificateFactors.sphere p)))^2=
      (ThinPartStereographicDerivatives.roundCoefficient p*
        sourceOperator F (embed (ThinPartCertificateFactors.sphere p))+
        sigma*q*F (embed (ThinPartCertificateFactors.sphere p)))^2/q := by
  rw [source_laplacian F p hp hF]
  field_simp
  ring

theorem finite_source_laplacian {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : ThinPartFermi.Plane)
    (hp : p∈ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain) :
    let F := fun (P Q : V) => ∑ l∈s,coef l*
      (P k^(2*a l+1)*(P i^2*P j^2)^(b l)*Q k^(c l : ℕ)*(Q i*Q j)^(d l : ℕ))
    ThinPartConformalLaplacian.flatLaplacian (ThinPartCertificateFactors.evaluate F) p=
      -ThinPartStereographicDerivatives.roundCoefficient p*
        sourceOperator (fun z : W => F z.1 z.2) (embed (ThinPartCertificateFactors.sphere p)) := by
  dsimp only
  exact source_laplacian _ p hp (finite_six_contDiff s coef a b c d i j k).contDiffAt

theorem finite_source_residual {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : ThinPartFermi.Plane)
    (hp : p∈ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain)
    (q sigma : ℝ) (hq : q≠0) :
    let F := fun (P Q : V) => ∑ l∈s,coef l*
      (P k^(2*a l+1)*(P i^2*P j^2)^(b l)*Q k^(c l : ℕ)*(Q i*Q j)^(d l : ℕ))
    q*(ThinPartConformalLaplacian.flatLaplacian (ThinPartCertificateFactors.evaluate F) p/q-
      sigma*ThinPartCertificateFactors.evaluate F p)^2=
      (ThinPartStereographicDerivatives.roundCoefficient p*
        sourceOperator (fun z : W => F z.1 z.2) (embed (ThinPartCertificateFactors.sphere p))+
        sigma*q*ThinPartCertificateFactors.evaluate F p)^2/q := by
  dsimp only
  exact source_residual _ p hp (finite_six_contDiff s coef a b c d i j k).contDiffAt q sigma hq

/-- A genuine branch-bearing function tests the signs and the Q denominator. -/
theorem D_root_coordinate (i : Fin 3) (z : W) :
    D i (fun y : W => y.2 i) z= -z.1 i/z.2 i := by
  have hd : fderiv ℝ (fun y : W => y.2 i) z=
      (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ V V) :=
    ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp z hasFDerivAt_snd).fderiv
  simp [D,hd,unit,Pi.single_apply,neg_div]

theorem second_root_coordinate (i : Fin 3) (x : V) (hx : x∈cube) :
    D i (D i (fun y : W => y.2 i)) (embed x)= -1/(branch x i)^3 := by
  have he : D i (fun y : W => y.2 i)=(fun z : W => -z.1 i/z.2 i) := by
    funext z; exact D_root_coordinate i z
  rw [he]
  have hP := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp
    (embed x) (hasFDerivAt_fst (𝕜:=ℝ) (E:=V) (F:=V))
  have hQ := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp
    (embed x) (hasFDerivAt_snd (𝕜:=ℝ) (E:=V) (F:=V))
  have hh := (hP.neg).fun_mul ((hasDerivAt_inv (branch_pos x hx i).ne').comp_hasFDerivAt (embed x) hQ)
  have heq : (fun z : W => -z.1 i/z.2 i)=(fun z : W => -z.1 i*(z.2 i)⁻¹) := by
    funext z; rw [div_eq_mul_inv]
  rw [heq]
  unfold D
  have hf := hh.fderiv
  change fderiv ℝ (fun z : W => -z.1 i*(z.2 i)⁻¹) (embed x)=_ at hf
  rw [hf]
  simp [embed,unit,Pi.single_apply,smul_eq_mul]
  have hb := branch_sq x hx i
  have hn := (branch_pos x hx i).ne'
  field_simp
  nlinarith

/-- Actual parameters give a strictly negative second derivative of a positive
square-root branch, rather than a constant or an empty finite-family model. -/
theorem interior_model :
    let p : ThinPartFermi.Plane := (1/4,1/8)
    let x := ThinPartCertificateFactors.sphere p
    x∈cube ∧ 0<branch x 0 ∧
      D 0 (D 0 (fun y : W => y.2 0)) (embed x)= -1/(branch x 0)^3 ∧
      D 0 (D 0 (fun y : W => y.2 0)) (embed x)<0 := by
  dsimp only
  have hp : ((1/4,1/8) : ThinPartFermi.Plane)∈
      ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain := by
    exact ⟨⟨1/4,1/8⟩,ThinPartChamberTopology.interior_model,rfl⟩
  have hx := sphere_mem_cube _ hp
  refine ⟨hx,branch_pos _ hx 0,second_root_coordinate 0 _ hx,?_⟩
  rw [second_root_coordinate 0 _ hx]
  exact div_neg_of_neg_of_pos (by norm_num) (pow_pos (branch_pos _ hx 0) 3)

end Bolza.ThinPartBranchDifferentiation
