/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexParameter

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartComplexVertex
open Set Topology Filter Complex
open scoped ContDiff
local notation "CP" => ℂ × ℂ
local notation "CV" => Fin 3 → ℂ

/-- A constructed principal branch on the slit plane, using the cached log API. -/
def root (z : ℂ) : ℂ := exp (log z/2)
def radicand (p : CP) : ℂ := 1+p.1^2+(p.1*tan p.2)^2
def height (p : CP) : ℂ := root (radicand p)
/-- Explicit sufficient domain; no holomorphy or branch correctness is assumed. -/
def safe : Set CP := {p | cos p.2≠0 ∧ p.1.im^2+(p.1*tan p.2).im^2<1}
def data (p : CP) : CV × CV :=
  (![p.1/height p,p.1*tan p.2/height p,1/height p],
    ![root (1+(p.1*tan p.2)^2)/height p,root (1+p.1^2)/height p,
      (p.1/cos p.2)/height p])
def project (p : CP) : CP := (p.1/(height p+1),p.1*tan p.2/(height p+1))
def round (p : CP) : ℂ := 4/(1+(project p).1^2+(project p).2^2)^2
def ofReal (p : ThinPartFermi.Plane) : CP := ((p.1 : ℂ),(p.2 : ℂ))

theorem root_ne (z : ℂ) : root z≠0 := exp_ne_zero _
theorem root_sq (z : ℂ) (hz : z∈slitPlane) : root z^2=z :=
  ThinPartChamberSheets.exp_half_square z hz

theorem root_analytic (z : ℂ) (hz : z∈slitPlane) : AnalyticAt ℂ root z :=
  (contDiff_exp.contDiffAt.comp z ((contDiffAt_log (n:=ω) hz).div_const (2 : ℂ))).analyticAt

theorem root_add_one_ne (z : ℂ) (hz : z∈slitPlane) : root z+1≠0 := by
  intro he
  have hr : root z= -1 := by linear_combination he
  have hs := root_sq z hz
  rw [hr] at hs
  have hz1 : z=1 := by simpa using hs.symm
  subst z
  norm_num [root] at hr

theorem root_ofReal (x : ℝ) (hx : 0<x) : root (x : ℂ)=(Real.sqrt x : ℂ) := by
  have he : Real.exp (Real.log x/2)^2=x := by
    rw [pow_two,←Real.exp_add]
    have hh : Real.log x/2+Real.log x/2=Real.log x := by ring
    rw [hh,Real.exp_log hx]
  have hs : Real.exp (Real.log x/2)=Real.sqrt x := by
    nlinarith [Real.exp_pos (Real.log x/2),Real.sqrt_nonneg x,Real.sq_sqrt hx.le]
  unfold root
  rw [←Complex.ofReal_log hx.le,←Complex.ofReal_ofNat 2,←Complex.ofReal_div,←Complex.ofReal_exp,hs]

theorem safe_radicands (p : CP) (hp : p∈safe) :
    0<(radicand p).re ∧ 0<(1+p.1^2 : ℂ).re ∧ 0<(1+(p.1*tan p.2)^2 : ℂ).re := by
  have hh := hp.2
  have sqre (z : ℂ) : (z^2).re=z.re^2-z.im^2 := by rw [pow_two,Complex.mul_re]; ring
  simp only [radicand,add_re,one_re,sqre]
  refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg p.1.re,sq_nonneg (p.1*tan p.2).re,
    sq_nonneg p.1.im,sq_nonneg (p.1*tan p.2).im]

theorem safe_slit (p : CP) (hp : p∈safe) :
    radicand p∈slitPlane ∧ 1+p.1^2∈slitPlane ∧ 1+(p.1*tan p.2)^2∈slitPlane := by
  obtain ⟨h0,h1,h2⟩ := safe_radicands p hp
  exact ⟨mem_slitPlane_iff.mpr (Or.inl h0),mem_slitPlane_iff.mpr (Or.inl h1),
    mem_slitPlane_iff.mpr (Or.inl h2)⟩

theorem height_sq (p : CP) (hp : p∈safe) : height p^2=radicand p := root_sq _ (safe_slit p hp).1

theorem denominators (p : CP) (hp : p∈safe) :
    height p≠0 ∧ height p+1≠0 ∧ (data p).2 0≠0 ∧ (data p).2 1≠0 := by
  refine ⟨root_ne _,root_add_one_ne _ (safe_slit p hp).1,?_,?_⟩
  · exact div_ne_zero (root_ne _) (root_ne _)
  · exact div_ne_zero (root_ne _) (root_ne _)

/-- Holomorphy in both independent complex parameters on the concrete safe domain. -/
theorem data_analytic (p : CP) (hp : p∈safe) : AnalyticAt ℂ data p := by
  have hs : ContDiffAt ℂ ω (fun q : CP => q.1) p := contDiff_fst.contDiffAt
  have ht : ContDiffAt ℂ ω (fun q : CP => tan q.2) p :=
    (Complex.contDiffAt_tan.mpr hp.1).comp p contDiff_snd.contDiffAt
  have hv := hs.mul ht
  obtain ⟨h0,h1,h2⟩ := safe_slit p hp
  have hH : ContDiffAt ℂ ω height p :=
    (root_analytic _ h0).contDiffAt.comp p
      (((contDiffAt_const (c:=(1 : ℂ))).add (hs.pow 2)).add (hv.pow 2))
  have hX : ContDiffAt ℂ ω (fun q : CP => root (1+(q.1*tan q.2)^2)) p :=
    (root_analytic _ h2).contDiffAt.comp (f := fun q : CP => 1+(q.1*tan q.2)^2) (g := root) p ((contDiffAt_const (c:=(1 : ℂ))).add (hv.pow 2))
  have hY : ContDiffAt ℂ ω (fun q : CP => root (1+q.1^2)) p :=
    (root_analytic _ h1).contDiffAt.comp (f := fun q : CP => 1+q.1^2) (g := root) p ((contDiffAt_const (c:=(1 : ℂ))).add (hs.pow 2))
  have hi := hH.inv (root_ne _)
  have hc : ContDiffAt ℂ ω (fun q : CP => cos q.2) p := Complex.contDiff_cos.contDiffAt.comp p contDiff_snd.contDiffAt
  apply ContDiffAt.analyticAt
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hs.mul hi
    · exact hv.mul hi
    · exact contDiffAt_const.mul hi
  · apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hX.mul hi
    · exact hY.mul hi
    · exact (hs.mul (hc.inv hp.1)).mul hi

theorem project_analytic (p : CP) (hp : p∈safe) : AnalyticAt ℂ project p := by
  have hs : ContDiffAt ℂ ω (fun q : CP => q.1) p := contDiff_fst.contDiffAt
  have ht : ContDiffAt ℂ ω (fun q : CP => tan q.2) p :=
    (Complex.contDiffAt_tan.mpr hp.1).comp p contDiff_snd.contDiffAt
  have hv := hs.mul ht
  have hh : ContDiffAt ℂ ω height p := (root_analytic _ (safe_slit p hp).1).contDiffAt.comp p
    (((contDiffAt_const (c:=(1 : ℂ))).add (hs.pow 2)).add (hv.pow 2))
  have hi := (hh.add contDiffAt_const).inv (denominators p hp).2.1
  exact ((hs.mul hi).prodMk (hv.mul hi)).analyticAt

theorem project_denominator (p : CP) (hp : p∈safe) :
    1+(project p).1^2+(project p).2^2=2*height p/(height p+1) := by
  have hs := height_sq p hp
  unfold radicand at hs
  have hn := (denominators p hp).2.1
  unfold project
  field_simp [hn]
  linear_combination -hs

theorem round_denominator_ne (p : CP) (hp : p∈safe) :
    1+(project p).1^2+(project p).2^2≠0 := by
  rw [project_denominator p hp]
  exact div_ne_zero (mul_ne_zero (by norm_num) (denominators p hp).1) (denominators p hp).2.1

theorem round_analytic (p : CP) (hp : p∈safe) : AnalyticAt ℂ round p := by
  have hP := (project_analytic p hp).contDiffAt (n:=ω)
  have hd := ((contDiffAt_const (c:=(1 : ℂ))).add (hP.fst.pow 2)).add (hP.snd.pow 2)
  exact ((contDiffAt_const (c:=(4 : ℂ))).mul ((hd.pow 2).inv (pow_ne_zero _ (round_denominator_ne p hp)))).analyticAt


/-- The height radicand is literally the source 1+(s/cos(theta))². -/
theorem radicand_polar (p : CP) (hc : cos p.2≠0) :
    radicand p=1+(p.1/cos p.2)^2 := by
  unfold radicand
  rw [Complex.tan_eq_sin_div_cos]
  field_simp
  linear_combination p.1^2*(Complex.sin_sq_add_cos_sq p.2)

theorem safe_open : IsOpen safe := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have ht : ContinuousAt (fun q : CP => tan q.2) p :=
    (Complex.contDiffAt_tan (n:=ω)).mpr hp.1 |>.continuousAt.comp continuousAt_snd
  have hv : ContinuousAt (fun q : CP => q.1*tan q.2) p := continuousAt_fst.mul ht
  have hi : ContinuousAt (fun q : CP => q.1.im^2+(q.1*tan q.2).im^2) p :=
    ((Complex.continuous_im.continuousAt.comp continuousAt_fst).pow 2).add
      ((Complex.continuous_im.continuousAt.comp hv).pow 2)
  have hc := ((Complex.continuous_cos.comp continuous_snd).continuousAt).eventually_ne hp.1
  have hb := hi.eventually (Iio_mem_nhds hp.2)
  filter_upwards [hc,hb] with q hq hq'
  exact ⟨hq,hq'⟩

theorem ofReal_safe (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0) : ofReal p∈safe := by
  simp [safe,ofReal,←Complex.ofReal_cos,←Complex.ofReal_tan,hc]

theorem radicand_ofReal (p : ThinPartFermi.Plane) :
    radicand (ofReal p)=(1+p.1^2+(p.1*Real.tan p.2)^2 : ℝ) := by
  simp [radicand,ofReal,←Complex.ofReal_tan]

theorem height_ofReal (p : ThinPartFermi.Plane) :
    height (ofReal p)=(ThinPartGnomonicJacobian.H (ThinPartGnomonicJacobian.polarPlane p) : ℂ) := by
  rw [height,radicand_ofReal,root_ofReal _ (by positivity)]
  simp [ThinPartGnomonicJacobian.H,ThinPartGnomonicJacobian.polarPlane,pow_two,add_assoc]

/-- Exact agreement with the signed real code functions, including the vertex. -/
theorem data_ofReal (p : ThinPartFermi.Plane) :
    data (ofReal p)=
      ((fun i => ((ThinPartVertexParameter.codeData p).1 i : ℂ)),
        (fun i => ((ThinPartVertexParameter.codeData p).2 i : ℂ))) := by
  have hx : root (1+((ofReal p).1*tan (ofReal p).2)^2)=
      (Real.sqrt (1+(p.1*Real.tan p.2)^2) : ℂ) := by
    have h := root_ofReal (1+(p.1*Real.tan p.2)^2) (by positivity)
    push_cast at h
    simpa [ofReal,←Complex.ofReal_tan] using h
  have hy : root (1+(ofReal p).1^2)=(Real.sqrt (1+p.1^2) : ℂ) := by
    have h := root_ofReal (1+p.1^2) (by positivity)
    push_cast at h
    simpa [ofReal] using h
  unfold data
  rw [height_ofReal,hx,hy]
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp [ThinPartVertexParameter.codeData,
      ThinPartCertificateFactors.codeSphere,ThinPartCertificateFactors.codeRoots,
      ofReal,←Complex.ofReal_tan,←Complex.ofReal_cos]

theorem project_ofReal (p : ThinPartFermi.Plane) :
    project (ofReal p)=ofReal (ThinPartGnomonicJacobian.projectPlane (ThinPartGnomonicJacobian.polarPlane p)) := by
  unfold project
  rw [height_ofReal]
  simp [ofReal,ThinPartGnomonicJacobian.projectPlane,
    ThinPartGnomonicJacobian.polarPlane,←Complex.ofReal_tan]

theorem round_ofReal (p : ThinPartFermi.Plane) :
    round (ofReal p)=(ThinPartStereographicDerivatives.roundCoefficient
      (ThinPartGnomonicJacobian.projectPlane (ThinPartGnomonicJacobian.polarPlane p)) : ℂ) := by
  rw [round,project_ofReal]
  simp [ofReal,ThinPartStereographicDerivatives.roundCoefficient,
    ThinPartStereographicDerivatives.reciprocal,ThinPartStereographicDerivatives.denominator,div_eq_mul_inv]

/-- A concrete sufficient criterion for any proposed filled domain. No ellipse
inclusion or interval execution is hidden in this statement. -/
theorem domain_holomorphy (D : Set CP)
    (hD : ∀ p∈D,cos p.2≠0 ∧ p.1.im^2+(p.1*tan p.2).im^2<1) :
    AnalyticOnNhd ℂ data D ∧ AnalyticOnNhd ℂ project D ∧ AnalyticOnNhd ℂ round D ∧
      ∀ p∈D,height p≠0 ∧ height p+1≠0 ∧ (data p).2 0≠0 ∧ (data p).2 1≠0 ∧
        1+(project p).1^2+(project p).2^2≠0 := by
  refine ⟨fun p hp => data_analytic p (hD p hp),fun p hp => project_analytic p (hD p hp),
    fun p hp => round_analytic p (hD p hp),?_⟩
  intro p hp
  obtain ⟨h0,h1,h2,h3⟩ := denominators p (hD p hp)
  exact ⟨h0,h1,h2,h3,round_denominator_ne p (hD p hp)⟩

theorem finite_values_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : CP) (hp : p∈safe) :
    AnalyticAt ℂ (fun q : CP => ∑ l∈s,coef l*
      ((data q).1 k^(2*a l+1)*((data q).1 i^2*(data q).1 j^2)^(b l)*
        (data q).2 k^(c l : ℕ)*((data q).2 i*(data q).2 j)^(d l : ℕ))) p := by
  have hD := (data_analytic p hp).contDiffAt (n:=ω)
  have hP (n : Fin 3) : ContDiffAt ℂ ω (fun q => (data q).1 n) p := (contDiffAt_pi.mp hD.fst) n
  have hQ (n : Fin 3) : ContDiffAt ℂ ω (fun q => (data q).2 n) p := (contDiffAt_pi.mp hD.snd) n
  apply ContDiffAt.analyticAt
  apply ContDiffAt.sum
  intro l hl
  exact (contDiffAt_const (c:=coef l)).mul
    (((((hP k).pow _).mul ((((hP i).pow 2).mul ((hP j).pow 2)).pow _)).mul
      ((hQ k).pow _)).mul (((hQ i).mul (hQ j)).pow _))

theorem finite_values_ofReal {ι : Type*} (s : Finset ι) (coef : ι → ℝ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : ThinPartFermi.Plane) :
    (∑ l∈s,(coef l : ℂ)*
      ((data (ofReal p)).1 k^(2*a l+1)*((data (ofReal p)).1 i^2*(data (ofReal p)).1 j^2)^(b l)*
        (data (ofReal p)).2 k^(c l : ℕ)*((data (ofReal p)).2 i*(data (ofReal p)).2 j)^(d l : ℕ)))=
      ((∑ l∈s,coef l*((ThinPartVertexParameter.codeData p).1 k^(2*a l+1)*
        ((ThinPartVertexParameter.codeData p).1 i^2*(ThinPartVertexParameter.codeData p).1 j^2)^(b l)*
        (ThinPartVertexParameter.codeData p).2 k^(c l : ℕ)*
        ((ThinPartVertexParameter.codeData p).2 i*(ThinPartVertexParameter.codeData p).2 j)^(d l : ℕ))) : ℝ) := by
  rw [data_ofReal]
  push_cast
  rfl

/-- Local holomorphic coordinates at every actual real vertex direction. -/
theorem vertex_analytic (theta : ℝ) (hc : Real.cos theta≠0) :
    AnalyticAt ℂ data (ofReal (0,theta)) ∧ (data (ofReal (0,theta))).2 2=0 := by
  refine ⟨data_analytic _ (ofReal_safe _ hc),?_⟩
  rw [data_ofReal,ThinPartVertexParameter.vertex_data]
  norm_num

/-- A genuinely nonreal parameter tests the actual branch domain and denominators. -/
theorem nonreal_model :
    let p : CP := (I/4,0)
    p∈safe ∧ AnalyticAt ℂ data p ∧ (data p).2 2≠0 ∧
      1+(project p).1^2+(project p).2^2≠0 := by
  dsimp only
  have hp : ((I/4,0) : CP)∈safe := by norm_num [safe]
  refine ⟨hp,data_analytic _ hp,?_,round_denominator_ne _ hp⟩
  exact div_ne_zero (div_ne_zero (by norm_num) (by norm_num)) (root_ne _)


/-- Rectangular complex bounds reduce safe-domain inclusion to one real inequality.
These are quantitative input bounds, not an assumed holomorphy/correctness law. -/
theorem safe_of_bounds (p : CP) (A S B T : ℝ) (hA : 0≤A) (hS : 0≤S)
    (hB : 0≤B) (hT : 0≤T) (hc : cos p.2≠0)
    (hsim : |p.1.im|≤A) (hsre : |p.1.re|≤S)
    (htim : |(tan p.2).im|≤B) (htre : |(tan p.2).re|≤T)
    (hb : A^2+(S*B+A*T)^2<1) : p∈safe := by
  have hv : |(p.1*tan p.2).im|≤S*B+A*T := by
    rw [Complex.mul_im]
    calc
      _ ≤ |p.1.re*(tan p.2).im|+|p.1.im*(tan p.2).re| := abs_add_le _ _
      _ = |p.1.re| * |(tan p.2).im|+|p.1.im| * |(tan p.2).re| := by rw [abs_mul,abs_mul]
      _ ≤ S*B+A*T := add_le_add
        (mul_le_mul hsre htim (abs_nonneg _) hS)
        (mul_le_mul hsim htre (abs_nonneg _) hA)
  have hsq (x b : ℝ) (hb0 : 0≤b) (hx : |x|≤b) : x^2≤b^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hb0 (abs_nonneg x))
    nlinarith [sq_abs x]
  exact ⟨hc,by nlinarith [hsq _ _ hA hsim,hsq _ _ (by positivity : 0≤S*B+A*T) hv]⟩


/-- The literal exponential source arguments agree with the holomorphic Cartesian
pair. The second expression is not complex conjugation off the real slice. -/
theorem source_arguments (p : CP) (hp : p∈safe) :
    (project p).1+I*(project p).2=(p.1/cos p.2)*exp (p.2*I)/(height p+1) ∧
    (project p).1-I*(project p).2=(p.1/cos p.2)*exp ((-p.2)*I)/(height p+1) := by
  have hc := hp.1
  have hd := (denominators p hp).2.1
  constructor
  · rw [Complex.exp_mul_I]
    unfold project
    rw [Complex.tan_eq_sin_div_cos]
    field_simp [hc,hd] <;> ring
  · rw [Complex.exp_mul_I]
    simp only [Complex.cos_neg,Complex.sin_neg]
    unfold project
    rw [Complex.tan_eq_sin_div_cos]
    field_simp [hc,hd] <;> ring

theorem partner_product (p : CP) :
    ((project p).1+I*(project p).2)*((project p).1-I*(project p).2)=
      (project p).1^2+(project p).2^2 := by
  linear_combination -((project p).2)^2*I_sq

end Bolza.ThinPartComplexVertex
