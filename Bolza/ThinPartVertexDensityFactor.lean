/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexResidualDensity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexDensityFactor
open Set Complex
open scoped ContDiff
open ThinPartComplexVertex (safe project height)
local notation "CP" => ℂ × ℂ
local notation "CV" => Fin 3 → ℂ
local notation "CW" => CV × CV

/-- The actual octahedral polynomials in the density calculation. -/
def A (z : ℂ) : ℂ := z^8+14*z^4+1
def B (z : ℂ) : ℂ := z^12-33*z^8-33*z^4+1
def E (z : ℂ) : ℂ := 108*(z^4-1)^4
def Ap (z : ℂ) : ℂ := 8*z^7+56*z^3
def Ep (z : ℂ) : ℂ := 1728*z^3*(z^4-1)^3
def g (z : ℂ) : ℂ := E z/A z^3
/-- Literal quotient derivative used by rho2_times(vertex). -/
def gp (z : ℂ) : ℂ := (Ep z*A z-3*E z*Ap z)/A z^4
def lead (z : ℂ) : ℂ := 4*g z+z*gp z

theorem A_derivative (z : ℂ) : HasDerivAt A (Ap z) z := by
  convert (((hasDerivAt_id z).pow 8).add (((hasDerivAt_id z).pow 4).const_mul 14)).add_const 1 using 1 <;>
    first | rfl | (simp [Ap];ring)

theorem E_derivative (z : ℂ) : HasDerivAt E (Ep z) z := by
  convert ((((hasDerivAt_id z).pow 4).sub_const 1).pow 4).const_mul 108 using 1 <;>
    first | rfl | (simp [Ep];ring)

theorem g_derivative (z : ℂ) (hA : A z≠0) : HasDerivAt g (gp z) z := by
  have h := (E_derivative z).div ((A_derivative z).pow 3) (pow_ne_zero _ hA)
  convert h using 1 <;> first | rfl | (simp only [gp,Pi.pow_apply];norm_num;field_simp [hA])

theorem lead_factor (z : ℂ) (hA : A z≠0) :
    lead z= -432*(z^4-1)^3*B z/A z^4 := by
  unfold lead gp g
  field_simp [hA]
  simp only [A,Ap,E,Ep,B]
  ring

theorem g_ne (z : ℂ) (hA : A z≠0) (hz : z^4≠1) : g z≠0 :=
  div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr hz))) (pow_ne_zero _ hA)

theorem lead_ne (z : ℂ) (hA : A z≠0) (hz : z^4≠1) (hB : B z≠0) : lead z≠0 := by
  rw [lead_factor z hA]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (sub_ne_zero.mpr hz))) hB) (pow_ne_zero _ hA)

theorem A_analytic (z : ℂ) : AnalyticAt ℂ A z := by unfold A;fun_prop

theorem g_analytic (z : ℂ) (hA : A z≠0) : AnalyticAt ℂ g z := by
  have hE : AnalyticAt ℂ E z := by unfold E;fun_prop
  exact hE.div ((A_analytic z).pow 3) (pow_ne_zero _ hA)

theorem gp_analytic (z : ℂ) (hA : A z≠0) : AnalyticAt ℂ gp z := by
  have hE : AnalyticAt ℂ E z := by unfold E;fun_prop
  have hEp : AnalyticAt ℂ Ep z := by unfold Ep;fun_prop
  have hAp : AnalyticAt ℂ Ap z := by unfold Ap;fun_prop
  exact ((hEp.mul (A_analytic z)).sub (((analyticAt_const (v:=(3 : ℂ))).mul hE).mul hAp)).div
    ((A_analytic z).pow 4) (pow_ne_zero _ hA)

theorem lead_analytic (z : ℂ) (hA : A z≠0) : AnalyticAt ℂ lead z :=
  ((analyticAt_const.mul (g_analytic z hA)).add (analyticAt_id.mul (gp_analytic z hA)))

/-- Principal powers are constructed from the actual logarithm on its slit plane. -/
def power (x alpha : ℂ) : ℂ := exp (log x*alpha)

theorem power_ne (x alpha : ℂ) : power x alpha≠0 := exp_ne_zero _
theorem power_analytic (x alpha : ℂ) (hx : x∈slitPlane) :
    AnalyticAt ℂ (fun w => power w alpha) x :=
  (contDiff_exp.contDiffAt.comp x ((contDiffAt_log (n:=ω) hx).mul contDiffAt_const)).analyticAt

/-- The two literal holomorphic certificate arguments; zs is not conjugation off real parameters. -/
def z (p : CP) : ℂ := (project p).1+I*(project p).2
def zs (p : CP) : ℂ := (project p).1-I*(project p).2
def R (p : CP) : ℂ := ThinPartVertexResidualDensity.radius p/(height p+1)
def gg (p : CP) : ℂ := g (z p)*g (zs p)
def zeta (p : CP) : ℂ := z p^4*g (z p)
def zetas (p : CP) : ℂ := zs p^4*g (zs p)
def cutProduct (p : CP) : ℂ := (1-zeta p)*(1-zetas p)
def pairedRoot (p : CP) : ℂ := R p*power (gg p) (1/8)

def denominator (cA cB : ℂ) (h H : ℂ → ℂ) (p : CP) : ℂ :=
  cA*h (zeta p)*h (zetas p)+cB*pairedRoot p*H (zeta p)*H (zetas p)

/-- Literal vertex rho²*R formula, with h and H kept distinct from their unproved
hypergeometric branch identification. -/
def density (k3 cA cB : ℂ) (h H : ℂ → ℂ) (p : CP) : ℂ :=
  4*k3^2*power (gg p) (-7/8)*lead (z p)*lead (zs p)/
    ((denominator cA cB h H p)^2*power (cutProduct p) (1/2))

theorem z_analytic (p : CP) (hp : p∈safe) :
    AnalyticAt ℂ z p ∧ AnalyticAt ℂ zs p := by
  have h := (ThinPartComplexVertex.project_analytic p hp).contDiffAt (n:=ω)
  exact ⟨(h.fst.add (contDiffAt_const.mul h.snd)).analyticAt,
    (h.fst.sub (contDiffAt_const.mul h.snd)).analyticAt⟩

theorem argument_analytic (p : CP) (hp : p∈safe) (ha : A (z p)≠0) (hb : A (zs p)≠0) :
    AnalyticAt ℂ gg p ∧ AnalyticAt ℂ zeta p ∧ AnalyticAt ℂ zetas p ∧ AnalyticAt ℂ cutProduct p := by
  obtain ⟨hz,hs⟩ := z_analytic p hp
  have hg := (g_analytic (z p) ha).comp hz
  have hgs := (g_analytic (zs p) hb).comp hs
  have h0 := (hz.pow 4).mul hg
  have h1 := (hs.pow 4).mul hgs
  exact ⟨hg.mul hgs,h0,h1,(analyticAt_const.sub h0).mul (analyticAt_const.sub h1)⟩

theorem pairedRoot_analytic (p : CP) (hp : p∈safe) (ha : A (z p)≠0) (hb : A (zs p)≠0)
    (hgg : gg p∈slitPlane) : AnalyticAt ℂ pairedRoot p := by
  have hR := (ThinPartVertexResidualDensity.radius_analytic p hp).div
    ((ThinPartVertexResidualDensity.height_analytic p hp).add analyticAt_const)
      (ThinPartComplexVertex.denominators p hp).2.1
  exact hR.mul ((power_analytic (gg p) (1/8) hgg).comp (argument_analytic p hp ha hb).1)

theorem denominator_analytic (cA cB : ℂ) (h H : ℂ → ℂ) (p : CP)
    (hp : p∈safe) (ha : A (z p)≠0) (hb : A (zs p)≠0) (hgg : gg p∈slitPlane)
    (hh0 : AnalyticAt ℂ h (zeta p)) (hh1 : AnalyticAt ℂ h (zetas p))
    (hH0 : AnalyticAt ℂ H (zeta p)) (hH1 : AnalyticAt ℂ H (zetas p)) :
    AnalyticAt ℂ (denominator cA cB h H) p := by
  obtain ⟨_,hz,hs,_⟩ := argument_analytic p hp ha hb
  exact (((analyticAt_const.mul (hh0.comp hz)).mul (hh1.comp hs)).add
    ((((analyticAt_const.mul (pairedRoot_analytic p hp ha hb hgg)).mul (hH0.comp hz)).mul (hH1.comp hs))))

theorem density_analytic (k3 cA cB : ℂ) (h H : ℂ → ℂ) (p : CP)
    (hp : p∈safe) (ha : A (z p)≠0) (hb : A (zs p)≠0) (hgg : gg p∈slitPlane)
    (hcut : cutProduct p∈slitPlane)
    (hh0 : AnalyticAt ℂ h (zeta p)) (hh1 : AnalyticAt ℂ h (zetas p))
    (hH0 : AnalyticAt ℂ H (zeta p)) (hH1 : AnalyticAt ℂ H (zetas p))
    (hd : denominator cA cB h H p≠0) : AnalyticAt ℂ (density k3 cA cB h H) p := by
  obtain ⟨hgg',_,_,hc⟩ := argument_analytic p hp ha hb
  obtain ⟨hz,hs⟩ := z_analytic p hp
  have h0 := (power_analytic (gg p) (-7/8) hgg).comp hgg'
  have h1 := (lead_analytic (z p) ha).comp hz
  have h2 := (lead_analytic (zs p) hb).comp hs
  have hn := (((analyticAt_const (v:=(4*k3^2 : ℂ))).mul h0).mul h1).mul h2
  exact hn.div (((denominator_analytic cA cB h H p hp ha hb hgg hh0 hh1 hH0 hH1).pow 2).mul
    ((power_analytic (cutProduct p) (1/2) hcut).comp hc))
      (mul_ne_zero (pow_ne_zero _ hd) (power_ne _ _))

theorem density_ne (k3 cA cB : ℂ) (h H : ℂ → ℂ) (p : CP)
    (hk : k3≠0) (ha : A (z p)≠0) (hb : A (zs p)≠0)
    (hz : z p^4≠1) (hs : zs p^4≠1) (hB : B (z p)≠0) (hBs : B (zs p)≠0)
    (hd : denominator cA cB h H p≠0) : density k3 cA cB h H p≠0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hk))
    (power_ne _ _)) (lead_ne _ ha hz hB)) (lead_ne _ hb hs hBs))
    (mul_ne_zero (pow_ne_zero _ hd) (power_ne _ _))


/-- The concrete component conditions discharge the previous opaque P analytic/
nonzero inputs for every actual finite branch trial. -/
theorem finite_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3)
    (k3 cA cB sigma : ℂ) (h H : ℂ → ℂ) (p : CP)
    (hp : p∈safe) (hk : k3≠0) (ha : A (z p)≠0) (hb : A (zs p)≠0)
    (hz : z p^4≠1) (hs : zs p^4≠1) (hB : B (z p)≠0) (hBs : B (zs p)≠0)
    (hgg : gg p∈slitPlane) (hcut : cutProduct p∈slitPlane)
    (hh0 : AnalyticAt ℂ h (zeta p)) (hh1 : AnalyticAt ℂ h (zetas p))
    (hH0 : AnalyticAt ℂ H (zeta p)) (hH1 : AnalyticAt ℂ H (zetas p))
    (hd : denominator cA cB h H p≠0) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual (density k3 cA cB h H) sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) p :=
  ThinPartVertexResidualDensity.finite_residual_analytic s coef a b c d i j k _ sigma p hp
    (density_analytic k3 cA cB h H p hp ha hb hgg hcut hh0 hh1 hH0 hH1 hd)
    (density_ne k3 cA cB h H p hk ha hb hz hs hB hBs hd)

theorem zero_values : A 0=1 ∧ B 0=1 ∧ g 0=108 ∧ gp 0=0 ∧ lead 0=432 := by
  norm_num [A,B,g,gp,lead,E,Ap,Ep]

theorem vertex_arguments (theta : ℝ) :
    let p := ThinPartComplexVertex.ofReal (0,theta)
    z p=0 ∧ zs p=0 ∧ R p=0 ∧ gg p=11664 ∧ zeta p=0 ∧ zetas p=0 ∧ cutProduct p=1 := by
  dsimp only
  have hz : z (ThinPartComplexVertex.ofReal (0,theta))=0 := by
    simp [z,project,ThinPartComplexVertex.ofReal]
  have hs : zs (ThinPartComplexVertex.ofReal (0,theta))=0 := by
    simp [zs,project,ThinPartComplexVertex.ofReal]
  have hR : R (ThinPartComplexVertex.ofReal (0,theta))=0 := by
    simp [R,ThinPartVertexResidualDensity.radius,ThinPartComplexVertex.ofReal]
  refine ⟨hz,hs,hR,?_,?_,?_,?_⟩ <;> norm_num [gg,zeta,zetas,cutProduct,hz,hs,g,E,A]

theorem vertex_denominator (cA cB : ℂ) (h H : ℂ → ℂ) (theta : ℝ) (hh : h 0=1) :
    denominator cA cB h H (ThinPartComplexVertex.ofReal (0,theta))=cA := by
  obtain ⟨hz,hs,hr,hg,hzeta,hzetas,hcut⟩ := vertex_arguments theta
  simp [denominator,pairedRoot,hr,hzeta,hzetas,hh]

/-- Exact pole coefficient: no hypergeometric continuation theorem is hidden here. -/
theorem vertex_value (k3 cA cB : ℂ) (h H : ℂ → ℂ) (theta : ℝ) (hh : h 0=1) :
    density k3 cA cB h H (ThinPartComplexVertex.ofReal (0,theta))=
      746496*k3^2*power 11664 (-7/8)/cA^2 := by
  obtain ⟨hz,hs,hr,hg,hzeta,hzetas,hcut⟩ := vertex_arguments theta
  rw [density,hz,hs,hg,hcut,vertex_denominator cA cB h H theta hh]
  norm_num [power,lead,g,gp,E,A,Ap,Ep]
  ring

theorem vertex_ne (k3 cA cB : ℂ) (h H : ℂ → ℂ) (theta : ℝ)
    (hk : k3≠0) (ha : cA≠0) (hh : h 0=1) :
    density k3 cA cB h H (ThinPartComplexVertex.ofReal (0,theta))≠0 := by
  rw [vertex_value k3 cA cB h H theta hh]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hk)) (power_ne _ _))
    (pow_ne_zero _ ha)

/-- Ground nonzero actual rational geometry and density with explicit constant
component model functions; this is not the Bolza hypergeometric instantiation. -/
theorem vertex_model :
    let p := ThinPartComplexVertex.ofReal (0,0)
    density 1 1 0 (fun _ => 1) (fun _ => 1) p≠0 ∧
    AnalyticAt ℂ (density 1 1 0 (fun _ => 1) (fun _ => 1)) p ∧
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual
      (density 1 1 0 (fun _ => 1) (fun _ => 1)) 0
      (fun w : CW => w.1 2*w.2 2)) p := by
  dsimp only
  let p := ThinPartComplexVertex.ofReal ((0,0) : ThinPartFermi.Plane)
  have hp : p∈safe := ThinPartComplexVertex.ofReal_safe (0,0) (by norm_num)
  obtain ⟨hz,hs,hr,hg,hzeta,hzetas,hcut⟩ := vertex_arguments 0
  have ha : A (z p)≠0 := by change A (z (ThinPartComplexVertex.ofReal (0,0)))≠0;rw [hz];norm_num [A]
  have hb : A (zs p)≠0 := by change A (zs (ThinPartComplexVertex.ofReal (0,0)))≠0;rw [hs];norm_num [A]
  have hgg : gg p∈slitPlane := by
    change gg (ThinPartComplexVertex.ofReal (0,0))∈slitPlane
    rw [hg];exact mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hc : cutProduct p∈slitPlane := by
    change cutProduct (ThinPartComplexVertex.ofReal (0,0))∈slitPlane
    rw [hcut];exact mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hd : denominator 1 0 (fun _ => 1) (fun _ => 1) p≠0 := by
    change denominator 1 0 (fun _ => 1) (fun _ => 1) (ThinPartComplexVertex.ofReal (0,0))≠0
    rw [vertex_denominator _ _ _ _ _ rfl];norm_num
  have hP := density_analytic 1 1 0 (fun _ => 1) (fun _ => 1) p hp ha hb hgg hc
    analyticAt_const analyticAt_const analyticAt_const analyticAt_const hd
  have hn := vertex_ne 1 1 0 (fun _ => 1) (fun _ => 1) 0 (by norm_num) (by norm_num) rfl
  have hF : ContDiff ℂ ω (fun w : CW => w.1 2*w.2 2) :=
    (ThinPartComplexResidual.Pproj 2).contDiff.mul (ThinPartComplexResidual.Qproj 2).contDiff
  exact ⟨hn,hP,ThinPartVertexResidualDensity.residual_analytic _ _ _ p hp hP hn hF.contDiffAt.analyticAt⟩

end Bolza.ThinPartVertexDensityFactor
