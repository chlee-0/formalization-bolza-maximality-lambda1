/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexDensityFactor
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Exact real constants of the `(8,2,3)` vertex chart.
These are mathematical Gamma/trigonometric formulas, not floating evaluation.
Hypergeometric branches and physical metric identification remain separate. -/

@[expose] public section

noncomputable section

namespace Bolza.ThinPartVertexChartConstants

open Real
open scoped ContDiff
local notation "CP" => ℂ × ℂ
local notation "CW" => (Fin 3 → ℂ) × (Fin 3 → ℂ)
set_option autoImplicit false

/-- Literal chart exponents from orders `(8,2,3)`. -/
def a : ℝ := ((1-1/8)+(1-1/2)-(1-1/3))/2
def b : ℝ := ((1-1/8)+(1-1/2)+(1-1/3)-2)/2
def c : ℝ := 1-1/8
def c2 : ℝ := a+b-c+1

def k1 : ℝ := -Gamma (c-a)*Gamma (c-b)/(Gamma c*Gamma (c-a-b))
def k2 : ℝ := -Gamma (a+1-c)*Gamma (b+1-c)/(Gamma (1-c)*Gamma (a+b+1-c))
def k3 : ℝ := sqrt (sin (π*a)*sin (π*b)/(sin (π*(c-a))*sin (π*(c-b)))) *
  (Gamma (a+b+1-c)*Gamma c/(Gamma a*Gamma b))
def connectionA : ℝ := Gamma c2*Gamma (c2-a-b)/(Gamma (c2-a)*Gamma (c2-b))
def connectionB : ℝ := Gamma c2*Gamma (a+b-c2)/(Gamma a*Gamma b)
def cA : ℝ := k1+connectionA
def cB : ℝ := k2*connectionB^2

theorem parameters : a=17/48 ∧ b=1/48 ∧ c=7/8 ∧ c2=1/2 ∧
    c2-a=7/48 ∧ c2-b=23/48 ∧ c2-a-b+1=9/8 := by
  norm_num [a,b,c,c2]

theorem gamma_positive (x : ℝ) (hx : 0<x) : 0<Gamma x := Gamma_pos_of_pos hx

theorem sine_positive (x : ℝ) (hx : 0<x) (hx1 : x<1) : 0<sin (π*x) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx) (by nlinarith [pi_pos])

theorem k3_pos : 0<k3 := by
  norm_num [k3,a,b,c]
  apply mul_pos
  · apply sqrt_pos.2
    exact div_pos (mul_pos (sine_positive _ (by norm_num) (by norm_num))
      (sine_positive _ (by norm_num) (by norm_num)))
      (mul_pos (sine_positive _ (by norm_num) (by norm_num))
      (sine_positive _ (by norm_num) (by norm_num)))
  · positivity

theorem connectionA_pos : 0<connectionA := by
  norm_num [connectionA,c2,a,b,c]
  positivity

theorem k1_neg : k1<0 := by
  have he : k1 = -(Gamma (25/48)*Gamma (41/48)/(Gamma (7/8)*Gamma (1/2))) := by
    norm_num [k1,c,a,b];ring
  rw [he]
  have h : 0<Gamma (25/48)*Gamma (41/48)/(Gamma (7/8)*Gamma (1/2)) := by positivity
  linarith

theorem k2_connectionA : k2*connectionA = -1 := by
  norm_num [k2,connectionA,c2,a,b,c]
  have h1 := (gamma_positive (23/48) (by norm_num)).ne'
  have h2 := (gamma_positive (7/48) (by norm_num)).ne'
  have h3 := (gamma_positive (1/8) (by norm_num)).ne'
  have h4 := (gamma_positive (1/2) (by norm_num)).ne'
  field_simp

/-- Reflection reduces the difference of positive Gamma ratios to an exact
trigonometric comparison, avoiding numerical Gamma enclosures. -/
theorem sine_product : sin (π*(7/48))*sin (π*(23/48)) = 1/4+sin (π/8)/2 := by
  have h := cos_sub (π*(7/48)) (π*(23/48))
  have j := cos_add (π*(7/48)) (π*(23/48))
  have hd : π*(7/48)-π*(23/48) = -(π/3) := by ring
  have hs : π*(7/48)+π*(23/48) = π/2+π/8 := by ring
  rw [hd,cos_neg,cos_pi_div_three] at h
  rw [hs,cos_add,cos_pi_div_two,sin_pi_div_two] at j
  nlinarith

theorem sine_product_gt : sin (π/8)<sin (π*(7/48))*sin (π*(23/48)) := by
  rw [sine_product]
  have h := sin_lt_sin_of_lt_of_le_pi_div_two
    (x:=π/8) (y:=π/6) (by linarith [pi_pos]) (by linarith [pi_pos])
    (by linarith [pi_pos])
  rw [sin_pi_div_six] at h
  linarith


theorem reflection_product (x : ℝ) (hx : 0<x) (hx1 : x<1) :
    Gamma x*Gamma (1-x)*sin (π*x)=π := by
  rw [Gamma_mul_Gamma_one_sub]
  exact div_mul_cancel₀ _ (sine_positive x hx hx1).ne'

/-- The precise ratio of the two terms in `cA`, as used by the source chart. -/
theorem reflection_ratio : (-k1)/connectionA =
    sin (π/8)/(sin (π*(7/48))*sin (π*(23/48))) := by
  have h7 := reflection_product (7/48) (by norm_num) (by norm_num)
  have h23 := reflection_product (23/48) (by norm_num) (by norm_num)
  have h8 := reflection_product (1/8) (by norm_num) (by norm_num)
  have h2 := Gamma_mul_Gamma_one_sub (1/2 : ℝ)
  norm_num at h7 h23 h8 h2
  have hsin : sin (π*(1/2))=1 := by convert sin_pi_div_two using 1 <;> congr 1 <;> ring
  rw [hsin] at h2
  norm_num at h2
  have hp7 := (sine_positive (7/48) (by norm_num) (by norm_num)).ne'
  have hp23 := (sine_positive (23/48) (by norm_num) (by norm_num)).ne'
  have hg1 := (gamma_positive (1/2) (by norm_num)).ne'
  have hg2 := (gamma_positive (7/8) (by norm_num)).ne'
  have hg3 := (gamma_positive (1/8) (by norm_num)).ne'
  have hg4 := (gamma_positive (7/48) (by norm_num)).ne'
  have hg5 := (gamma_positive (23/48) (by norm_num)).ne'
  have he1 : k1 = -(Gamma (25/48)*Gamma (41/48)/(Gamma (7/8)*Gamma (1/2))) := by
    norm_num [k1,c,a,b];ring
  have heA : connectionA = Gamma (1/2)*Gamma (1/8)/(Gamma (7/48)*Gamma (23/48)) := by
    norm_num [connectionA,c2,a,b,c]
  apply (div_eq_div_iff connectionA_pos.ne' (mul_ne_zero hp7 hp23)).2
  rw [he1,heA,neg_neg]
  field_simp [hg1,hg2,hg3,hg4,hg5]
  calc
    _ = (Gamma (7/48)*Gamma (41/48)*sin (π*(7/48))) *
        (Gamma (23/48)*Gamma (25/48)*sin (π*(23/48))) := by ring
    _ = π*π := by rw [h7,h23]
    _ = (Gamma (1/8)*Gamma (7/8)*sin (π*(1/8)))*(Gamma (1/2)*Gamma (1/2)) := by rw [h8,h2]
    _ = _ := by ring

/-- The source difference is strictly positive; positivity of each term alone
would not suffice. -/
theorem cA_pos : 0<cA := by
  have hs := sine_product_gt
  have hprod := mul_pos (sine_positive (7/48) (by norm_num) (by norm_num))
    (sine_positive (23/48) (by norm_num) (by norm_num))
  have hr : (-k1)/connectionA<1 := by
    rw [reflection_ratio]
    exact (div_lt_one hprod).2 hs
  have ht := (div_lt_one connectionA_pos).1 hr
  dsimp [cA]
  linarith


theorem k2_neg : k2<0 := by
  have h := k2_connectionA
  have hp := connectionA_pos
  nlinarith

theorem gamma_negative_eighth : Gamma (-(1/8) : ℝ)<0 := by
  have h := Gamma_add_one (s:=(-(1/8) : ℝ)) (by norm_num)
  norm_num at h
  have hp := gamma_positive (7/8) (by norm_num)
  linarith

theorem connectionB_neg : connectionB<0 := by
  have he : connectionB = Gamma (1/2)*Gamma (-(1/8) : ℝ)/(Gamma (17/48)*Gamma (1/48)) := by
    norm_num [connectionB,c2,a,b,c]
  rw [he]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) gamma_negative_eighth)
    (by positivity)

theorem cB_neg : cB<0 :=
  mul_neg_of_neg_of_pos k2_neg (sq_pos_of_ne_zero connectionB_neg.ne)

/-- The actual source constants, lifted to the holomorphic density formula. -/
def density (h H : ℂ → ℂ) : CP → ℂ :=
  ThinPartVertexDensityFactor.density k3 cA cB h H

theorem vertex_value (h H : ℂ → ℂ) (theta : ℝ) (hh : h 0=1) :
    density h H (ThinPartComplexVertex.ofReal (0,theta))=
      746496*(k3:ℂ)^2*ThinPartVertexDensityFactor.power 11664 (-7/8)/(cA:ℂ)^2 :=
  ThinPartVertexDensityFactor.vertex_value k3 cA cB h H theta hh

theorem vertex_ne (h H : ℂ → ℂ) (theta : ℝ) (hh : h 0=1) :
    density h H (ThinPartComplexVertex.ofReal (0,theta))≠0 :=
  ThinPartVertexDensityFactor.vertex_ne k3 cA cB h H theta
    (Complex.ofReal_ne_zero.mpr k3_pos.ne') (Complex.ofReal_ne_zero.mpr cA_pos.ne') hh

/-- Only actual component regularity/normalization and cosine exclusion remain
at the vertex; chart-constant nonvanishing and all rational/cut conditions are derived. -/
theorem vertex_analytic (h H : ℂ → ℂ) (theta : ℝ) (hc : Real.cos theta≠0)
    (hh : h 0=1) (ha : AnalyticAt ℂ h 0) (hH : AnalyticAt ℂ H 0) :
    AnalyticAt ℂ (density h H) (ThinPartComplexVertex.ofReal (0,theta)) := by
  let p := ThinPartComplexVertex.ofReal ((0,theta) : ThinPartFermi.Plane)
  have hp : p∈ThinPartComplexVertex.safe := ThinPartComplexVertex.ofReal_safe (0,theta) hc
  obtain ⟨hz,hs,hr,hg,hzeta,hzetas,hcut⟩ := ThinPartVertexDensityFactor.vertex_arguments theta
  have hAz : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.z p)≠0 := by
    change ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.z
      (ThinPartComplexVertex.ofReal (0,theta)))≠0
    rw [hz];norm_num [ThinPartVertexDensityFactor.A]
  have hAs : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.zs p)≠0 := by
    change ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.zs
      (ThinPartComplexVertex.ofReal (0,theta)))≠0
    rw [hs];norm_num [ThinPartVertexDensityFactor.A]
  have hgg : ThinPartVertexDensityFactor.gg p∈Complex.slitPlane := by
    change ThinPartVertexDensityFactor.gg (ThinPartComplexVertex.ofReal (0,theta))∈Complex.slitPlane
    rw [hg];exact Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hcut' : ThinPartVertexDensityFactor.cutProduct p∈Complex.slitPlane := by
    change ThinPartVertexDensityFactor.cutProduct (ThinPartComplexVertex.ofReal (0,theta))∈Complex.slitPlane
    rw [hcut];exact Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hd : ThinPartVertexDensityFactor.denominator cA cB h H p≠0 := by
    change ThinPartVertexDensityFactor.denominator cA cB h H (ThinPartComplexVertex.ofReal (0,theta))≠0
    rw [ThinPartVertexDensityFactor.vertex_denominator _ _ _ _ _ hh]
    exact Complex.ofReal_ne_zero.mpr cA_pos.ne'
  apply ThinPartVertexDensityFactor.density_analytic k3 cA cB h H p hp hAz hAs hgg hcut'
    _ _ _ _ hd
  · simpa only [p,hzeta] using ha
  · simpa only [p,hzetas] using ha
  · simpa only [p,hzeta] using hH
  · simpa only [p,hzetas] using hH

theorem finite_residual_vertex {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3)
    (sigma : ℂ) (h H : ℂ → ℂ) (theta : ℝ) (hc : Real.cos theta≠0)
    (hh : h 0=1) (ha : AnalyticAt ℂ h 0) (hH : AnalyticAt ℂ H 0) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual (density h H) sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k))
      (ThinPartComplexVertex.ofReal (0,theta)) :=
  ThinPartVertexResidualDensity.finite_residual_analytic s coef a b c d i j k _ sigma _
    (ThinPartComplexVertex.ofReal_safe (0,theta) hc)
    (vertex_analytic h H theta hc hh ha hH) (vertex_ne h H theta hh)

/-- A ground instance with the actual Gamma constants and an actual branch-bearing
trial. The constant component functions here are a model, not the hypergeometric branches. -/
theorem vertex_model :
    let p := ThinPartComplexVertex.ofReal (0,0)
    density (fun _ => 1) (fun _ => 1) p≠0 ∧
    AnalyticAt ℂ (density (fun _ => 1) (fun _ => 1)) p ∧
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual
      (density (fun _ => 1) (fun _ => 1)) 0
      (fun w : CW => w.1 2*w.2 2)) p := by
  dsimp only
  have hp := ThinPartComplexVertex.ofReal_safe (0,0) (by norm_num)
  have ha := vertex_analytic (fun _ => 1) (fun _ => 1) 0 (by norm_num) rfl
    analyticAt_const analyticAt_const
  have hn := vertex_ne (fun _ => 1) (fun _ => 1) 0 rfl
  have hF : ContDiff ℂ ω (fun w : CW => w.1 2*w.2 2) :=
    (ThinPartComplexResidual.Pproj 2).contDiff.mul (ThinPartComplexResidual.Qproj 2).contDiff
  exact ⟨hn,ha,ThinPartVertexResidualDensity.residual_analytic _ _ _ _ hp ha hn hF.contDiffAt.analyticAt⟩

end Bolza.ThinPartVertexChartConstants
