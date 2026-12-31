/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexGaussTwoPoint
public import Bolza.ThinPartEllipseCorrection

/-! Ordinary tensor quadrature from actual slice integrals. Analytic expansions
and the finite rule's low moments remain explicit inputs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexGaussTensor
open Set Real MeasureTheory
open ThinPartVertexGaussModes (mode rule)
open ThinPartVertexGaussSeries (series)

def affine (u v t : ℝ) : ℝ := (v-u)/2*t+(u+v)/2

def quadrature (u v : ℝ) (N : ℕ) (x w : Fin N → ℝ) (f : ℝ → ℝ) : ℝ :=
  (v-u)/2*rule N x w (fun t => f (affine u v t))

def tensorIntegral (f : ℝ × ℝ → ℝ) (u v c d : ℝ) : ℝ :=
  ∫ s in u..v,∫ t in c..d,f (s,t)

def tensorRule (f : ℝ × ℝ → ℝ) (u v c d : ℝ)
    (Ns Nt : ℕ) (xs ws : Fin Ns → ℝ) (xt wt : Fin Nt → ℝ) : ℝ :=
  quadrature u v Ns xs ws (fun s => quadrature c d Nt xt wt (fun t => f (s,t)))

theorem affine_mem (u v t : ℝ) (huv : u≤v) (ht : t∈Icc (-1:ℝ) 1) :
    affine u v t∈Icc u v := by
  unfold affine
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr ht.1),
    mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr ht.2)]

/-- The real version uses the same compact clamping argument as
`ThinPartEllipseCorrection.iterated_integrable`,without a supplied integral law. -/
theorem iterated_integrable (f : ℝ × ℝ → ℝ) (u v c d : ℝ) (huv : u≤v)
    (hf : ContinuousOn f (Icc u v ×ˢ uIcc c d)) :
    IntervalIntegrable (fun s => ∫ t in c..d,f (s,t)) volume u v := by
  let H : ℝ → ℝ → ℝ := fun s t => f
    (projIcc u v huv s,projIcc (min c d) (max c d) min_le_max t)
  have hH : Continuous H.uncurry := by
    apply hf.comp_continuous (by fun_prop)
    intro p
    exact ⟨(projIcc u v huv p.1).property,
      (projIcc (min c d) (max c d) min_le_max p.2).property⟩
  have hi : Continuous (fun s => ∫ t in c..d,H s t) := by
    simp only [intervalIntegral,← integral_Icc_eq_integral_Ioc]
    exact (continuous_parametric_integral_of_continuous hH isCompact_Icc).sub
      (continuous_parametric_integral_of_continuous hH isCompact_Icc)
  apply (hi.intervalIntegrable u v).congr
  intro s hs
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [H,projIcc_of_mem huv ((uIcc_of_le huv) ▸ (uIoc_subset_uIcc hs)),
    projIcc_of_mem min_le_max ht,Subtype.coe_mk]

theorem slice_continuous (f : ℝ × ℝ → ℝ) (u v c d t : ℝ)
    (hf : ContinuousOn f (Icc u v ×ˢ Icc c d)) (ht : t∈Icc c d) :
    ContinuousOn (fun s => f (s,t)) (Icc u v) :=
  hf.comp (by fun_prop) (fun s hs => ⟨hs,ht⟩)

/-- Every evaluated slice and the outer quadrature function is integrable. -/
theorem quadrature_integrable (f : ℝ × ℝ → ℝ) (u v c d : ℝ)
    (huv : u≤v) (hcd : c≤d) (hf : ContinuousOn f (Icc u v ×ˢ Icc c d))
    (N : ℕ) (x w : Fin N → ℝ) (hx : ∀ i,x i∈Icc (-1:ℝ) 1) :
    IntervalIntegrable (fun s => quadrature c d N x w (fun t => f (s,t))) volume u v := by
  apply ContinuousOn.intervalIntegrable_of_Icc huv
  unfold quadrature rule
  apply ContinuousOn.const_mul
  apply continuousOn_finsetSum
  intro i hi
  exact (slice_continuous f u v c d _ hf (affine_mem c d (x i) hcd (hx i))).const_mul _

/-- Finite sums exchange with genuine integrals using the derived slice integrability. -/
theorem integral_quadrature (f : ℝ × ℝ → ℝ) (u v c d : ℝ)
    (huv : u≤v) (hcd : c≤d) (hf : ContinuousOn f (Icc u v ×ˢ Icc c d))
    (N : ℕ) (x w : Fin N → ℝ) (hx : ∀ i,x i∈Icc (-1:ℝ) 1) :
    (∫ s in u..v,quadrature c d N x w (fun t => f (s,t)))=
      quadrature c d N x w (fun t => ∫ s in u..v,f (s,t)) := by
  unfold quadrature rule
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · intro i hi
    exact ((slice_continuous f u v c d _ hf (affine_mem c d (x i) hcd (hx i))).intervalIntegrable_of_Icc huv).const_mul _

/-- Positive weights of total two propagate a pointwise scalar bound. -/
theorem quadrature_bound (u v : ℝ) (huv : u≤v) (N : ℕ) (x w : Fin N → ℝ)
    (hw : ∀ i,0≤w i) (hs : ∑ i,w i=2) (g : ℝ → ℝ) (E : ℝ)
    (hg : ∀ i,|g (affine u v (x i))|≤E) :
    |quadrature u v N x w g|≤(v-u)*E := by
  have hb : |rule N x w (fun t => g (affine u v t))|≤2*E := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      (∑ i,|w i*g (affine u v (x i))|)≤∑ i,w i*E := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (hg i) (hw i)
      _=2*E := by rw [←Finset.sum_mul,hs]
  unfold quadrature
  rw [abs_mul,abs_of_nonneg (by linarith : 0≤(v-u)/2)]
  nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : 0≤(v-u)/2)]

/-- The tensor error is derived by an ordered slice split; no Fubini or
preassembled tensor error identity is assumed. -/
theorem tensor_bound (f : ℝ × ℝ → ℝ) (u v c d : ℝ) (huv : u<v) (hcd : c<d)
    (hf : ContinuousOn f (Icc u v ×ˢ Icc c d))
    (Ns Nt : ℕ) (xs ws : Fin Ns → ℝ) (xt wt : Fin Nt → ℝ)
    (htnodes : ∀ i,xt i∈Icc (-1:ℝ) 1) (htpos : ∀ i,0≤wt i) (htsum : ∑ i,wt i=2)
    (Es Et : ℝ)
    (hInner : ∀ s∈Icc u v,|(∫ t in c..d,f (s,t))-
      quadrature c d Nt xt wt (fun t => f (s,t))|≤Et)
    (hOuter : ∀ i,|(∫ s in u..v,f (s,affine c d (xt i)))-
      quadrature u v Ns xs ws (fun s => f (s,affine c d (xt i)))|≤Es) :
    |tensorIntegral f u v c d-tensorRule f u v c d Ns Nt xs ws xt wt|≤
      (v-u)*Et+(d-c)*Es := by
  have hi := iterated_integrable f u v c d huv.le (by simpa only [uIcc_of_le hcd.le] using hf)
  have hq := quadrature_integrable f u v c d huv.le hcd.le hf Nt xt wt htnodes
  have hdiff : |tensorIntegral f u v c d-
      (∫ s in u..v,quadrature c d Nt xt wt (fun t => f (s,t)))|≤(v-u)*Et := by
    rw [tensorIntegral,←intervalIntegral.integral_sub hi hq]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a:=u) (b:=v) (C:=Et)
      (f:=fun s => (∫ t in c..d,f (s,t))-quadrature c d Nt xt wt (fun t => f (s,t)))
      (fun s hs => by simpa only [Real.norm_eq_abs] using
        (hInner s ((uIcc_of_le huv.le) ▸ (uIoc_subset_uIcc hs))))
    simpa only [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr huv),mul_comm] using hb
  have hswap : tensorRule f u v c d Ns Nt xs ws xt wt=
      quadrature c d Nt xt wt (fun t => quadrature u v Ns xs ws (fun s => f (s,t))) := by
    simp only [tensorRule,quadrature,rule,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have heq : quadrature c d Nt xt wt
      (fun t => (∫ s in u..v,f (s,t))-quadrature u v Ns xs ws (fun s => f (s,t)))=
      (∫ s in u..v,quadrature c d Nt xt wt (fun t => f (s,t)))-
        tensorRule f u v c d Ns Nt xs ws xt wt := by
    rw [integral_quadrature f u v c d huv.le hcd.le hf Nt xt wt htnodes]
    rw [hswap]
    simp only [quadrature,rule,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
  have hb := quadrature_bound c d hcd.le Nt xt wt htpos htsum
    (fun t => (∫ s in u..v,f (s,t))-quadrature u v Ns xs ws (fun s => f (s,t))) Es hOuter
  rw [heq] at hb
  exact (abs_sub_le _ _ _).trans (add_le_add hdiff hb)

/-- Explicit coordinate coefficient families discharge both slice error bounds.
The physical half-widths and the signed exponent are retained. -/
theorem gauss_tensor_of_expansion (f : ℝ × ℝ → ℝ) (u v c d : ℝ)
    (huv : u<v) (hcd : c<d) (hf : ContinuousOn f (Icc u v ×ˢ Icc c d))
    (N n : ℕ) (x w : Fin N → ℝ) (hnodes : ∀ i,x i∈Icc (-1:ℝ) 1)
    (hpos : ∀ i,0≤w i) (hs : ∑ i,w i=2)
    (sigma : Equiv.Perm (Fin N)) (hx : ∀ i,x (sigma i) = -x i) (hw : ∀ i,w (sigma i)=w i)
    (hn : 2≤n) (rho Ms Mt : ℝ) (hr : 1<rho) (hMs : 0≤Ms) (hMt : 0≤Mt)
    (as_ at_ : ℝ → ℕ → ℝ)
    (has : ∀ t∈Icc c d,∀ k,|as_ t k|≤2*Ms*(rho⁻¹)^k)
    (hat : ∀ s∈Icc u v,∀ k,|at_ s k|≤2*Mt*(rho⁻¹)^k)
    (hexact : ∀ j<n,(∫ t in (-1:ℝ)..1,mode (2*j) t)=rule N x w (mode (2*j)))
    (hexps : ∀ t∈Icc c d,∀ z∈Icc (-1:ℝ) 1,f (affine u v z,t)=series (as_ t) z)
    (hexpt : ∀ s∈Icc u v,∀ z∈Icc (-1:ℝ) 1,f (s,affine c d z)=series (at_ s) z) :
    |tensorIntegral f u v c d-tensorRule f u v c d N N x w x w|≤
      ((64/15:ℝ)*rho^(2-2*(n:ℤ))/(rho^2-1))*
        (((v-u)/2*Ms)*(d-c)+((d-c)/2*Mt)*(v-u)) := by
  have hb := tensor_bound f u v c d huv hcd hf N N x w x w hnodes hpos hs
    ((v-u)/2*((64/15:ℝ)*Ms*rho^(2-2*(n:ℤ))/(rho^2-1)))
    ((d-c)/2*((64/15:ℝ)*Mt*rho^(2-2*(n:ℤ))/(rho^2-1)))
    (fun s hs' => ThinPartVertexGaussSeries.affine_gauss_of_expansion N n x w hnodes hpos hs
      sigma hx hw hn rho Mt hr hMt (at_ s) (hat s hs') hexact c d hcd
      (fun t => f (s,t)) (hexpt s hs'))
    (fun i => ThinPartVertexGaussSeries.affine_gauss_of_expansion N n x w hnodes hpos hs
      sigma hx hw hn rho Ms hr hMs (as_ (affine c d (x i)))
      (has _ (affine_mem c d (x i) hcd.le (hnodes i))) hexact u v huv
      (fun s => f (s,affine c d (x i)))
      (hexps _ (affine_mem c d (x i) hcd.le (hnodes i))))
  convert hb using 1;ring

/-- The literal tensor rule keeps exactly the product of physical half-widths. -/
theorem tensorRule_sum (f : ℝ × ℝ → ℝ) (u v c d : ℝ)
    (Ns Nt : ℕ) (xs ws : Fin Ns → ℝ) (xt wt : Fin Nt → ℝ) :
    tensorRule f u v c d Ns Nt xs ws xt wt=
      ((v-u)/2*((d-c)/2))*∑ i,∑ j,ws i*wt j*f (affine u v (xs i),affine c d (xt j)) := by
  simp only [tensorRule,quadrature,rule,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem series_scaled (a : ℕ → ℝ) (b z : ℝ) :
    series (fun k => b*a k) z=b*series a z := by
  unfold series ThinPartVertexGaussSeries.term
  simp only [←mul_add,mul_assoc,tsum_mul_left]

/-- Both coordinate fourth modes have nonzero quadrature error. -/
theorem tensor_nonzero :
    |tensorIntegral (fun p => mode 4 p.1*mode 4 p.2) (-1) 1 (-1) 1-
      tensorRule (fun p => mode 4 p.1*mode 4 p.2) (-1) 1 (-1) 1 2 2
        ThinPartVertexGaussTwoPoint.points ThinPartVertexGaussTwoPoint.weights
        ThinPartVertexGaussTwoPoint.points ThinPartVertexGaussTwoPoint.weights|=4864/2025 := by
  have hi := ThinPartVertexGaussModes.even_integral 2 (by norm_num)
  norm_num at hi
  have he (i : Fin 2) : mode 4 (ThinPartVertexGaussTwoPoint.points i)=(-7/9:ℝ) := by
    rw [ThinPartVertexGaussTwoPoint.mode_four _ (ThinPartVertexGaussTwoPoint.points_mem i),
      show (ThinPartVertexGaussTwoPoint.points i)^4=((ThinPartVertexGaussTwoPoint.points i)^2)^2 by ring,
      ThinPartVertexGaussTwoPoint.points_square]
    norm_num
  simp only [tensorIntegral,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
  rw [hi,tensorRule_sum]
  norm_num [affine,ThinPartVertexGaussTwoPoint.weights,Fin.sum_univ_two,he]

/-- The same nonzero two-coordinate model exercises the coefficient theorem. -/
theorem tensor_actual_bound :
    |tensorIntegral (fun p => mode 4 p.1*mode 4 p.2) (-1) 1 (-1) 1-
      tensorRule (fun p => mode 4 p.1*mode 4 p.2) (-1) 1 (-1) 1 2 2
        ThinPartVertexGaussTwoPoint.points ThinPartVertexGaussTwoPoint.weights
        ThinPartVertexGaussTwoPoint.points ThinPartVertexGaussTwoPoint.weights|≤1024/45 := by
  have hc (t : ℝ) (k : ℕ) : |mode 4 t*ThinPartVertexGaussTwoPoint.coefficients k|≤
      2*(16:ℝ)*((2:ℝ)⁻¹)^k := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (ThinPartVertexGaussModes.mode_bound _ _) (abs_nonneg _)).trans
      (by simpa using ThinPartVertexGaussTwoPoint.coefficient_bound k)
  have hexp (t z : ℝ) : mode 4 z*mode 4 t=
      series (fun k => mode 4 t*ThinPartVertexGaussTwoPoint.coefficients k) z := by
    rw [series_scaled,ThinPartVertexGaussTwoPoint.series_coefficients,mul_comm]
  have hcont : Continuous (fun p : ℝ × ℝ => mode 4 p.1*mode 4 p.2) :=
    ((ThinPartVertexGaussModes.mode_continuous 4).comp continuous_fst).mul
      ((ThinPartVertexGaussModes.mode_continuous 4).comp continuous_snd)
  have h := gauss_tensor_of_expansion (fun p => mode 4 p.1*mode 4 p.2) (-1) 1 (-1) 1
    (by norm_num) (by norm_num)
    hcont.continuousOn
    2 2 ThinPartVertexGaussTwoPoint.points ThinPartVertexGaussTwoPoint.weights
    ThinPartVertexGaussTwoPoint.points_mem (by intro i;norm_num [ThinPartVertexGaussTwoPoint.weights])
    (by norm_num [ThinPartVertexGaussTwoPoint.weights,Fin.sum_univ_two])
    ThinPartVertexGaussTwoPoint.reflection ThinPartVertexGaussTwoPoint.symmetry.1
    ThinPartVertexGaussTwoPoint.symmetry.2 (by norm_num) 2 16 16
    (by norm_num) (by norm_num) (by norm_num)
    (fun t k => mode 4 t*ThinPartVertexGaussTwoPoint.coefficients k)
    (fun s k => mode 4 s*ThinPartVertexGaussTwoPoint.coefficients k)
    (fun t ht k => hc t k) (fun s hs k => hc s k) ThinPartVertexGaussTwoPoint.exact_low
    (fun t ht z hz => by simpa [affine] using hexp t z)
    (fun s hs z hz => by simpa [affine,mul_comm] using hexp s z)
  norm_num at h
  exact h

/-- Real-part transport uses actual complex slice and outer integrability. -/
theorem real_part_integral (G : ℝ × ℝ → ℂ) (u v c d : ℝ) (huv : u≤v) (hcd : c≤d)
    (hG : ContinuousOn G (Icc u v ×ˢ Icc c d)) :
    tensorIntegral (fun p => (G p).re) u v c d=(∫ s in u..v,∫ t in c..d,G (s,t)).re := by
  have hi := ThinPartEllipseCorrection.iterated_integrable G u v c d huv
    (by simpa only [uIcc_of_le hcd] using hG)
  have he := Complex.reCLM.intervalIntegral_comp_comm hi
  simp only [Complex.reCLM_apply] at he
  change (∫ s in u..v,∫ t in c..d,(G (s,t)).re)=_
  rw [←he]
  apply intervalIntegral.integral_congr
  intro s hs
  change (∫ t in c..d,Complex.reCLM (G (s,t)))=Complex.reCLM (∫ t in c..d,G (s,t))
  apply Complex.reCLM.intervalIntegral_comp_comm
  apply ContinuousOn.intervalIntegrable_of_Icc hcd
  exact hG.comp (by fun_prop) (fun t ht => ⟨(uIcc_of_le huv) ▸ hs,ht⟩)

end Bolza.ThinPartVertexGaussTensor
