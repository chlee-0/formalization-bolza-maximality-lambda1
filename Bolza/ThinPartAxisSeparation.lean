/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartMinimizingAxis

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAxisSeparation
open Topology Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open ThinPartFermi ThinPartFermiQuotient ThinPartFermiPaths ThinPartEmbeddedCollar
open ThinPartAmbientCharts ThinPartUniformizingAction ThinPartHyperbolicNormalForm
open ThinPartMinimizingAxis

/-- The literal complete native axis. -/
def nativeAxis : Set ℍ := {z | z.re = 0}

/-- Every point on the native axis has an actual Fermi core parameter. -/
theorem nativeAxis_range (ell : ℝ) [NeZero ell] :
    Set.range (fun t : ℝ => lift ell (0,t)) = nativeAxis := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    change (lift ell (0,t)).re = 0
    simp [lift_re,x]
  · intro hz
    have hr : radius z = 0 := by simp [radius,show z.re = 0 from hz]
    refine ⟨(inverse ell z).2,?_⟩
    have hh := inverse_right ell (NeZero.ne ell) z
    change lift ell (radius z,(inverse ell z).2) = z at hh
    simpa only [hr] using hh

/-- The actual embedded core identifies its whole axis stabilizer with the cyclic subgroup. -/
theorem axis_stabilizer (ell : ℝ) [NeZero ell] (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (hΓ : periodGroup ell ≤ Γ) (h : LocalDisjoint Γ)
    (hc : Function.Injective (coreCircle ell Γ hΓ))
    (g : ℍ ≃ᵢ ℍ) (hg : g ∈ Γ) (s t : ℝ)
    (he : g (lift ell (0,s)) = lift ell (0,t)) : g ∈ periodGroup ell := by
  have hq : projectedAxis ell Γ hΓ s = projectedAxis ell Γ hΓ t :=
    (ambientProjection_eq_iff Γ _ _).mpr ⟨⟨g,hg⟩,he⟩
  have hst : (s : UnitAddCircle) = (t : UnitAddCircle) := hc (by
    rw [coreCircle_coe,coreCircle_coe]
    exact hq)
  obtain ⟨n,hn⟩ := (circle_eq_iff s t).mp hst
  let k : ℍ ≃ᵢ ℍ := shiftEquiv ell n
  have hk : k ∈ periodGroup ell := (periodGroup_iff ell _).mpr ⟨n,rfl⟩
  have hke : k (lift ell (0,s)) = lift ell (0,t) := by
    change shift ell n (lift ell (0,s)) = _
    rw [← lift_add,← hn]
  have hfix : g⁻¹*k ∈ Γ := Γ.mul_mem (Γ.inv_mem hg) (hΓ hk)
  have hf : (g⁻¹*k) (lift ell (0,s)) = lift ell (0,s) := by
    change g.symm (k (lift ell (0,s))) = _
    rw [hke,← he,g.symm_apply_apply]
  have hid := localDisjoint_free Γ h ⟨g⁻¹*k,hfix⟩ (lift ell (0,s)) hf
  have hval : g⁻¹*k = 1 := congrArg Subtype.val hid
  have hkg : k = g := by
    calc
      k = g*(g⁻¹*k) := by group
      _ = g := by rw [hval,mul_one]
  exact hkg ▸ hk

/-- Noncyclic translates of the actual native axis are disjoint before any width estimate. -/
theorem noncyclic_axes_disjoint (ell : ℝ) [NeZero ell] (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (hΓ : periodGroup ell ≤ Γ) (h : LocalDisjoint Γ)
    (hc : Function.Injective (coreCircle ell Γ hΓ))
    (g : ℍ ≃ᵢ ℍ) (hg : g ∈ Γ) (hne : g ∉ periodGroup ell) :
    Disjoint (g '' nativeAxis) nativeAxis := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,rfl⟩ hgu
  rw [← nativeAxis_range ell] at hu hgu
  obtain ⟨s,hs⟩ := hu
  obtain ⟨t,ht⟩ := hgu
  change lift ell (0,s) = u at hs
  change lift ell (0,t) = g u at ht
  exact hne (axis_stabilizer ell Γ hΓ h hc g hg s t (by rw [hs,ht]))

/-- The sharp all-motion minimum supplies actual noncyclic axis disjointness. -/
theorem minimizing_axes_disjoint (ell : ℝ) [NeZero ell] (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (hΓ : periodGroup ell ≤ Γ) (h : LocalDisjoint Γ) (hell : 0 < ell)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z))
    (g : ℍ ≃ᵢ ℍ) (hg : g ∈ Γ) (hne : g ∉ periodGroup ell) :
    Disjoint (g '' nativeAxis) nativeAxis :=
  noncyclic_axes_disjoint ell Γ hΓ h (coreCircle_injective ell Γ hΓ hell hmin) g hg hne

/-- Literal actual SL2 imaginary-coordinate formula, with its positive denominator. -/
theorem native_im (g : SL(2,ℝ)) (z : ℍ) :
    (nativeSL2 g z).im = z.im / ((g 1 0*z.re+g 1 1)^2+(g 1 0*z.im)^2) := by
  change ((g • z : ℍ) : ℂ).im = _
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply,Complex.div_im,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,zero_mul,mul_zero,zero_add,add_zero,
    sub_zero,Complex.normSq_apply]
  have hnum : g 0 0*z.im*(g 1 0*z.re+g 1 1)-(g 0 0*z.re+g 0 1)*(g 1 0*z.im) = z.im := by
    linear_combination z.im * determinant g
  rw [← sub_div,hnum]
  ring

/-- Literal actual SL2 real-coordinate formula on the same native point. -/
theorem native_re (g : SL(2,ℝ)) (z : ℍ) :
    (nativeSL2 g z).re = ((g 0 0*z.re+g 0 1)*(g 1 0*z.re+g 1 1)+g 0 0*g 1 0*z.im^2) /
      ((g 1 0*z.re+g 1 1)^2+(g 1 0*z.im)^2) := by
  change ((g • z : ℍ) : ℂ).re = _
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply,Complex.div_re,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,zero_mul,mul_zero,zero_add,add_zero,
    sub_zero,Complex.normSq_apply]
  congr 1
  ring

/-- The actual Fermi radius ratio has a denominator-free transformed numerator. -/
theorem native_ratio (g : SL(2,ℝ)) (z : ℍ) :
    (nativeSL2 g z).re/(nativeSL2 g z).im =
      ((g 0 0*z.re+g 0 1)*(g 1 0*z.re+g 1 1)+g 0 0*g 1 0*z.im^2)/z.im := by
  have hn : (g 1 0*z.re+g 1 1)^2+(g 1 0*z.im)^2 ≠ 0 := by
    intro hz
    have hh := native_im g z
    rw [hz,div_zero] at hh
    exact (ne_of_gt (nativeSL2 g z).im_pos) hh
  rw [native_re,native_im]
  generalize hden : ((g 1 0*z.re+g 1 1)^2+(g 1 0*z.im)^2) = N at hn ⊢
  field_simp [hn,z.im_ne_zero]
  <;> ring

/-- Actual strip membership is the strict literal ratio bound. -/
theorem upperStrip_ratio (W : ℝ) (z : ℍ) :
    z ∈ upperStrip W ↔ |z.re/z.im| < Real.sinh W := by
  change (-W < Real.arsinh (z.re/z.im) ∧ Real.arsinh (z.re/z.im) < W) ↔ _
  rw [abs_lt]
  constructor
  · intro hz
    constructor
    · simpa only [Real.sinh_neg,Real.sinh_arsinh] using Real.sinh_lt_sinh.mpr hz.1
    · simpa only [Real.sinh_arsinh] using Real.sinh_lt_sinh.mpr hz.2
  · intro hz
    constructor
    · simpa only [Real.sinh_neg,Real.sinh_arsinh] using (Real.sinh_lt_sinh.mp
        (show Real.sinh (-W) < Real.sinh (Real.arsinh (z.re/z.im)) from by simpa using hz.1))
    · exact Real.sinh_lt_sinh.mp (by simpa using hz.2)

/-- An elementary real inequality controlling two actual strip ratios. -/
theorem ratio_barrier (C v q U V S : ℝ) (hS : 0 < S)
    (hv : |v| < S) (hq : |q| < S)
    (hsum : U+V = q-C*v) (hprod : 4*U*V = (C^2-1)*(1+v^2)) :
    |C| < 1+2*S^2 := by
  have hsum2 := congrArg (fun a : ℝ => a^2) hsum
  have hquad : C^2 ≤ 1+q^2+v^2-2*C*q*v := by
    nlinarith [sq_nonneg (U-V)]
  have hv2 : v^2 < S^2 := by nlinarith [abs_lt.mp hv, sq_abs v]
  have hq2 : q^2 < S^2 := by nlinarith [abs_lt.mp hq, sq_abs q]
  have hv0 := abs_nonneg v
  have hq0 := abs_nonneg q
  have hprodlt : |q| *|v| < S^2 := by nlinarith
  have hcross : -C*q*v ≤ |C| *(|q| *|v|) := by
    have hh := neg_le_abs (C*q*v)
    simpa only [abs_mul,mul_assoc,neg_mul] using hh
  have hcross' : -C*q*v ≤ |C| *S^2 :=
    hcross.trans (mul_le_mul_of_nonneg_left hprodlt.le (abs_nonneg C))
  have hC := abs_nonneg C
  have hCsq := sq_abs C
  by_contra hn
  have hbound : 1+2*S^2 ≤ |C| := le_of_not_gt hn
  have hp := mul_nonneg (sub_nonneg.mpr hbound) (show 0 ≤ |C|+1 by positivity)
  nlinarith

/-- A literal transformed-ratio relation yields the exact open interval for the matrix product bc. -/
theorem strip_product_bound (a b c d y v q S : ℝ) (hdet : a*d-b*c = 1)
    (hy : 0 < y) (hS : 0 < S) (hv : |v| < S) (hq : |q| < S)
    (he : q*y = a*c*y^2*(1+v^2)+(a*d+b*c)*v*y+b*d) :
    -1-S^2 < b*c ∧ b*c < S^2 := by
  let C := a*d+b*c
  let U := a*c*y*(1+v^2)
  let V := b*d/y
  have hsum : U+V = q-C*v := by
    have hd : b*d/y = q-C*v-a*c*y*(1+v^2) := by
      apply (div_eq_iff (ne_of_gt hy)).mpr
      dsimp [C]
      linear_combination -he
    dsimp [U,V]
    rw [hd]
    ring
  have hC : C^2-1 = 4*a*d*b*c := by
    dsimp [C]
    nlinarith [congrArg (fun x : ℝ => x^2) hdet]
  have hprod : 4*U*V = (C^2-1)*(1+v^2) := by
    rw [hC]
    dsimp [U,V]
    field_simp [ne_of_gt hy]
    <;> ring
  have hb := abs_lt.mp (ratio_barrier C v q U V S hS hv hq hsum hprod)
  dsimp [C] at hb
  constructor <;> nlinarith [hb.1,hb.2]

/-- Overlap of two actual open Fermi strips forces the quantitative interval for bc. -/
theorem overlap_product_bound (g : SL(2,ℝ)) (W : ℝ) (hW : 0 < W) (z : ℍ)
    (hz : z ∈ upperStrip W) (hgz : nativeSL2 g z ∈ upperStrip W) :
    -1-(Real.sinh W)^2 < g 0 1*g 1 0 ∧ g 0 1*g 1 0 < (Real.sinh W)^2 := by
  have hr := native_ratio g z
  apply strip_product_bound (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.im
    (z.re/z.im) ((nativeSL2 g z).re/(nativeSL2 g z).im) (Real.sinh W)
    (determinant g) z.im_pos (by simpa only [Real.sinh_zero] using Real.sinh_lt_sinh.mpr hW)
    ((upperStrip_ratio W z).mp hz) ((upperStrip_ratio W _).mp hgz)
  rw [hr]
  field_simp [z.im_ne_zero]
  <;> ring

/-- Interlacing matrix endpoints give an actual intersection of the two complete native axes. -/
theorem interlacing_axes_intersect (g : SL(2,ℝ))
    (hlo : -1 < g 0 1*g 1 0) (hhi : g 0 1*g 1 0 < 0) :
    (nativeSL2 g '' nativeAxis ∩ nativeAxis).Nonempty := by
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  have hd : a*d-b*c = 1 := determinant g
  have hm : a*c*(b*d) < 0 := by
    have hh := mul_neg_of_pos_of_neg (show 0 < a*d by dsimp [a,b,c,d] at *; linarith) hhi
    convert hh using 1 <;> dsimp [a,b,c,d] <;> ring
  have hac : a*c ≠ 0 := by intro hn; rw [hn,zero_mul] at hm; linarith
  have hr : 0 < -(b*d)/(a*c) := by
    rcases mul_neg_iff.mp hm with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact div_pos (by linarith) ha
    · exact div_pos_of_neg_of_neg (by linarith) ha
  let y := Real.sqrt (-(b*d)/(a*c))
  have hy : 0 < y := Real.sqrt_pos.mpr hr
  have hysq : y^2 = -(b*d)/(a*c) := Real.sq_sqrt hr.le
  have hcanc : a*c*y^2+b*d = 0 := by
    rw [hysq]
    have ha := (mul_ne_zero_iff.mp hac).1
    have hc := (mul_ne_zero_iff.mp hac).2
    field_simp [ha,hc]
    <;> ring
  let z : ℍ := ⟨(y : ℂ)*Complex.I,by simpa using hy⟩
  have hz : z.re = 0 := by simp [z]
  have hzi : z.im = y := by simp [z]
  have hratio : (nativeSL2 g z).re/(nativeSL2 g z).im = 0 := by
    rw [native_ratio,hz,hzi]
    simp only [mul_zero,zero_add]
    change (b*d+a*c*y^2)/y = 0
    rw [show b*d+a*c*y^2 = 0 by linarith,zero_div]
  have hgaxis : nativeSL2 g z ∈ nativeAxis :=
    (div_eq_zero_iff.mp hratio).resolve_right (ne_of_gt (nativeSL2 g z).im_pos)
  exact ⟨nativeSL2 g z,⟨z,hz,rfl⟩,hgaxis⟩

/-- Actual axis disjointness excludes the interlacing interval for the matrix product. -/
theorem noninterlacing_product (g : SL(2,ℝ))
    (hd : Disjoint (nativeSL2 g '' nativeAxis) nativeAxis) :
    g 0 1*g 1 0 ≤ -1 ∨ 0 ≤ g 0 1*g 1 0 := by
  by_contra hn
  push_neg at hn
  obtain ⟨z,hz⟩ := interlacing_axes_intersect g hn.1 hn.2
  exact (Set.disjoint_left.mp hd) hz.1 hz.2

/-- Literal matrix products used in the collar trace comparison. -/
def periodCommutator (ell : ℝ) (g : SL(2,ℝ)) : SL(2,ℝ) :=
  periodMatrix ell*g*(periodMatrix ell)⁻¹*g⁻¹

def periodPair (ell : ℝ) (g : SL(2,ℝ)) : SL(2,ℝ) :=
  periodMatrix ell*g*periodMatrix ell*g⁻¹

theorem commutator_trace_raw (ell : ℝ) (g : SL(2,ℝ)) :
    trace (periodCommutator ell g) = 2*(g 0 0*g 1 1)-
      ((Real.exp (ell/2))^2+((Real.exp (ell/2))⁻¹)^2)*(g 0 1*g 1 0) := by
  simp [trace,periodCommutator,periodMatrix,Matrix.SpecialLinearGroup.SL2_inv_expl,
    Matrix.SpecialLinearGroup.diag2_coe',Matrix.mul_apply,Matrix.vecMul,
    dotProduct,Fin.sum_univ_two]
  field_simp [Real.exp_ne_zero]
  <;> ring

theorem pair_trace_raw (ell : ℝ) (g : SL(2,ℝ)) :
    trace (periodPair ell g) =
      ((Real.exp (ell/2))^2+((Real.exp (ell/2))⁻¹)^2)*(g 0 0*g 1 1)-2*(g 0 1*g 1 0) := by
  simp [trace,periodPair,periodMatrix,Matrix.SpecialLinearGroup.SL2_inv_expl,
    Matrix.SpecialLinearGroup.diag2_coe',Matrix.mul_apply,Matrix.vecMul,
    dotProduct,Fin.sum_univ_two]
  field_simp [Real.exp_ne_zero]
  <;> ring

/-- The matrix exponent ell/2 gives the precise classical collar trace coefficient. -/
theorem period_trace_coefficient (ell : ℝ) :
    (Real.exp (ell/2))^2+((Real.exp (ell/2))⁻¹)^2 = 2+4*(Real.sinh (ell/2))^2 := by
  rw [Real.sinh_eq,Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  <;> ring

theorem commutator_trace (ell : ℝ) (g : SL(2,ℝ)) :
    trace (periodCommutator ell g) = 2-4*(Real.sinh (ell/2))^2*(g 0 1*g 1 0) := by
  rw [commutator_trace_raw,period_trace_coefficient]
  linear_combination 2*determinant g

theorem pair_trace (ell : ℝ) (g : SL(2,ℝ)) :
    trace (periodPair ell g) = 2+4*(Real.sinh (ell/2))^2*(g 0 0*g 1 1) := by
  rw [pair_trace_raw,period_trace_coefficient]
  linear_combination 2*determinant g

/-- Absolute trace at least two forces the needed quantitative margin off the interlacing interval. -/
theorem trace_margin (k m : ℝ) (hk : 0 < k) (hm : m < -1 ∨ 0 < m)
    (hP : 2 ≤ |2-4*k*m|) (hQ : 2 ≤ |2+4*k*(m+1)|) :
    1 ≤ k*m ∨ 1 ≤ k*(-1-m) := by
  rcases hm with hm | hm
  · right
    by_contra hn
    have hn' : k*(-1-m) < 1 := lt_of_not_ge hn
    have hneg : k*(m+1) < 0 := mul_neg_of_pos_of_neg hk (by linarith)
    have hh : |2+4*k*(m+1)| < 2 := abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
    linarith
  · left
    by_contra hn
    have hn' : k*m < 1 := lt_of_not_ge hn
    have hpos : 0 < k*m := mul_pos hk hm
    have hh : |2-4*k*m| < 2 := abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
    linarith

/-- An actual overlapping point contradicts the classical strict collar product whenever
both noninterlacing trace margins have been derived. -/
theorem no_overlap_of_margin (ell W : ℝ) (hell : 0 < ell) (hW : 0 < W)
    (hcollar : Real.sinh (ell/2)*Real.sinh W < 1) (g : SL(2,ℝ))
    (hm : 1 ≤ (Real.sinh (ell/2))^2*(g 0 1*g 1 0) ∨
      1 ≤ (Real.sinh (ell/2))^2*(-1-g 0 1*g 1 0)) :
    Disjoint (nativeSL2 g '' upperStrip W) (upperStrip W) := by
  apply Set.disjoint_left.mpr
  rintro u ⟨z,hz,rfl⟩ hgz
  have hb := overlap_product_bound g W hW z hz hgz
  have ha : 0 < Real.sinh (ell/2) := by simpa only [Real.sinh_zero] using Real.sinh_lt_sinh.mpr (half_pos hell)
  have hS : 0 < Real.sinh W := by simpa only [Real.sinh_zero] using Real.sinh_lt_sinh.mpr hW
  have hK : 0 < (Real.sinh (ell/2))^2 := sq_pos_of_pos ha
  have hmul : (Real.sinh (ell/2))^2*(Real.sinh W)^2 < 1 := by
    have hh := mul_self_lt_mul_self (mul_pos ha hS).le hcollar
    nlinarith
  rcases hm with hm | hm
  · have hh := mul_lt_mul_of_pos_left hb.2 hK
    linarith
  · have hh := mul_lt_mul_of_pos_left (show -1-g 0 1*g 1 0 < (Real.sinh W)^2 by linarith [hb.1]) hK
    linarith

/-- Either actual sign of the period lift puts both literal trace products in the source. -/
theorem trace_products_mem (Λ : Subgroup SL(2,ℝ)) (ell : ℝ)
    (hp : periodMatrix ell ∈ Λ ∨ -periodMatrix ell ∈ Λ)
    (g : SL(2,ℝ)) (hg : g ∈ Λ) :
    periodCommutator ell g ∈ Λ ∧ periodPair ell g ∈ Λ := by
  rcases hp with hp | hp
  · exact ⟨Λ.mul_mem (Λ.mul_mem (Λ.mul_mem hp hg) (Λ.inv_mem hp)) (Λ.inv_mem hg),
      Λ.mul_mem (Λ.mul_mem (Λ.mul_mem hp hg) hp) (Λ.inv_mem hg)⟩
  · have hP := Λ.mul_mem (Λ.mul_mem (Λ.mul_mem hp hg) (Λ.inv_mem hp)) (Λ.inv_mem hg)
    have hQ := Λ.mul_mem (Λ.mul_mem (Λ.mul_mem hp hg) hp) (Λ.inv_mem hg)
    constructor
    · simpa [periodCommutator] using hP
    · simpa [periodPair] using hQ

/-- A trace-two source element is the identity when every nonidentity source trace is strict. -/
theorem trace_two_eq_one (Λ : Subgroup SL(2,ℝ))
    (ht : ∀ g ∈ Λ, g ≠ 1 → 2 < |trace g|)
    (g : SL(2,ℝ)) (hg : g ∈ Λ) (he : trace g = 2) : g = 1 := by
  by_contra hn
  have hh := ht g hg hn
  rw [he,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  linarith

/-- Commuting with a positive literal period forces diagonal entries off the axis to vanish. -/
theorem commutator_identity_entries (ell : ℝ) (hell : 0 < ell) (g : SL(2,ℝ))
    (he : periodCommutator ell g = 1) : g 0 1 = 0 ∧ g 1 0 = 0 := by
  have hc : periodMatrix ell*g = g*periodMatrix ell := by
    calc
      _ = (periodCommutator ell g*g)*periodMatrix ell := by dsimp [periodCommutator]; group
      _ = _ := by rw [he,one_mul]
  have h01 := congrArg (fun k : SL(2,ℝ) => k 0 1) hc
  have h10 := congrArg (fun k : SL(2,ℝ) => k 1 0) hc
  simp [periodMatrix,Matrix.SpecialLinearGroup.diag2_coe',Matrix.mul_apply,
    Matrix.vecMul,dotProduct,Fin.sum_univ_two] at h01 h10
  have hE : 1 < Real.exp (ell/2) := Real.one_lt_exp_iff.mpr (half_pos hell)
  have hI : (Real.exp (ell/2))⁻¹ < 1 := (inv_lt_one₀ (Real.exp_pos _)).mpr hE
  have hdiff : Real.exp (ell/2)-(Real.exp (ell/2))⁻¹ ≠ 0 := by linarith
  constructor
  · exact (mul_eq_zero.mp (show (Real.exp (ell/2)-(Real.exp (ell/2))⁻¹)*g 0 1=0 by linarith)).resolve_left hdiff
  · exact (mul_eq_zero.mp (show (Real.exp (ell/2)-(Real.exp (ell/2))⁻¹)*g 1 0=0 by linarith)).resolve_left hdiff

/-- Conjugating a positive period to its inverse forces the complementary entries to vanish. -/
theorem pair_identity_entries (ell : ℝ) (hell : 0 < ell) (g : SL(2,ℝ))
    (he : periodPair ell g = 1) : g 0 0 = 0 ∧ g 1 1 = 0 := by
  have hc : periodMatrix ell*g = g*(periodMatrix ell)⁻¹ := by
    calc
      _ = (periodPair ell g*g)*(periodMatrix ell)⁻¹ := by dsimp [periodPair]; group
      _ = _ := by rw [he,one_mul]
  have h00 := congrArg (fun k : SL(2,ℝ) => k 0 0) hc
  have h11 := congrArg (fun k : SL(2,ℝ) => k 1 1) hc
  simp [periodMatrix,Matrix.SpecialLinearGroup.SL2_inv_expl,
    Matrix.SpecialLinearGroup.diag2_coe',Matrix.mul_apply,Matrix.vecMul,dotProduct,
    Fin.sum_univ_two] at h00 h11
  have hE : 1 < Real.exp (ell/2) := Real.one_lt_exp_iff.mpr (half_pos hell)
  have hI : (Real.exp (ell/2))⁻¹ < 1 := (inv_lt_one₀ (Real.exp_pos _)).mpr hE
  have hdiff : Real.exp (ell/2)-(Real.exp (ell/2))⁻¹ ≠ 0 := by linarith
  constructor
  · exact (mul_eq_zero.mp (show (Real.exp (ell/2)-(Real.exp (ell/2))⁻¹)*g 0 0=0 by linarith)).resolve_left hdiff
  · exact (mul_eq_zero.mp (show (Real.exp (ell/2)-(Real.exp (ell/2))⁻¹)*g 1 1=0 by linarith)).resolve_left hdiff

/-- Diagonal and anti-diagonal matrices both send the genuine native origin into its axis. -/
theorem axis_origin_of_entries (g : SL(2,ℝ))
    (he : (g 0 1 = 0 ∧ g 1 0 = 0) ∨ (g 0 0 = 0 ∧ g 1 1 = 0)) :
    nativeSL2 g UpperHalfPlane.I ∈ nativeAxis := by
  change (nativeSL2 g UpperHalfPlane.I).re = 0
  rw [native_re]
  rcases he with ⟨hb,hc⟩ | ⟨ha,hd⟩
  · simp [hb,hc]
  · simp [ha,hd]

/-- Actual disjoint axes and strict source traces exclude both asymptotic boundary products. -/
theorem strict_noninterlacing (Λ : Subgroup SL(2,ℝ)) (ell : ℝ) (hell : 0 < ell)
    (hp : periodMatrix ell ∈ Λ ∨ -periodMatrix ell ∈ Λ)
    (ht : ∀ g ∈ Λ, g ≠ 1 → 2 < |trace g|)
    (g : SL(2,ℝ)) (hg : g ∈ Λ)
    (hd : Disjoint (nativeSL2 g '' nativeAxis) nativeAxis) :
    g 0 1*g 1 0 < -1 ∨ 0 < g 0 1*g 1 0 := by
  obtain ⟨hP,hQ⟩ := trace_products_mem Λ ell hp g hg
  have hbad (he : nativeSL2 g UpperHalfPlane.I ∈ nativeAxis) : False :=
    Set.disjoint_left.mp hd ⟨UpperHalfPlane.I,by simp [nativeAxis],rfl⟩ he
  have hn0 : g 0 1*g 1 0 ≠ 0 := by
    intro hm
    have he : trace (periodCommutator ell g) = 2 := by rw [commutator_trace,hm]; ring
    exact hbad (axis_origin_of_entries g (Or.inl
      (commutator_identity_entries ell hell g (trace_two_eq_one Λ ht _ hP he))))
  have hn1 : g 0 1*g 1 0 ≠ -1 := by
    intro hm
    have had : g 0 0*g 1 1 = 0 := by linarith [determinant g]
    have he : trace (periodPair ell g) = 2 := by rw [pair_trace,had]; ring
    exact hbad (axis_origin_of_entries g (Or.inr
      (pair_identity_entries ell hell g (trace_two_eq_one Λ ht _ hQ he))))
  rcases noninterlacing_product g hd with hm | hm
  · exact Or.inl (by rcases lt_or_eq_of_le hm with hh | hh; exact hh; exact False.elim (hn1 hh))
  · exact Or.inr (by rcases lt_or_eq_of_le hm with hh | hh; exact hh; exact False.elim (hn0 hh.symm))

/-- Literal trace comparisons give the actual classical collar disjointness for an embedded core. -/
theorem separated_of_core (Λ : Subgroup SL(2,ℝ)) (ell W : ℝ) [NeZero ell]
    (hell : 0 < ell) (hW : 0 < W)
    (hp : periodMatrix ell ∈ Λ ∨ -periodMatrix ell ∈ Λ)
    (ht : ∀ g ∈ Λ, g ≠ 1 → 2 < |trace g|)
    (h : LocalDisjoint (nativeGroup Λ))
    (hΓ : periodGroup ell ≤ nativeGroup Λ)
    (hc : Function.Injective (coreCircle ell (nativeGroup Λ) hΓ))
    (hcollar : Real.sinh (ell/2)*Real.sinh W < 1) :
    Separated ell (nativeGroup Λ) W := by
  intro f hf hne
  obtain ⟨g,hg,rfl⟩ := hf
  have hd := noncyclic_axes_disjoint ell (nativeGroup Λ) hΓ h hc (nativeSL2 g) ⟨g,hg,rfl⟩ hne
  have hm := strict_noninterlacing Λ ell hell hp ht g hg hd
  have habs (k : SL(2,ℝ)) (hk : k ∈ Λ) : 2 ≤ |trace k| := by
    by_cases hn : k=1
    · subst k; norm_num [trace]
    · exact (ht k hk hn).le
  obtain ⟨hP,hQ⟩ := trace_products_mem Λ ell hp g hg
  apply no_overlap_of_margin ell W hell hW hcollar g
  have ha : 0 < Real.sinh (ell/2) := by
    simpa only [Real.sinh_zero] using Real.sinh_lt_sinh.mpr (half_pos hell)
  apply trace_margin _ _ (sq_pos_of_pos ha) hm
  · simpa only [commutator_trace] using habs _ hP
  · have hh := habs _ hQ
    rw [pair_trace] at hh
    have had : g 0 0*g 1 1 = g 0 1*g 1 0+1 := by linarith [determinant g]
    simpa only [had,add_comm (g 0 1*g 1 0) 1] using hh

/-- Strict actual source traces survive the literal matrix conjugation, with no new discreteness instance. -/
theorem normalized_trace_gap (Λ : Subgroup SL(2,ℝ)) (p : SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (nativeGroup Λ))] :
    ∀ k ∈ normalizedGroup Λ p, k ≠ 1 → 2 < |trace k| := by
  rintro k ⟨g,hg,hgk⟩ hne
  have he : conjugate g p = k := by simpa [MulAut.conj_apply,conjugate] using hgk
  rw [← he,trace_conjugate]
  apply ThinPartCompactDisplacement.compact_quotient_trace_gt Λ g hg
  intro hg1
  apply hne
  rw [← he,hg1]
  simp [conjugate]

/-- The same attained minimum has a signed matrix normal form, embedded core and classical
open collars at every strict product width. No physical source realization is assumed. -/
theorem source_minimizing_collars_with_minimum (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (nativeGroup Λ))] :
    ∃ ell, ∃ hell : 0 < ell, letI : NeZero ell := ⟨ne_of_gt hell⟩;
      ∃ g : Λ, g ≠ 1 ∧ ∃ p : SL(2,ℝ),
        (conjugate (g : SL(2,ℝ)) p = periodMatrix ell ∨
          conjugate (g : SL(2,ℝ)) p = -periodMatrix ell) ∧
        (∀ k : Λ, ∀ n : ℕ, 2 ≤ n → k^n ≠ g) ∧
        ∃ hΓ : periodGroup ell ≤ nativeGroup (normalizedGroup Λ p),
          IsClosedEmbedding (coreCircle ell (nativeGroup (normalizedGroup Λ p)) hΓ) ∧
          (∀ k : nativeGroup (normalizedGroup Λ p), k ≠ 1 → ∀ z : ℍ,
            ell ≤ dist z ((k : ℍ ≃ᵢ ℍ) z)) ∧
          (∀ W : ℝ, 0 < W → Real.sinh (ell/2)*Real.sinh W < 1 →
            Separated ell (nativeGroup (normalizedGroup Λ p)) W) ∧
          MeasureTheory.IsFiniteMeasure (ThinPartAmbientVolume.metricVolume
            (nativeGroup (normalizedGroup Λ p)) (ThinPartConjugatedAction.normalized_localDisjoint Λ p)) := by
  obtain ⟨d,hd,g,hg,z,hzd,hmin⟩ := ThinPartAttainedDisplacement.attained_minimum Λ
  have ht := ThinPartCompactDisplacement.compact_quotient_trace_gt Λ (g : SL(2,ℝ)) g.property (by
    intro he; exact hg (Subtype.ext he))
  obtain ⟨ell,hell,p,hp⟩ := signed_normal_form (g : SL(2,ℝ)) ht
  have hpn : (nativeSL2 p)⁻¹*nativeSL2 (g : SL(2,ℝ))*nativeSL2 p = nativeSL2 (periodMatrix ell) := by
    rcases hp with hp | hp
    · simpa only [conjugate,map_mul,map_inv] using congrArg nativeSL2 hp
    · simpa only [conjugate,map_mul,map_inv,nativeSL2_neg] using congrArg nativeSL2 hp
  have haxis : dist (nativeSL2 p UpperHalfPlane.I)
      (nativeSL2 (g : SL(2,ℝ)) (nativeSL2 p UpperHalfPlane.I)) = ell := by
    have he : nativeSL2 (g : SL(2,ℝ))*nativeSL2 p = nativeSL2 p*nativeSL2 (periodMatrix ell) := by
      calc
        _ = nativeSL2 p*((nativeSL2 p)⁻¹*nativeSL2 (g : SL(2,ℝ))*nativeSL2 p) := by group
        _ = _ := by rw [hpn]
    have hf := congrArg (fun f : ℍ ≃ᵢ ℍ => f UpperHalfPlane.I) he
    change nativeSL2 (g : SL(2,ℝ)) (nativeSL2 p UpperHalfPlane.I) =
      nativeSL2 p (nativeSL2 (periodMatrix ell) UpperHalfPlane.I) at hf
    rw [hf,(nativeSL2 p).dist_eq,periodMatrix_displacement ell hell]
  have hed : ell = d := le_antisymm
    (by simpa only [hzd] using normalized_lower_bound (g : SL(2,ℝ)) p ell hell hpn z)
    (by simpa only [haxis] using hmin g hg (nativeSL2 p UpperHalfPlane.I))
  have hm : ∀ k : Λ, k ≠ 1 → ∀ u : ℍ, ell ≤ dist u (nativeSL2 (k : SL(2,ℝ)) u) := by
    simpa only [hed] using hmin
  refine ⟨ell,hell,?_⟩
  letI : NeZero ell := ⟨ne_of_gt hell⟩
  have hper : periodMatrix ell ∈ normalizedGroup Λ p ∨ -periodMatrix ell ∈ normalizedGroup Λ p := by
    rcases hp with hp | hp
    · exact Or.inl (hp ▸ conjugate_mem Λ p _ g.property)
    · exact Or.inr (hp ▸ conjugate_mem Λ p _ g.property)
  have hΓ := periodGroup_le_signed_nativeGroup ell (normalizedGroup Λ p) hper
  have hdj := ThinPartConjugatedAction.normalized_localDisjoint Λ p
  have hc := coreCircle_closedEmbedding ell _ hΓ hdj hell (normalized_minimum Λ p ell hm)
  obtain ⟨K,hK,hcover⟩ := ThinPartCompactDisplacement.compact_orbits_exist (nativeGroup Λ)
  exact ⟨g,hg,p,hp,ThinPartAttainedDisplacement.minimum_not_proper_power Λ ell g hg _ haxis hm,
    hΓ,hc,normalized_minimum Λ p ell hm,fun W hW hw => separated_of_core (normalizedGroup Λ p) ell W hell hW hper
      (normalized_trace_gap Λ p) hdj hΓ hc.injective hw,
    ThinPartConjugatedAction.normalized_finite_volume Λ p K hK hcover⟩

/-- The existing collar interface is retained; the stronger helper also exposes its proved motion bound. -/
theorem source_minimizing_collars (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (nativeGroup Λ))] :
    ∃ ell, ∃ hell : 0 < ell, letI : NeZero ell := ⟨ne_of_gt hell⟩;
      ∃ g : Λ, g ≠ 1 ∧ ∃ p : SL(2,ℝ),
        (conjugate (g : SL(2,ℝ)) p = periodMatrix ell ∨
          conjugate (g : SL(2,ℝ)) p = -periodMatrix ell) ∧
        (∀ k : Λ, ∀ n : ℕ, 2 ≤ n → k^n ≠ g) ∧
        ∃ hΓ : periodGroup ell ≤ nativeGroup (normalizedGroup Λ p),
          IsClosedEmbedding (coreCircle ell (nativeGroup (normalizedGroup Λ p)) hΓ) ∧
          (∀ W : ℝ, 0 < W → Real.sinh (ell/2)*Real.sinh W < 1 →
            Separated ell (nativeGroup (normalizedGroup Λ p)) W) ∧
          MeasureTheory.IsFiniteMeasure (ThinPartAmbientVolume.metricVolume
            (nativeGroup (normalizedGroup Λ p)) (ThinPartConjugatedAction.normalized_localDisjoint Λ p)) := by
  obtain ⟨ell,hell,g,hg,p,hp,hroot,hΓ,hc,hmin,hsep,hvol⟩ := source_minimizing_collars_with_minimum Λ
  exact ⟨ell,hell,g,hg,p,hp,hroot,hΓ,hc,hsep,hvol⟩

/-- The actual thin-range endpoint still has a strictly wider genuine separated collar. -/
theorem wider_collar (Λ : Subgroup SL(2,ℝ)) (ell : ℝ) [NeZero ell]
    (hell : 0 < ell) (hmax : ell ≤ 31/20)
    (hp : periodMatrix ell ∈ Λ ∨ -periodMatrix ell ∈ Λ)
    (ht : ∀ g ∈ Λ, g ≠ 1 → 2 < |trace g|)
    (h : LocalDisjoint (nativeGroup Λ)) (hΓ : periodGroup ell ≤ nativeGroup Λ)
    (hc : Function.Injective (coreCircle ell (nativeGroup Λ) hΓ)) :
    ∃ W : ℝ, ThinPartCollar.width < W ∧ Separated ell (nativeGroup Λ) W := by
  obtain ⟨W,hW,hw⟩ := ThinPartFermiVolume.exists_larger_width ell hell.le hmax
  exact ⟨W,hW,separated_of_core Λ ell W hell
    (lt_trans (by norm_num [ThinPartCollar.width]) hW) hp ht h hΓ hc hw⟩

/-- The real rotation interchanges the two ends of the native axis, testing the excluded boundary. -/
theorem genuine_axis_boundary :
    (rotation 0 1*rotation 1 0 = -1) ∧ nativeSL2 rotation UpperHalfPlane.I ∈ nativeAxis := by
  constructor
  · norm_num [rotation]
  · exact axis_origin_of_entries rotation (Or.inr (by norm_num [rotation]))

end Bolza.ThinPartAxisSeparation
