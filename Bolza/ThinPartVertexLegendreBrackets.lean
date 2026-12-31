/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexLegendreWeights
public import Mathlib.Data.Fin.VecNotation

/-! Explicit real sign brackets and uniform derivative bounds bind actual roots
and mathematical derivative weights. No runtime output or integral certificate is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexLegendreBrackets
open Set Polynomial
open ThinPartVertexLegendreOrthogonality (ordinary)
open ThinPartVertexLegendreWeights (derivativeWeight)

/-- A strict endpoint sign change gives a genuine interior root, with either orientation. -/
theorem sign_root (p : ℝ[X]) (a b : ℝ) (hab : a<b) (hs : p.eval a*p.eval b<0) :
    ∃ r,r∈Ioo a b ∧ p.eval r=0 := by
  rcases mul_neg_iff.mp hs with h | h
  · exact (intermediate_value_Ioo' hab.le p.continuous.continuousOn) ⟨h.2,h.1⟩
  · exact (intermediate_value_Ioo hab.le p.continuous.continuousOn) ⟨h.1,h.2⟩

/-- Actual roots selected from explicit sign brackets; no sorted-node convention. -/
def roots (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i,a i<b i)
    (hs : ∀ i,(ordinary n).eval (a i)*(ordinary n).eval (b i)<0) : Fin n → ℝ :=
  fun i => Classical.choose (sign_root (ordinary n) (a i) (b i) (hab i) (hs i))

theorem roots_mem (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i,a i<b i)
    (hs : ∀ i,(ordinary n).eval (a i)*(ordinary n).eval (b i)<0) (i : Fin n) :
    roots n a b hab hs i∈Ioo (a i) (b i) :=
  (Classical.choose_spec (sign_root (ordinary n) (a i) (b i) (hab i) (hs i))).1

theorem roots_zero (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i,a i<b i)
    (hs : ∀ i,(ordinary n).eval (a i)*(ordinary n).eval (b i)<0) (i : Fin n) :
    (ordinary n).eval (roots n a b hab hs i)=0 :=
  (Classical.choose_spec (sign_root (ordinary n) (a i) (b i) (hab i) (hs i))).2

/-- Pairwise disjoint OPEN brackets suffice; endpoints may be shared. -/
theorem roots_injective (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i,a i<b i)
    (hs : ∀ i,(ordinary n).eval (a i)*(ordinary n).eval (b i)<0)
    (hdis : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))) :
    Function.Injective (roots n a b hab hs) := by
  intro i j hij
  by_contra hne
  have hi := roots_mem n a b hab hs i
  have hj := roots_mem n a b hab hs j
  rw [←hij] at hj
  exact Set.disjoint_left.mp (hdis hne) hi hj

/-- n distinct selected roots exhaust the actual degree-n ordinary polynomial. -/
theorem roots_exhaustive (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i,a i<b i)
    (hs : ∀ i,(ordinary n).eval (a i)*(ordinary n).eval (b i)<0)
    (hdis : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (r : ℝ) (hr : (ordinary n).eval r=0) : ∃ i,roots n a b hab hs i=r :=
  ThinPartVertexLegendreQuadrature.root_exhaustive n _ (roots_injective n a b hab hs hdis)
    (roots_zero n a b hab hs) r hr

/-- There is exactly one actual root in each open bracket. -/
theorem unique_open_root (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i,a i<b i)
    (hs : ∀ i,(ordinary n).eval (a i)*(ordinary n).eval (b i)<0)
    (hdis : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (i : Fin n) (r : ℝ) (hr : (ordinary n).eval r=0) (hm : r∈Ioo (a i) (b i)) :
    roots n a b hab hs i=r := by
  obtain ⟨j,hj⟩ := roots_exhaustive n a b hab hs hdis r hr
  have hji : j=i := by
    by_contra hne
    have hmj := roots_mem n a b hab hs j
    rw [hj] at hmj
    exact Set.disjoint_left.mp (hdis hne) hmj hm
  simpa only [hji] using hj

/-- Strict sign changes exclude endpoint roots, so closed returned balls can use
the same unique actual root without losing an endpoint case. -/
theorem unique_closed_root (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i,a i<b i)
    (hs : ∀ i,(ordinary n).eval (a i)*(ordinary n).eval (b i)<0)
    (hdis : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (i : Fin n) (r : ℝ) (hr : (ordinary n).eval r=0) (hm : r∈Icc (a i) (b i)) :
    roots n a b hab hs i=r := by
  have ha : r≠a i := by
    intro he
    have hz : (ordinary n).eval (a i)=0 := by simpa only [he] using hr
    have h := hs i
    rw [hz,zero_mul] at h
    exact (lt_irrefl 0) h
  have hb : r≠b i := by
    intro he
    have hz : (ordinary n).eval (b i)=0 := by simpa only [he] using hr
    have h := hs i
    rw [hz,mul_zero] at h
    exact (lt_irrefl 0) h
  exact unique_open_root n a b hab hs hdis i r hr
    ⟨lt_of_le_of_ne hm.1 ha.symm,lt_of_le_of_ne hm.2 hb⟩

/-- Uniform absolute derivative bounds and an explicit R<1 give a genuine
uniform denominator margin on the WHOLE closed bracket. -/
theorem denominator_bounds (n : ℕ) (a b R L U : ℝ) (hR : 0≤R ∧ R<1)
    (hL : 0<L) (ha : -R≤a) (hb : b≤R)
    (hd : ∀ t∈Icc a b,L≤|(ordinary n).derivative.eval t| ∧ |(ordinary n).derivative.eval t|≤U) :
    0<(1-R^2)*L^2 ∧ ∀ t∈Icc a b,
      (1-R^2)*L^2≤(1-t^2)*((ordinary n).derivative.eval t)^2 ∧
      (1-t^2)*((ordinary n).derivative.eval t)^2≤U^2 := by
  have hr : 0<1-R^2 := by nlinarith
  refine ⟨mul_pos hr (sq_pos_of_pos hL),?_⟩
  intro t ht
  have htr : -R≤t ∧ t≤R := ⟨ha.trans ht.1,ht.2.trans hb⟩
  have ht2 : t^2≤R^2 := by nlinarith
  have d := hd t ht
  have hdL : L^2≤((ordinary n).derivative.eval t)^2 := by
    nlinarith [sq_abs ((ordinary n).derivative.eval t),abs_nonneg ((ordinary n).derivative.eval t)]
  have hdU : ((ordinary n).derivative.eval t)^2≤U^2 := by
    nlinarith [sq_abs ((ordinary n).derivative.eval t),abs_nonneg ((ordinary n).derivative.eval t)]
  constructor
  · exact (mul_le_mul_of_nonneg_left hdL hr.le).trans
      (mul_le_mul_of_nonneg_right (by linarith : 1-R^2≤1-t^2) (sq_nonneg _))
  · nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ((ordinary n).derivative.eval t))]

/-- Weight enclosures follow from actual polynomial bounds, not from pointwise
positivity or a supplied final weight law. Node uncertainty is retained in hd. -/
theorem root_weight_interval (n : ℕ) (a b R L U r : ℝ) (hR : 0≤R ∧ R<1)
    (hL : 0<L) (ha : -R≤a) (hb : b≤R)
    (hd : ∀ t∈Icc a b,L≤|(ordinary n).derivative.eval t| ∧ |(ordinary n).derivative.eval t|≤U)
    (hm : r∈Icc a b) :
    derivativeWeight n r∈Icc (2/U^2) (2/((1-R^2)*L^2)) := by
  have h := denominator_bounds n a b R L U hR hL ha hb hd
  have hq := h.2 r hm
  have hp : 0<(1-r^2)*((ordinary n).derivative.eval r)^2 := h.1.trans_le hq.1
  have hu : 0<U^2 := hp.trans_le hq.2
  unfold derivativeWeight
  constructor
  · apply (div_le_div_iff₀ hu hp).mpr
    linarith [hq.2]
  · apply (div_le_div_iff₀ hp h.1).mpr
    linarith [hq.1]

/-- An arbitrary reported closed weight interval is sound once its outward ends
contain the two explicit rational-expression bounds. -/
theorem reported_weight_interval (n : ℕ) (a b R L U r wl wh : ℝ) (hR : 0≤R ∧ R<1)
    (hL : 0<L) (ha : -R≤a) (hb : b≤R)
    (hd : ∀ t∈Icc a b,L≤|(ordinary n).derivative.eval t| ∧ |(ordinary n).derivative.eval t|≤U)
    (hm : r∈Icc a b) (hlo : wl≤2/U^2) (hhi : 2/((1-R^2)*L^2)≤wh) :
    derivativeWeight n r∈Icc wl wh := by
  have h := root_weight_interval n a b R L U r hR hL ha hb hd hm
  exact ⟨hlo.trans h.1,h.2.trans hhi⟩

/-- Every selected actual root receives the uniform derivative-weight enclosure. -/
theorem selected_weight_bounds (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i,a i<b i)
    (hs : ∀ i,(ordinary n).eval (a i)*(ordinary n).eval (b i)<0)
    (R L U : Fin n → ℝ) (hR : ∀ i,0≤R i ∧ R i<1) (hL : ∀ i,0<L i)
    (ha : ∀ i,-R i≤a i) (hb : ∀ i,b i≤R i)
    (hd : ∀ i,∀ t∈Icc (a i) (b i),L i≤|(ordinary n).derivative.eval t| ∧
      |(ordinary n).derivative.eval t|≤U i) :
    ∀ i,derivativeWeight n (roots n a b hab hs i)∈Icc (2/(U i)^2) (2/((1-(R i)^2)*(L i)^2)) := by
  intro i
  have hm := roots_mem n a b hab hs i
  exact root_weight_interval n (a i) (b i) (R i) (L i) (U i) _ (hR i) (hL i) (ha i) (hb i)
    (hd i) ⟨hm.1.le,hm.2.le⟩

/-- Explicit outward endpoints produce the absolute weight-error input used by
local arithmetic propagation; the point may vary over the whole node bracket. -/
theorem weight_error (n : ℕ) (a b R L U r W eps : ℝ) (hR : 0≤R ∧ R<1)
    (hL : 0<L) (ha : -R≤a) (hb : b≤R)
    (hd : ∀ t∈Icc a b,L≤|(ordinary n).derivative.eval t| ∧ |(ordinary n).derivative.eval t|≤U)
    (hm : r∈Icc a b) (hlo : W-eps≤2/U^2) (hhi : 2/((1-R^2)*L^2)≤W+eps) :
    |derivativeWeight n r-W|≤eps := by
  have h := reported_weight_interval n a b R L U r (W-eps) (W+eps) hR hL ha hb hd hm hlo hhi
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

/-- Two rational brackets, with opposite sign orientations. -/
def twoA : Fin 2 → ℝ := ![-3/4,1/2]
def twoB : Fin 2 → ℝ := ![-1/2,3/4]

theorem two_data : (∀ i,twoA i<twoB i) ∧
    (∀ i,(ordinary 2).eval (twoA i)*(ordinary 2).eval (twoB i)<0) ∧
    Pairwise (fun i j => Disjoint (Ioo (twoA i) (twoB i)) (Ioo (twoA j) (twoB j))) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [twoA,twoB]
  · intro i
    rw [ThinPartVertexLegendreOrthogonality.ordinary_two_eval,
      ThinPartVertexLegendreOrthogonality.ordinary_two_eval]
    fin_cases i <;> norm_num [twoA,twoB]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [twoA,twoB,Set.mem_Ioo] at ht hu
      linarith
    · apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [twoA,twoB,Set.mem_Ioo] at ht hu
      linarith
    · exact (hij rfl).elim

/-- A genuine derivative identity for the literal ordinary P2 polynomial. -/
theorem two_derivative (r : ℝ) : (ordinary 2).derivative.eval r=3*r := by
  have hp : ordinary 2=(C (3/2)*X^2-C (1/2) : ℝ[X]) := by
    apply Polynomial.funext
    intro t
    rw [ThinPartVertexLegendreOrthogonality.ordinary_two_eval]
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]
    ring
  rw [hp]
  norm_num [Polynomial.derivative_mul,Polynomial.derivative_pow]
  ring

/-- Uniform derivative separation on BOTH rational brackets, not just at the root. -/
theorem two_uniform_derivative (i : Fin 2) (r : ℝ) (hr : r∈Icc (twoA i) (twoB i)) :
    3/2≤|(ordinary 2).derivative.eval r| ∧ |(ordinary 2).derivative.eval r|≤9/4 := by
  rw [two_derivative]
  fin_cases i
  · norm_num [twoA,twoB,Set.mem_Icc] at hr
    rw [abs_of_nonpos (by linarith : 3*r≤0)]
    constructor <;> linarith
  · norm_num [twoA,twoB,Set.mem_Icc] at hr
    rw [abs_of_nonneg (by linarith : 0≤3*r)]
    constructor <;> linarith

/-- An actual nonzero uniform-weight enclosure from rational sign/derivative bounds. -/
theorem two_weight_interval (i : Fin 2) :
    derivativeWeight 2 (roots 2 twoA twoB two_data.1 two_data.2.1 i)∈Icc (32/81:ℝ) (128/63:ℝ) := by
  have hm := roots_mem 2 twoA twoB two_data.1 two_data.2.1 i
  have h := root_weight_interval 2 (twoA i) (twoB i) (3/4) (3/2) (9/4) _
    (by norm_num) (by norm_num) (by fin_cases i <;> norm_num [twoA])
    (by fin_cases i <;> norm_num [twoB]) (two_uniform_derivative i) ⟨hm.1.le,hm.2.le⟩
  norm_num at h
  exact h

/-- These sign-selected roots have actual derivative weights1,without matching
their ordered array to a runtime implementation. -/
theorem two_weights (i : Fin 2) :
    derivativeWeight 2 (roots 2 twoA twoB two_data.1 two_data.2.1 i)=1 := by
  obtain ⟨j,hj⟩ := ThinPartVertexLegendreQuadrature.root_exhaustive 2
    ThinPartVertexGaussTwoPoint.points ThinPartVertexLegendreQuadrature.two_point_root_data.1
    ThinPartVertexLegendreQuadrature.two_point_root_data.2 _
    (roots_zero 2 twoA twoB two_data.1 two_data.2.1 i)
  rw [←hj]
  exact ThinPartVertexLegendreWeights.two_point_weights j

end Bolza.ThinPartVertexLegendreBrackets
