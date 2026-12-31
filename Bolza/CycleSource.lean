/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.GlobalCycle
public import Bolza.QuadraticGram

@[expose] public section
noncomputable section
namespace Bolza.CycleSource
open Complex Topology
open scoped ContDiff
open GluedCurve CurveAtlas QuadraticDifferential GlobalCycle
open GlobalReciprocal (regularSource sourceWeight parameterVelocity regularSource_parameter)

/-- Slopes and determinant of the actual linear numerator and denominator. -/
def slopeN (i j : Bool) : ℂ := if i then I else if j then 1 else -1
def slopeD (i j : Bool) : ℂ := if i then I else if j then -1 else 1
def delta (i j : Bool) : ℂ := if i = j then -2 * I else 2 * I

theorem scale_ne_zero (i j : Bool) : scale i j ≠ 0 := by
  cases i <;> cases j <;> norm_num [scale, c, Complex.ext_iff]

theorem determinant (i j : Bool) (x : ℂ) :
    slopeN i j * denominator i j x - numerator i j x * slopeD i j = delta i j := by
  cases i <;> cases j <;> simp [slopeN, slopeD, delta, numerator, denominator, n, d] <;> ring

/-- Differentiated polynomial curve identity, before any division or branch cancellation. -/
theorem polynomial_derivative (i j : Bool) (x : ℂ) :
    delta i j * denominator i j x * (5 * numerator i j x ^ 4 - denominator i j x ^ 4) =
      scale i j ^ 2 * (denominator i j x * (5 * x ^ 4 - 1) - 6 * slopeD i j * (x ^ 5 - x)) := by
  cases i <;> cases j
  all_goals dsimp [delta, numerator, denominator, slopeD, scale, n, d, c]
  all_goals ring_nf
  all_goals norm_num
  all_goals ring

def factor (i j : Bool) (x : ℂ) : ℂ := delta i j * denominator i j x / scale i j

/-- Actual ambient derivative applied to an affine tangent representative. -/
def velocity (i j : Bool) (p u : ℂ × ℂ) : ℂ × ℂ :=
  (delta i j * u.1 / denominator i j p.1 ^ 2,
   scale i j * u.2 / denominator i j p.1 ^ 3 -
     3 * scale i j * p.2 * slopeD i j * u.1 / denominator i j p.1 ^ 4)

/-- Algebra for the regular residue's second characterization, retaining the
curve equation and both tangent constraints explicitly. -/
theorem residue_factor_algebra (x y dx dy N D S A e r : ℂ) (hD : D ≠ 0) (hS : S ≠ 0)
    (hc : y ^ 2 = x ^ 5 - x) (hx : r * y = dx) (hy : r * (5 * x ^ 4 - 1) = 2 * dy)
    (hp : e * D * (5 * N ^ 4 - D ^ 4) = S ^ 2 * (D * (5 * x ^ 4 - 1) - 6 * A * (x ^ 5 - x))) :
    (e * D / S * r) * (5 * (N / D) ^ 4 - 1) =
      2 * (S * dy / D ^ 3 - 3 * S * y * A * dx / D ^ 4) := by
  apply mul_right_cancel₀ (mul_ne_zero hS (pow_ne_zero 4 hD))
  calc
    _ = r * e * D * (5 * N ^ 4 - D ^ 4) := by field_simp [hD, hS]
    _ = r * S ^ 2 * (D * (5 * x ^ 4 - 1) - 6 * A * (x ^ 5 - x)) := by linear_combination r * hp
    _ = r * S ^ 2 * (D * (5 * x ^ 4 - 1) - 6 * A * y ^ 2) := by rw [hc]
    _ = 2 * S ^ 2 * D * dy - 6 * S ^ 2 * y * A * dx := by linear_combination S ^ 2 * D * hy - 6 * S ^ 2 * y * A * hx
    _ = _ := by field_simp [hD, hS]; ring

/-- Regular dx/y pullback in each of the four actual local cycle formulas,
including tangent representatives based at branch points. -/
theorem residue_action (i j : Bool) (p : Affine) (u : ℂ × ℂ)
    (hd : denominator i j p.val.1 ≠ 0)
    (hu : 2 * p.val.2 * u.2 = (5 * p.val.1 ^ 4 - 1) * u.1) :
    residue (ambient i j p.val).1 (ambient i j p.val).2 (velocity i j p.val u).1 (velocity i j p.val u).2 =
      factor i j p.val.1 * residue p.val.1 p.val.2 u.1 u.2 := by
  let r := residue p.val.1 p.val.2 u.1 u.2
  have hx : r * p.val.2 = u.1 := residue_dx _ _ _ _ p.property hu
  have hy : r * (5 * p.val.1 ^ 4 - 1) = 2 * u.2 := residue_dy _ _ _ _ p.property hu
  apply residue_unique _ _ _ _ _ (on_curve i j p hd)
  · change (delta i j * denominator i j p.val.1 / scale i j * r) *
      (scale i j * p.val.2 / denominator i j p.val.1 ^ 3) = delta i j * u.1 / denominator i j p.val.1 ^ 2
    rw [← hx]
    field_simp [hd, scale_ne_zero]
  · exact residue_factor_algebra _ _ _ _ _ _ _ _ _ _ hd (scale_ne_zero i j) p.property hx hy
      (polynomial_derivative i j p.val.1)

theorem sourceWeight_action (m : Fin 3) (i j : Bool) (x : ℂ) (hd : denominator i j x ≠ 0) :
    sourceWeight m j (numerator i j x / denominator i j x) * factor i j x ^ 2 =
      ![-sourceWeight 2 i x, sourceWeight 0 i x, -sourceWeight 1 i x] m := by
  cases i <;> cases j <;> fin_cases m
  all_goals dsimp [sourceWeight, weight, factor, delta, numerator, denominator, scale, n, d, c] at hd ⊢
  all_goals field_simp [hd]
  all_goals ring_nf
  all_goals norm_num
  all_goals ring_nf
  all_goals norm_num [I_sq]
  all_goals ring

theorem regularSource_action (m : Fin 3) (i j : Bool) (p : Affine) (u v : ℂ × ℂ)
    (hd : denominator i j p.val.1 ≠ 0)
    (hu : 2 * p.val.2 * u.2 = (5 * p.val.1 ^ 4 - 1) * u.1)
    (hv : 2 * p.val.2 * v.2 = (5 * p.val.1 ^ 4 - 1) * v.1) :
    regularSource m j (ambient i j p.val) (velocity i j p.val u) (velocity i j p.val v) =
      ![-regularSource 2 i p.val u v, regularSource 0 i p.val u v, -regularSource 1 i p.val u v] m := by
  have h : regularSource m j (ambient i j p.val) (velocity i j p.val u) (velocity i j p.val v) =
      (sourceWeight m j (numerator i j p.val.1 / denominator i j p.val.1) * factor i j p.val.1 ^ 2) *
        residue p.val.1 p.val.2 u.1 u.2 * residue p.val.1 p.val.2 v.1 v.2 := by
    unfold regularSource
    rw [residue_action i j p u hd hu, residue_action i j p v hd hv]
    change sourceWeight m j (numerator i j p.val.1 / denominator i j p.val.1) * _ * _ = _
    ring
  rw [h, sourceWeight_action m i j p.val.1 hd]
  fin_cases m <;> simp [regularSource] <;> ring

/-- A source chart, a valid target copy, and actual target chart membership. -/
def coordinateDomain (i j : Bool) (k l : Kind) : Set ℂ :=
  {w | w ∈ (chart i k).target ∧ denominator i j (X k w) ≠ 0 ∧
    cycle ((chart i k).symm w) ∈ (chart j l).source}

def coordinateMap (i j : Bool) (k l : Kind) (w : ℂ) : ℂ := chart j l (cycle ((chart i k).symm w))

theorem coordinateDomain_open (i j : Bool) (k l : Kind) : IsOpen (coordinateDomain i j k l) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have hw0 : w ∈ parameters k := by
    have h := hw.1
    rwa [chart_target] at h
  have hx := (analytic_X k w hw0).continuousAt
  have hc : ContinuousAt (fun z => cycle ((chart i k).symm z)) w :=
    cycle.continuous.continuousAt.comp
      ((chart i k).continuousOn_symm.continuousAt ((chart i k).open_target.mem_nhds hw.1))
  have hden : ContinuousAt (fun z => denominator i j (X k z)) w := by
    cases i <;> cases j <;> first
      | exact continuousAt_const.add (continuousAt_const.mul hx)
      | exact hx.add continuousAt_const
      | exact hx.neg.add continuousAt_const
  exact Filter.inter_mem ((chart i k).open_target.mem_nhds hw.1)
    (Filter.inter_mem (hden.eventually_ne hw.2.1)
      (hc.eventually ((chart j l).open_source.mem_nhds hw.2.2)))

theorem coordinate_data (i j : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i j k l) :
    w ∈ parameters k ∧ ∃ b : Affine, b ∈ locus l ∧ inclusion j b = cycle ((chart i k).symm w) ∧
      b.val = ambient i j (parameter k w) := by
  have hw0 : w ∈ parameters k := by
    have h := hw.1
    rwa [chart_target] at h
  obtain ⟨b,hb,he⟩ := (show cycle ((chart i k).symm w) ∈ inclusion j '' locus l by
    rw [← chart_source]; exact hw.2.2)
  have hd : denominator i j (X k w) ≠ 0 := hw.2.1
  let a : Affine := ⟨parameter k w, parameter_on_curve k w hw0⟩
  have hR : cycle ((chart i k).symm w) = inclusion j (localAffine i j a hd) := by
    rw [chart_inverse i k w hw0]
    exact restriction_patch i j a hd
  have hab := inclusion_injective j (he.trans hR)
  exact ⟨hw0,b,hb,he,congrArg Subtype.val hab⟩

theorem coordinate_cover (i : Bool) (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    ∃ (j : Bool) (l : Kind), w ∈ coordinateDomain i j k l := by
  let a : Affine := ⟨parameter k w, parameter_on_curve k w hw⟩
  obtain ⟨j,hj⟩ := denominator_cover i (X k w)
  let b := localAffine i j a hj
  obtain ⟨l,hl⟩ := affine_cover b
  refine ⟨j,l,?_,hj,?_⟩
  · rwa [chart_target]
  · rw [chart_inverse i k w hw, restriction_patch i j a hj, chart_source]
    exact ⟨b,hl,rfl⟩

theorem coordinate_formula (i j : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i j k l) :
    coordinateMap i j k l w = coordinate l (ambient i j (parameter k w)) := by
  obtain ⟨_,b,hb,he,hv⟩ := coordinate_data i j k l w hw
  unfold coordinateMap
  rw [← he, chart_apply]
  exact (affine_at l ⟨b,hb⟩).trans (congrArg (coordinate l) hv)

theorem coordinate_analytic (i j : Bool) (k l : Kind) :
    ContDiffOn ℂ ω (coordinateMap i j k l) (coordinateDomain i j k l) := by
  have h : ContDiffOn ℂ ω (fun z => coordinate l (ambient i j (parameter k z))) (coordinateDomain i j k l) := by
    intro w hw
    obtain ⟨hw0,b,hb,_,hv⟩ := coordinate_data i j k l w hw
    have hc := analytic_coordinate l b hb
    rw [hv] at hc
    exact (ContDiffAt.comp (g := coordinate l) (f := fun z => ambient i j (parameter k z)) w hc
      (ContDiffAt.comp (g := ambient i j) (f := parameter k) w
        (ambient_analytic i j (parameter k w) hw.2.1) (analytic_parameter k w hw0))).contDiffWithinAt
  exact h.congr (fun w hw => coordinate_formula i j k l w hw)

theorem coordinate_parameter (i j : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i j k l) :
    parameter l (coordinateMap i j k l w) = ambient i j (parameter k w) := by
  obtain ⟨_,b,hb,he,hv⟩ := coordinate_data i j k l w hw
  have ht : coordinateMap i j k l w = coordinate l b.val := by
    unfold coordinateMap
    rw [← he, chart_apply]
    exact affine_at l ⟨b,hb⟩
  rw [ht, reconstruct l b hb, hv]
theorem numerator_derivative (i j : Bool) (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    HasDerivAt (fun z => numerator i j (X k z)) (slopeN i j * deriv (X k) w) w := by
  have hx := ((analytic_X k w hw).differentiableAt (by simp)).hasDerivAt
  cases i <;> cases j
  · simpa [numerator, slopeN, n, d] using hx.neg.add_const I
  · simpa [numerator, slopeN, n, d] using hx.add_const I
  · simpa [numerator, slopeN, n, d] using (hx.const_mul I).const_add (-1)
  · simpa [numerator, slopeN, n, d] using (hx.const_mul I).const_add 1

theorem denominator_derivative (i j : Bool) (k : Kind) (w : ℂ) (hw : w ∈ parameters k) :
    HasDerivAt (fun z => denominator i j (X k z)) (slopeD i j * deriv (X k) w) w := by
  have hx := ((analytic_X k w hw).differentiableAt (by simp)).hasDerivAt
  cases i <;> cases j
  · simpa [denominator, slopeD, n, d] using hx.add_const I
  · simpa [denominator, slopeD, n, d] using hx.neg.add_const I
  · simpa [denominator, slopeD, n, d] using (hx.const_mul I).const_add 1
  · simpa [denominator, slopeD, n, d] using (hx.const_mul I).const_add (-1)

/-- Derivatives of both actual ambient components on an actual source parameter. -/
theorem parameter_derivatives (i j : Bool) (k : Kind) (w : ℂ) (hw : w ∈ parameters k)
    (hd : denominator i j (X k w) ≠ 0) :
    HasDerivAt (fun z => (ambient i j (parameter k z)).1)
      (velocity i j (parameter k w) (parameterVelocity k w 1)).1 w ∧
    HasDerivAt (fun z => (ambient i j (parameter k z)).2)
      (velocity i j (parameter k w) (parameterVelocity k w 1)).2 w := by
  have hn := numerator_derivative i j k w hw
  have hD := denominator_derivative i j k w hw
  have hy := ((analytic_Y k w hw).differentiableAt (by simp)).hasDerivAt
  constructor
  · have h := hn.fun_div hD hd
    change HasDerivAt (fun z => numerator i j (X k z) / denominator i j (X k z)) _ w
    convert h using 1
    change delta i j * (deriv (X k) w * 1) / denominator i j (X k w) ^ 2 = _
    rw [← determinant i j (X k w)]
    ring
  · have h := (hy.const_mul (scale i j)).fun_div (hD.fun_pow 3) (pow_ne_zero 3 hd)
    change HasDerivAt (fun z => scale i j * Y k z / denominator i j (X k z) ^ 3) _ w
    convert h using 1
    dsimp only [velocity, parameterVelocity]
    change scale i j * (deriv (Y k) w * 1) / denominator i j (X k w) ^ 3 -
      3 * scale i j * Y k w * slopeD i j * (deriv (X k) w * 1) / denominator i j (X k w) ^ 4 = _
    field_simp [hd]
    <;> ring

theorem coordinate_derivatives (i j : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i j k l) :
    parameterVelocity l (coordinateMap i j k l w) (deriv (coordinateMap i j k l) w) =
      velocity i j (parameter k w) (parameterVelocity k w 1) := by
  let T := coordinateMap i j k l
  have hd : DifferentiableAt ℂ T w :=
    (((coordinate_analytic i j k l).differentiableOn (by simp)) w hw).differentiableAt
      ((coordinateDomain_open i j k l).mem_nhds hw)
  have ht : T w ∈ parameters l := by
    have h := (chart j l).map_source hw.2.2
    rwa [chart_target] at h
  have hlx := (((analytic_X l (T w) ht).differentiableAt (by simp)).hasDerivAt).comp w hd.hasDerivAt
  have hly := (((analytic_Y l (T w) ht).differentiableAt (by simp)).hasDerivAt).comp w hd.hasDerivAt
  have he : (fun z => parameter l (T z)) =ᶠ[𝓝 w] (fun z => ambient i j (parameter k z)) := by
    filter_upwards [(coordinateDomain_open i j k l).mem_nhds hw] with z hz
    exact coordinate_parameter i j k l z hz
  have hx : (fun z => X l (T z)) =ᶠ[𝓝 w] (fun z => (ambient i j (parameter k z)).1) := by
    filter_upwards [he] with z hz
    exact congrArg Prod.fst hz
  have hy : (fun z => Y l (T z)) =ᶠ[𝓝 w] (fun z => (ambient i j (parameter k z)).2) := by
    filter_upwards [he] with z hz
    exact congrArg Prod.snd hz
  obtain ⟨hX,hY⟩ := parameter_derivatives i j k w (coordinate_data i j k l w hw).1 hw.2.1
  exact Prod.ext (hlx.unique (hX.congr_of_eventuallyEq hx)) (hly.unique (hY.congr_of_eventuallyEq hy))

/-- Actual global three-cycle pullback of the three analytic source fields,
including branch points and every valid target copy. -/
theorem source_pullback (m : Fin 3) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ coordinateDomain i j k l) :
    sourceCoefficient m j l (coordinateMap i j k l w) * deriv (coordinateMap i j k l) w ^ 2 =
      ![-sourceCoefficient 2 i k w, sourceCoefficient 0 i k w, -sourceCoefficient 1 i k w] m := by
  have hw0 := (coordinate_data i j k l w hw).1
  let p : Affine := ⟨parameter k w, parameter_on_curve k w hw0⟩
  have hu : 2 * p.val.2 * (parameterVelocity k w 1).2 =
      (5 * p.val.1 ^ 4 - 1) * (parameterVelocity k w 1).1 := by
    change 2 * Y k w * (deriv (Y k) w * 1) = (5 * X k w ^ 4 - 1) * (deriv (X k) w * 1)
    simpa only [mul_one] using tangent_relation k w hw0
  have h := regularSource_parameter m j l (coordinateMap i j k l w)
    (deriv (coordinateMap i j k l) w) (deriv (coordinateMap i j k l) w)
  rw [coordinate_parameter i j k l w hw, coordinate_derivatives i j k l w hw] at h
  have hR := regularSource_action m i j p (parameterVelocity k w 1) (parameterVelocity k w 1) hw.2.1 hu hu
  dsimp only [p] at hR
  rw [hR] at h
  simpa only [regularSource_parameter, mul_one, pow_two, mul_assoc] using h.symm
/-- Actual infinity-to-minus-one branch path in the constructed global map. -/
theorem infinity_domain : (0 : ℂ) ∈ coordinateDomain true false .zero (.root (-1) (by norm_num)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [chart_target]
    exact BranchChart.zero_in_domain
  · norm_num [X, parameter, BranchChart.parametrization, denominator, d]
  · have he : (chart true .zero).symm 0 = infinity := by
      rw [chart_inverse true .zero 0 BranchChart.zero_in_domain]
      unfold infinity
      congr 1
      apply Subtype.ext
      simp [parameter, BranchChart.parametrization]
    rw [he, exceptional_orbit.1, chart_source]
    refine ⟨minusOne, ?_, rfl⟩
    change (-1 : ℂ) ∈ FiniteBranch.baseDomain (-1)
    simpa only [FiniteBranch.parameterDomain, Set.mem_setOf_eq, zero_pow (by norm_num : 2 ≠ 0), add_zero] using
      (FiniteBranch.zero_in_domain (-1) (by norm_num))

/-- Nonzero actual source pullback at infinity, with genuine branch endpoints. -/
theorem infinity_source_model :
    coordinateMap true false .zero (.root (-1) (by norm_num)) 0 = 0 ∧
    sourceCoefficient 1 false (.root (-1) (by norm_num))
        (coordinateMap true false .zero (.root (-1) (by norm_num)) 0) *
      deriv (coordinateMap true false .zero (.root (-1) (by norm_num))) 0 ^ 2 = -4 ∧
    deriv (coordinateMap true false .zero (.root (-1) (by norm_num))) 0 ≠ 0 := by
  have hz : coordinateMap true false .zero (.root (-1) (by norm_num)) 0 = 0 := by
    rw [coordinate_formula true false .zero (.root (-1) (by norm_num)) 0 infinity_domain]
    simp [ambient, parameter, BranchChart.parametrization, numerator, denominator, n, d,
      coordinate, FiniteBranch.coordinate]
  have hs := source_pullback 1 true false .zero (.root (-1) (by norm_num)) 0 infinity_domain
  have he : sourceCoefficient 1 false (.root (-1) (by norm_num))
      (coordinateMap true false .zero (.root (-1) (by norm_num)) 0) *
      deriv (coordinateMap true false .zero (.root (-1) (by norm_num))) 0 ^ 2 = -4 := by
    simpa [QuadraticGram.source_infinity] using hs
  refine ⟨hz,he,?_⟩
  intro h
  rw [h] at he
  norm_num at he

end Bolza.CycleSource
