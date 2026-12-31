/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.T3NativeQuarter
import Mathlib.Tactic.LinearCombination

/-! The quarter turn acts on the actual source quadratic basis by real signs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeQuarterSource

open Complex GluedCurve CurveAtlas QuadraticDifferential GlobalQuarter T3NativeQuarter Topology
open GlobalReciprocal (regularSource sourceWeight parameterVelocity regularSource_parameter)
open scoped ContDiff

/-- Image index of each source quadratic under quarter-turn pullback. -/
def sourceIndex (n : Fin 3) : Fin 3 := ![1, 0, 2] n

/-- Its real sign, in the source quadratic basis order. -/
def sourceSign (n : Fin 3) : ℝ := ![1, -1, -1] n

private theorem residue_action (i : Bool) (p u : ℂ × ℂ) :
    residue (ambient i p).1 (ambient i p).2 (ambient i u).1 (ambient i u).2 =
      yfac i * residue p.1 p.2 u.1 u.2 := by
  have hfour : xfac i ^ 4 = 1 := by
    calc
      xfac i ^ 4 = (xfac i * xfac i) ^ 2 := by ring
      _ = 1 := by rw [xfac_mul_self] <;> norm_num
  dsimp only [ambient]
  unfold residue bezoutA bezoutC
  simp only [mul_pow]
  calc
    _ = yfac i * (2 * (5 * (xfac i ^ 4 * p.1 ^ 4) / 4 - 1) * u.2 +
        (-25 * (xfac i ^ 4 * p.1 ^ 3) / 4) * p.2 * u.1) := by ring
    _ = _ := by simp [hfour]

private theorem weight_action (n : Fin 3) (i : Bool) (x : ℂ) :
    xfac i * sourceWeight n i (xfac i * x) =
      (sourceSign n : ℂ) * sourceWeight (sourceIndex n) i x := by
  cases i <;> fin_cases n
  · have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq, neg_one_mul]
    norm_num [sourceIndex, sourceSign, sourceWeight, weight, xfac] <;>
      ring_nf <;> simp only [I_sq, hI3] <;> ring
  · norm_num [sourceIndex, sourceSign, sourceWeight, weight, xfac] <;>
      linear_combination (1 + (I ^ 2 - 1) * x ^ 2) * I_sq
  · norm_num [sourceIndex, sourceSign, sourceWeight, weight, xfac] <;>
      linear_combination 2 * x * I_sq
  · norm_num [sourceIndex, sourceSign, sourceWeight, weight, xfac] <;>
      linear_combination I * x ^ 2 * I_sq
  · norm_num [sourceIndex, sourceSign, sourceWeight, weight, xfac] <;>
      linear_combination (1 + (I ^ 2 - 1) * x ^ 2) * I_sq
  · norm_num [sourceIndex, sourceSign, sourceWeight, weight, xfac] <;>
      linear_combination -2 * x * I_sq

private theorem regular_action (n : Fin 3) (i : Bool) (p u v : ℂ × ℂ) :
    regularSource n i (ambient i p) (ambient i u) (ambient i v) =
      (sourceSign n : ℂ) * regularSource (sourceIndex n) i p u v := by
  unfold regularSource
  rw [residue_action, residue_action]
  change sourceWeight n i (xfac i * p.1) * _ * _ = _
  calc
    _ = (xfac i * sourceWeight n i (xfac i * p.1)) *
        residue p.1 p.2 u.1 u.2 * residue p.1 p.2 v.1 v.2 := by
      rw [← yfac_sq i]
      ring
    _ = _ := by rw [weight_action]; ring

private theorem coordinate_parameter (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ coordinateDomain i k l) :
    parameter l (coordinateMap i k l w) = ambient i (parameter k w) := by
  obtain ⟨_, b, hb, he, hv⟩ := coordinate_data i k l w hw
  have ht : coordinateMap i k l w = coordinate l b.val := by
    unfold coordinateMap
    rw [← he, chart_apply]
    exact affine_at l ⟨b, hb⟩
  rw [ht, reconstruct l b hb, hv]

private theorem coordinate_derivatives (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ coordinateDomain i k l) :
    parameterVelocity l (coordinateMap i k l w) (deriv (coordinateMap i k l) w) =
      ambient i (parameterVelocity k w 1) := by
  let T := coordinateMap i k l
  have hd : DifferentiableAt ℂ T w :=
    (((coordinate_analytic i k l).differentiableOn (by simp)) w hw).differentiableAt
      ((coordinateDomain_open i k l).mem_nhds hw)
  have ht : T w ∈ parameters l := by
    have h := (chart i l).map_source hw.2
    rwa [chart_target] at h
  have hw₀ := (coordinate_data i k l w hw).1
  have hx := ((analytic_X k w hw₀).differentiableAt (by simp)).hasDerivAt
  have hy := ((analytic_Y k w hw₀).differentiableAt (by simp)).hasDerivAt
  have hlx := (((analytic_X l (T w) ht).differentiableAt (by simp)).hasDerivAt).comp w hd.hasDerivAt
  have hly := (((analytic_Y l (T w) ht).differentiableAt (by simp)).hasDerivAt).comp w hd.hasDerivAt
  have hE : (fun z => parameter l (T z)) =ᶠ[𝓝 w]
      fun z => ambient i (parameter k z) := by
    filter_upwards [(coordinateDomain_open i k l).mem_nhds hw] with z hz
    exact coordinate_parameter i k l z hz
  have hX : (fun z => X l (T z)) =ᶠ[𝓝 w] fun z => xfac i * X k z := by
    filter_upwards [hE] with z hz
    exact congrArg Prod.fst hz
  have hY : (fun z => Y l (T z)) =ᶠ[𝓝 w] fun z => yfac i * Y k z := by
    filter_upwards [hE] with z hz
    exact congrArg Prod.snd hz
  have hex := hlx.unique ((hx.const_mul (xfac i)).congr_of_eventuallyEq hX)
  have hey := hly.unique ((hy.const_mul (yfac i)).congr_of_eventuallyEq hY)
  apply Prod.ext
  · simpa [parameterVelocity, ambient] using hex
  · simpa [parameterVelocity, ambient] using hey

/-- The actual derivative pulls back every source basis quadratic with the
same signed permutation on both affine copies and on ramified charts. -/
theorem source_pullback (n : Fin 3) (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ coordinateDomain i k l) :
    sourceCoefficient n i l (coordinateMap i k l w) * deriv (coordinateMap i k l) w ^ 2 =
      (sourceSign n : ℂ) * sourceCoefficient (sourceIndex n) i k w := by
  have h := regularSource_parameter n i l (coordinateMap i k l w)
    (deriv (coordinateMap i k l) w) (deriv (coordinateMap i k l) w)
  rw [coordinate_parameter i k l w hw, coordinate_derivatives i k l w hw,
    regular_action, regularSource_parameter] at h
  simpa only [mul_one, pow_two, mul_assoc] using h.symm

end Bolza.NativeQuarterSource

#print axioms Bolza.NativeQuarterSource.sourceIndex
#print axioms Bolza.NativeQuarterSource.sourceSign
#print axioms Bolza.NativeQuarterSource.source_pullback
