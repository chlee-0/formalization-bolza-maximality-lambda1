/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleSideLabels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Bolza.PaperSkeleton.BersDraft.CutTopologySideArea
import Bolza.PaperSkeleton.BersDraft.NullTrace
import Bolza.PaperSkeleton.GenusArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleSideEuler

open Set Topology MeasureTheory
open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.BersDraft.CutTopologySideArea (native_volume_ne_top)
open scoped ENNReal

private theorem volume_real_pos (X : Surface) {U : Set X.carrier} (ho : IsOpen U) (hne : U.Nonempty) :
    0 < (PaperSkeleton.Model.volume X).real U := by
  have hv : PaperSkeleton.Model.volume X =
      ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient :=
    ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback
  have hp : 0 < PaperSkeleton.Model.volume X U := by
    rw [hv]
    exact ThinPartSourceVolume.metricVolume_open_positive X.group X.disjoint X.projection
      X.quotient X.projection_eq X.localDiffeo X.pullback U ho hne
  exact ENNReal.toReal_pos (ne_of_gt hp) (native_volume_ne_top X U)

private theorem two_side_area_sum (X : GenusTwo) (ξ : SimpleGeodesic X.val)
    {U V : Set X.val.carrier} (hV : IsOpen V) (hd : Disjoint U V)
    (hc : U ∪ V = (range ξ.path)ᶜ) :
    (PaperSkeleton.Model.volume X.val).real U + (PaperSkeleton.Model.volume X.val).real V = 4 * Real.pi := by
  let μ := PaperSkeleton.Model.volume X.val
  have htrace : MeasurableSet (range ξ.path) := (isCompact_range ξ.path.continuous).isClosed.measurableSet
  have hn : μ (range ξ.path) = 0 := PaperSkeleton.BersDraft.NullTrace.simpleGeodesic_trace_null ξ
  have hU : μ U ≠ ∞ := native_volume_ne_top X.val U
  have hV' : μ V ≠ ∞ := native_volume_ne_top X.val V
  change (μ U).toReal + (μ V).toReal = _
  rw [← ENNReal.toReal_add hU hV', ← measure_union (μ := μ) hd hV.measurableSet, hc,
    measure_compl (μ := μ) htrace (native_volume_ne_top X.val _), hn, tsub_zero]
  change area X.val = _
  rw [PaperSkeleton.GenusArea.area_of_genus X.val 2 X.property]
  norm_num

private theorem euler_negative {χ : ℤ} {a : ℝ} (ha : 0 < a)
    (hχ : a = -2 * Real.pi * (χ : ℝ)) : χ < 0 := by
  have hneg : (-2 : ℝ) * Real.pi < 0 := mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos
  have hχ' : (χ : ℝ) < 0 := by
    by_contra! hnonneg
    rw [hχ] at ha
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hneg.le hnonneg)) ha
  exact_mod_cast hχ'

/-- The two open sides exhaust the genus-two area. Their positive areas
and the geodesic-triangle defect formulas force both Euler counts to be
minus one. -/
theorem euler_eq_neg_one_of_two_side_areas (X : GenusTwo) (ξ : SimpleGeodesic X.val)
    {U V : Set X.val.carrier} (hU : IsOpen U) (hV : IsOpen V) (hnU : U.Nonempty) (hnV : V.Nonempty)
    (hd : Disjoint U V) (hc : U ∪ V = (range ξ.path)ᶜ) {χ ψ : ℤ}
    (hχ : (PaperSkeleton.Model.volume X.val).real U = -2 * Real.pi * (χ : ℝ))
    (hψ : (PaperSkeleton.Model.volume X.val).real V = -2 * Real.pi * (ψ : ℝ)) :
    χ = -1 ∧ ψ = -1 := by
  have hnχ := euler_negative (volume_real_pos X.val hU hnU) hχ
  have hnψ := euler_negative (volume_real_pos X.val hV hnV) hψ
  have hs := two_side_area_sum X ξ hV hd hc
  have hprod : (-2 * Real.pi) * ((χ : ℝ) + (ψ : ℝ)) = (-2 * Real.pi) * (-2) := by
    rw [mul_add, ← hχ, ← hψ, hs]
    ring
  have hfactor : (-2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
  have hsum : χ + ψ = -2 := by
    exact_mod_cast mul_left_cancel₀ hfactor hprod
  omega

end Bolza.TorusSideHandleSideEuler
