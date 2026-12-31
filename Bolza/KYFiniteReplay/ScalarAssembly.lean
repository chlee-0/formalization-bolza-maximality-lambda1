/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Analytic
import Bolza.KYFiniteReplay.HyperbolicLookup
import Bolza.KYFiniteReplay.PhaseGrid
import Bolza.KYFiniteReplay.ScalarAssemblyData
import Bolza.KYFiniteReplay.ScalarConstants

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ScalarAssembly

open Analytic (ScalarEnclosure Scalars)
open Basic (Interval Problem)
open ScalarConstants

private def endpoints (I : Interval) : ℚ × ℚ := (I.lo, I.hi)

private theorem eq_of_endpoints {I J : Interval} (h : endpoints I = endpoints J) :
    I = J := by
  cases I
  cases J
  simp only [endpoints] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

private theorem cosh_contains_of_check {x : ℚ} {I : Interval}
    (h : (HyperbolicLookup.cosh x).map endpoints = some (endpoints I)) :
    I.contains (Real.cosh (x : ℝ)) := by
  cases hx : HyperbolicLookup.cosh x with
  | none => simp [hx] at h
  | some J =>
      have he := eq_of_endpoints (Option.some.inj (by simpa only [hx, Option.map_some] using h))
      subst I
      exact HyperbolicLookup.cosh_sound hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The four checked lookups supply the cosh inputs for the native ratio bound. -/
theorem native_ratio_contains :
    ratioInterval.contains PaperSkeleton.WPLeaf.bolzaRatio := by
  apply ratio_contains_of_table <;> apply cosh_contains_of_check <;> decide +kernel

theorem scalarEnclosure (problem : Problem)
    (hRatio : problem.bolzaRatio = PaperSkeleton.WPLeaf.bolzaRatio) :
    ScalarEnclosure problem scalars := by
  refine ⟨pi_contains, ?_, ?_, ?_, ?_⟩
  · rw [hRatio]
    exact native_ratio_contains
  · intro x I hx
    exact HyperbolicLookup.cosh_sound hx
  · intro x I hx
    exact HyperbolicLookup.sinh_sound hx
  · intro k C S h
    exact PhaseGrid.phase_sound h

/-- The ratio endpoints of the order-22 cutoff tree. -/
def tree22Ratio : Interval := ⟨1446921656368328 / 2 ^ 52, 1446921656368329 / 2 ^ 52⟩

private def aLo : ℚ := 1762322284386303939 / 2 ^ 60
private def aHi : ℚ := 1762322284386303940 / 2 ^ 60
private def yLo : ℚ := 1132401851746255192 / 2 ^ 60
private def yHi : ℚ := 1132401851746255193 / 2 ^ 60

private def aLoCosh : Interval :=
  ⟨191273704463836617339793869578 / 2 ^ 96, 191273704463836617339793869612 / 2 ^ 96⟩
private def aHiCosh : Interval :=
  ⟨191273704463836617490795864328 / 2 ^ 96, 191273704463836617490795864362 / 2 ^ 96⟩
private def yLoCosh : Interval :=
  ⟨120617568624230115263898651791 / 2 ^ 96, 120617568624230115263898651824 / 2 ^ 96⟩
private def yHiCosh : Interval :=
  ⟨120617568624230115342783264102 / 2 ^ 96, 120617568624230115342783264135 / 2 ^ 96⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tree22_ratio_contains : tree22Ratio.contains PaperSkeleton.WPLeaf.bolzaRatio := by
  have hChecks : RatioChecks aLoCosh aHiCosh yLoCosh yHiCosh := by
    constructor <;> norm_num [aLoCosh, aHiCosh, yLoCosh, yHiCosh]
  have haLo : aLoCosh.contains (Real.cosh (aLo : ℝ)) :=
    cosh_contains_of_check (by decide +kernel)
  have haHi : aHiCosh.contains (Real.cosh (aHi : ℝ)) :=
    cosh_contains_of_check (by decide +kernel)
  have hyLo : yLoCosh.contains (Real.cosh (yLo : ℝ)) :=
    cosh_contains_of_check (by decide +kernel)
  have hyHi : yHiCosh.contains (Real.cosh (yHi : ℝ)) :=
    cosh_contains_of_check (by decide +kernel)
  have h := ratio_contains_between (by norm_num [aLo]) (by norm_num [aHi])
    (by norm_num [yLo]) (by norm_num [yHi]) hChecks haLo haHi hyLo hyHi
  have hlo : tree22Ratio.lo ≤ yLo / (2 * aHi) := by norm_num [tree22Ratio, yLo, aHi]
  have hhi : yHi / (2 * aLo) ≤ tree22Ratio.hi := by norm_num [tree22Ratio, yHi, aLo]
  exact ⟨(Rat.cast_le.mpr hlo).trans h.1, h.2.trans (Rat.cast_le.mpr hhi)⟩

def tree22Scalars : Scalars := { scalars with bolzaRatio := tree22Ratio }

theorem tree22_scalarEnclosure (problem : Problem)
    (hRatio : problem.bolzaRatio = PaperSkeleton.WPLeaf.bolzaRatio) :
    ScalarEnclosure problem tree22Scalars := by
  obtain ⟨hPi, _, hCosh, hSinh, hPhase⟩ := scalarEnclosure problem hRatio
  refine ⟨hPi, ?_, hCosh, hSinh, hPhase⟩
  rw [hRatio]
  exact tree22_ratio_contains

end Bolza.KYFiniteReplay.ScalarAssembly

#print axioms Bolza.KYFiniteReplay.ScalarAssembly.native_ratio_contains
#print axioms Bolza.KYFiniteReplay.ScalarAssembly.scalarEnclosure
#print axioms Bolza.KYFiniteReplay.ScalarAssembly.tree22_ratio_contains
#print axioms Bolza.KYFiniteReplay.ScalarAssembly.tree22_scalarEnclosure
