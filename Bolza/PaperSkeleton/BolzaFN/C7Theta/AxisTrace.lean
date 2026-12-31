/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisCuff
public import Bolza.PaperSkeleton.BolzaFN.C7Theta.BranchMarks
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisTrace

open Set
open Reference (surface)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open Geodesics (SimpleGeodesic)
open SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open WPNativeBolzaEvaluation (systole systole_pos)
open AxisSymmetry (axisPath axisPath_period axisPath_neg)
open BranchMarks (quotientMap quotient_fiber)

theorem axisPath_fold (g : orientedGroup) (t : ℝ) :
    axisPath g (systole - t) = GlobalReciprocal.hyperelliptic (axisPath g t) := by
  have ht : systole - t = -t + systole := (sub_eq_add_neg _ _).trans (add_comm _ _)
  exact (congrArg (axisPath g) ht).trans ((axisPath_period g (-t)).trans (axisPath_neg g t))

private theorem quotient_even (p : GluedCurve.Space) :
    quotientMap (GlobalReciprocal.hyperelliptic p) = quotientMap p := by
  have hp : GlobalReciprocal.hyperelliptic p ∈ quotientMap ⁻¹' {quotientMap p} := by
    rw [quotient_fiber p]
    exact mem_insert_of_mem _ (mem_singleton _)
  exact hp

/-- The full axis period is the entire preimage of the projected half-period.
The equality keeps the exact traces on the fixed model. -/
theorem preimage_axis_slit (g : orientedGroup) :
    quotientMap ⁻¹' ((quotientMap ∘ axisPath g) '' Icc 0 (systole / 2)) =
      axisPath g '' Icc 0 systole := by
  ext p
  constructor
  · intro hp
    obtain ⟨t, ht, he⟩ := hp
    have hm : p ∈ quotientMap ⁻¹' {quotientMap (axisPath g t)} := he.symm
    have hhalf : systole / 2 ≤ systole := by linarith only [systole_pos]
    rw [quotient_fiber (axisPath g t)] at hm
    rcases mem_insert_iff.mp hm with hp | hp
    · exact ⟨t, ⟨ht.1, ht.2.trans hhalf⟩, hp.symm⟩
    · have hp' := mem_singleton_iff.mp hp
      exact ⟨systole - t, ⟨sub_nonneg.mpr (ht.2.trans hhalf), sub_le_self _ ht.1⟩,
        (axisPath_fold g t).trans hp'.symm⟩
  · rintro ⟨t, ht, rfl⟩
    by_cases h : t ≤ systole / 2
    · exact ⟨t, ⟨ht.1, h⟩, rfl⟩
    · refine ⟨systole - t, ⟨sub_nonneg.mpr ht.2, by linarith only [lt_of_not_ge h]⟩, ?_⟩
      change quotientMap (axisPath g (systole - t)) = quotientMap (axisPath g t)
      exact (congrArg quotientMap (axisPath_fold g t)).trans (quotient_even (axisPath g t))

private theorem range_normalized_axis (g : orientedGroup) :
    range (fun t : unitInterval => axisPath g (systole * (t : ℝ))) =
      axisPath g '' Icc 0 systole := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨systole * (t : ℝ), ⟨mul_nonneg systole_pos.le t.property.1,
      (mul_le_mul_of_nonneg_left t.property.2 systole_pos.le).trans_eq (mul_one _)⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    let u : unitInterval :=
      ⟨t / systole, div_nonneg ht.1 systole_pos.le, (div_le_one systole_pos).mpr ht.2⟩
    exact ⟨u, congrArg (axisPath g) (mul_div_cancel₀ t systole_pos.ne')⟩

theorem exists_axis_slit_cuff (g : orientedGroup) :
    ∃ c : SimpleGeodesic (surface bolzaWitness), c.length = systole ∧
      range c.path = quotientMap ⁻¹' ((quotientMap ∘ axisPath g) '' Icc 0 (systole / 2)) := by
  obtain ⟨c, hlen, hpath⟩ := AxisCuff.exists_axis_cuff g
  exact ⟨c, hlen, hpath.trans ((range_normalized_axis g).trans (preimage_axis_slit g).symm)⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisTrace
