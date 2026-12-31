/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideSets
import Bolza.PaperSkeleton.BolzaFN.C7Theta.NativeHyperellipticVolume
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSheets
import Bolza.PaperSkeleton.BersDraft.CutTopologySideArea
import Bolza.PaperSkeleton.BersDraft.NullTrace
import Bolza.PaperSkeleton.GenusArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideArea

open Set MeasureTheory GluedCurve
open scoped ENNReal
open Reference (surface)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open ReferenceGenus (fixedGenusTwo fixed_hasGenusTwo)
open BranchMarks (quotientMap)
open SlitSideSets (uncutPreimage Trivialization side side_open sides_disjoint sides_union preimage_true)
open BersDraft.CutTopologySideArea (native_volume_ne_top)

theorem sides_halfArea (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val) :
    ∀ b, (Model.volume fixedGenusTwo.val).real (side E b) = 2 * Real.pi := by
  let X := surface bolzaWitness
  let μ : Measure Space := Model.volume X
  obtain ⟨c, _, _, hc⟩ := FixedCuffFamily.exists_reference_cuffs
  let traces : Set Space := ⋃ i, range (c i).path
  have hnull : μ traces = 0 :=
    measure_iUnion_null (fun i => BersDraft.NullTrace.simpleGeodesic_trace_null (c i))
  have hcut : tracesᶜ = uncutPreimage := hc
  have hf : μ (side E false) ≠ ∞ := native_volume_ne_top X _
  have ht : μ (side E true) ≠ ∞ := native_volume_ne_top X _
  have htotal : μ tracesᶜ = μ univ :=
    measure_of_measure_compl_eq_zero (μ := μ) (s := tracesᶜ)
      ((congrArg μ (compl_compl traces)).trans hnull)
  have hu : μ (side E false) + μ (side E true) = μ univ :=
    (measure_union (μ := μ) (sides_disjoint E) (side_open E true).measurableSet).symm.trans
      ((congrArg μ (sides_union E)).trans ((congrArg μ hcut.symm).trans htotal))
  have hsame : μ (side E false) = μ (side E true) := by
    have hp := NativeHyperellipticVolume.measurePreserving_hyperelliptic.measure_preimage
      (side_open E true).measurableSet.nullMeasurableSet
    change μ (GlobalReciprocal.hyperelliptic ⁻¹' side E true) = μ (side E true) at hp
    exact (congrArg μ (preimage_true E hE)).symm.trans hp
  have hsum : (μ (side E false)).toReal + (μ (side E true)).toReal = (μ univ).toReal :=
    (ENNReal.toReal_add hf ht).symm.trans (congrArg ENNReal.toReal hu)
  have harea : (μ univ).toReal = 4 * Real.pi := by
    change Model.area X = _
    rw [GenusArea.area_of_genus X 2 fixed_hasGenusTwo]
    ring
  have hdouble :
      (μ (side E true)).toReal + (μ (side E true)).toReal = 4 * Real.pi :=
    (congrArg (fun a : ℝ => a + (μ (side E true)).toReal)
      (congrArg ENNReal.toReal hsame)).symm.trans (hsum.trans harea)
  have htrue : (μ (side E true)).toReal = 2 * Real.pi := by linarith only [hdouble]
  intro b
  cases b
  · exact (congrArg ENNReal.toReal hsame).trans htrue
  · exact htrue

/-- The measured side data for the two actual open sheets. -/
theorem exists_halfArea_sides :
    ∃ E : Trivialization, (∀ p : uncutPreimage, (E p).1.val = quotientMap p.val) ∧
      ∀ b, (Model.volume fixedGenusTwo.val).real (side E b) = 2 * Real.pi := by
  obtain ⟨E, hE⟩ := SlitSheets.exists_sheet_trivialization
  exact ⟨E, hE, sides_halfArea E hE⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideArea
