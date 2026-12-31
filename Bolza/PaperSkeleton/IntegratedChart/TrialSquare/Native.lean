/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Parity
import Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Integral
import Mathlib.Tactic.Ring

/-! The native readout for a supplied pair of sheets. The change of variables
includes the null boundaries of the four pieces and uses the native measure
on a single sheet. Frame matching is a separate almost-everywhere premise. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Native

open TrialRows (Piece Plane)
open LengthMap (openSq)
open MeasureTheory
open KYFiniteReplay.Analytic (Basis trialColumn)
open KYFiniteReplay.Basic (Trial)
open PaperSkeleton.Theta (Triple)
open Base Integral

/-- Change of variables with Jacobian `ω J_l` on one sheet. `energy` is the
native kinetic density with respect to the same measure as `value`.
The two frame directions are those transported to that sheet. -/
structure Sheet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (l : Fin 3 → ℝ) (y : Basis → ℝ) (reflected : Bool) where
  chart : Piece → Plane → Ω
  value : Ω → ℝ
  energy : Ω → ℝ
  changeVariables : ∀ g : Ω → ℝ, Integrable g μ →
    (∀ s, IntegrableOn (fun x => areaDensity l s x * g (chart s x)) openSq) ∧
      ∫ p, g p ∂μ = Int4 (fun s x => areaDensity l s x * g (chart s x))
  value_eq : ∀ s, ∀ᵐ x ∂volume.restrict openSq, value (chart s x) = (sheetJet reflected y s x).1
  energy_eq : ∀ s, ∀ᵐ x ∂volume.restrict openSq,
    areaDensity l s x * energy (chart s x) =
      LengthMap.Program.om s x * kinetic l s x (sheetJet reflected y s x) (sheetJet reflected y s x)

theorem shifted_sheet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Fin 3 → ℝ} {y : Basis → ℝ} {r : Bool} (S : Sheet μ l y r) (c : ℝ)
    (h : Integrable (fun p => S.energy p - threshold * (S.value p - c) ^ 2) μ) :
    (∀ s, IntegrableOn (fun x => shiftedDensity l s x 1 (sheetJet r y s x) c) openSq) ∧
      (∫ p, (S.energy p - threshold * (S.value p - c) ^ 2) ∂μ) =
        Int4 (fun s x => shiftedDensity l s x 1 (sheetJet r y s x) c) := by
  obtain ⟨hi, he⟩ := S.changeVariables _ h
  have hEq (s : Piece) :
      (fun x => areaDensity l s x * (S.energy (S.chart s x) -
        threshold * (S.value (S.chart s x) - c) ^ 2)) =ᵐ[volume.restrict openSq]
        fun x => shiftedDensity l s x 1 (sheetJet r y s x) c := by
    filter_upwards [S.value_eq s, S.energy_eq s] with x hValue hEnergy
    rw [mul_sub, hValue, hEnergy]
    unfold shiftedDensity areaDensity
    ring
  exact ⟨fun s => (hi s).congr (hEq s), he.trans (int4_congr hEq)⟩

theorem mean_sheet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Fin 3 → ℝ} {y : Basis → ℝ} {r : Bool} (S : Sheet μ l y r)
    (h : Integrable S.value μ) :
    (∀ s, IntegrableOn (fun x => areaDensity l s x * (sheetJet r y s x).1) openSq) ∧
      (∫ p, S.value p ∂μ) = Int4 (fun s x => areaDensity l s x * (sheetJet r y s x).1) := by
  obtain ⟨hi, he⟩ := S.changeVariables _ h
  have hEq (s : Piece) :
      (fun x => areaDensity l s x * S.value (S.chart s x)) =ᵐ[volume.restrict openSq]
        fun x => areaDensity l s x * (sheetJet r y s x).1 :=
    (S.value_eq s).mono fun x hx => congrArg (fun t => areaDensity l s x * t) hx
  exact ⟨fun s => (hi s).congr (hEq s), he.trans (int4_congr hEq)⟩

/-- Both sheet integrals of the actual trial, with one common shift. -/
theorem shifted_two_sheets {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {l : Fin 3 → ℝ} (u : Triple) (z : Trial)
    (S : Sheet μ l (trialColumn u z) false) (T : Sheet ν l (trialColumn u z) true) (c : ℝ)
    (hs : Integrable (fun p => S.energy p - threshold * (S.value p - c) ^ 2) μ)
    (ht : Integrable (fun p => T.energy p - threshold * (T.value p - c) ^ 2) ν)
    (he : ∀ s, IntegrableOn (evenShift l (fun i => trialColumn u z (.inl i)) c s) openSq)
    (ho : ∀ s, IntegrableOn (oddUnshifted l (fun i => trialColumn u z (.inr i)) s) openSq) :
    (∫ p, (S.energy p - threshold * (S.value p - c) ^ 2) ∂μ) +
      (∫ p, (T.energy p - threshold * (T.value p - c) ^ 2) ∂ν) =
      Int4 (evenShift l (fun i => trialColumn u z (.inl i)) c) +
        Int4 (oddUnshifted l (fun i => trialColumn u z (.inr i))) := by
  obtain ⟨hsI, hsE⟩ := shifted_sheet S c hs
  obtain ⟨htI, htE⟩ := shifted_sheet T c ht
  rw [hsE, htE, ← int4_add hsI htI, ← int4_add he ho]
  exact int4_congr fun s => Filter.Eventually.of_forall fun x =>
    Parity.two_sheet_density l s x u z c

theorem mean_two_sheets {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {l : Fin 3 → ℝ} (u : Triple) (z : Trial)
    (S : Sheet μ l (trialColumn u z) false) (T : Sheet ν l (trialColumn u z) true)
    (hs : Integrable S.value μ) (ht : Integrable T.value ν) :
    (∫ p, S.value p ∂μ) + (∫ p, T.value p ∂ν) =
      Int4 (fun s x => mean (fun i => TrialRows.meanEntry l i s x)
        (fun i => trialColumn u z (.inl i))) := by
  obtain ⟨hsI, hsE⟩ := mean_sheet S hs
  obtain ⟨htI, htE⟩ := mean_sheet T ht
  rw [hsE, htE, ← int4_add hsI htI]
  exact int4_congr fun s => Filter.Eventually.of_forall fun x =>
    Parity.two_sheet_mean_density l s x u z

/-- If the two native measures have total area `2π`, the same area occurs
in the sum of the four doubled area densities. -/
theorem exact_area {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {l : Fin 3 → ℝ} {y : Basis → ℝ}
    (S : Sheet μ l y false) (T : Sheet ν l y true)
    (hs : Integrable (fun _ : Ω => (1 : ℝ)) μ)
    (ht : Integrable (fun _ : Ω => (1 : ℝ)) ν)
    (hA : (∫ _ : Ω, (1 : ℝ) ∂μ) + (∫ _ : Ω, (1 : ℝ) ∂ν) = 2 * Real.pi) :
    Int4 (fun s x => 2 * areaDensity l s x) = 2 * Real.pi := by
  have hs' := (S.changeVariables _ hs).2
  have ht' := (T.changeVariables _ ht).2
  simp only [mul_one] at hs' ht'
  rw [hs', ht', ← two_mul] at hA
  rw [int4_mul, hA]

end Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Native
