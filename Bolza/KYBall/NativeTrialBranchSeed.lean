/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeTrialFoldMemLp

/-! A bounded affine branch field defines a native folded seed. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeTrialBranchSeed

open GluedCurve MeasureTheory Set
open ThinPartCoordinateChambers (V)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open ThinPartRealModel (coordinates)

local notation "D" => ThinPartChamberTopology.domain
local notation "T" => coordinates '' D
local notation "C" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0

/-- Recover the finite branch coordinate in the order Z, X, Y used by the native fold. -/
def branchCoordinate (x : V) : ℂ :=
  ⟨x 1 / (1 + x 0), x 2 / (1 + x 0)⟩

theorem branchCoordinate_measurable : Measurable branchCoordinate := by
  have h : Measurable (fun x : V => (x 1 / (1 + x 0), x 2 / (1 + x 0))) := by
    fun_prop
  exact Complex.measurableEquivRealProd.symm.measurable.comp h

theorem branchCoordinate_recover (z : ℂ) :
    branchCoordinate ![BranchTrial.sphereZ z, BranchTrial.sphereX z, BranchTrial.sphereY z] = z := by
  have h : 0 < 1 + Complex.normSq z := by linarith [Complex.normSq_nonneg z]
  have he : 1 + BranchTrial.sphereZ z = 2 / (1 + Complex.normSq z) := by
    unfold BranchTrial.sphereZ
    field_simp [h.ne'] <;> ring
  apply Complex.ext
  · change BranchTrial.sphereX z / (1 + BranchTrial.sphereZ z) = z.re
    rw [he, BranchTrial.sphereX]
    field_simp [h.ne'] <;> ring
  · change BranchTrial.sphereY z / (1 + BranchTrial.sphereZ z) = z.im
    rw [he, BranchTrial.sphereY]
    field_simp [h.ne'] <;> ring

/-- A measurable seed for native moments, with zero on the boundary. -/
def seed (f : ℂ → V) (x : V) : V := (D).indicator f (branchCoordinate x)

theorem seed_measurable (f : ℂ → V) (h : ∀ j, Measurable (fun z => f z j)) (j : Fin 3) :
    Measurable (fun x => seed f x j) := by
  have hi := (h j).indicator ThinPartChamberTopology.domain_open.measurableSet
  have he : (fun x => seed f x j) = fun x => (D).indicator (fun z => f z j) (branchCoordinate x) := by
    funext x
    by_cases hx : branchCoordinate x ∈ D <;> simp [seed, hx]
  rw [he]
  exact hi.comp branchCoordinate_measurable

theorem seed_bounded (f : ℂ → V) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z ∈ D, ∀ j, ‖f z j‖ ≤ B) (x : V) (j : Fin 3) :
    ‖seed f x j‖ ≤ B := by
  by_cases hx : branchCoordinate x ∈ D
  · simpa only [seed, indicator_of_mem hx] using h _ hx j
  · simpa only [seed, indicator_of_notMem hx, Pi.zero_apply, norm_zero] using hB

/-- The seed evaluates to the actual branch field on the literal first sheet. -/
theorem seed_first_sheet (f : ℂ → V) {p : ThinPartFermi.Plane} (hp : p ∈ T) :
    seed f (SphereGeneratorAction.coordinates ((C).symm p)) = f (coordinates.symm p) := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [← ThinPartHolomorphicSheets.inverse_coordinates,
    ContinuousLinearEquiv.symm_apply_apply, NativeChamberFirstSheet.first_sheet_symm]
  have hcoord : SphereGeneratorAction.coordinates
      (firstInclusion (ThinPartChamberSheets.parameter false z)) =
        ![BranchTrial.sphereZ z, BranchTrial.sphereX z, BranchTrial.sphereY z] := by
    unfold firstInclusion
    rw [NativeChamberFirstSheet.first_coordinates]
    have he := congrArg Prod.fst (ThinPartChamberSheets.parameter_val false z hz)
    change (ThinPartChamberSheets.parameter false z).val.1 = z at he
    rw [show (NativeChamberSheetChart.toCurve (ThinPartChamberSheets.parameter false z)).val.1 = z
      from he]
  rw [hcoord, seed, branchCoordinate_recover, indicator_of_mem hz]

end Bolza.KYBall.NativeTrialBranchSeed

#print axioms Bolza.KYBall.NativeTrialBranchSeed.branchCoordinate_measurable
#print axioms Bolza.KYBall.NativeTrialBranchSeed.branchCoordinate_recover
#print axioms Bolza.KYBall.NativeTrialBranchSeed.seed_measurable
#print axioms Bolza.KYBall.NativeTrialBranchSeed.seed_bounded
#print axioms Bolza.KYBall.NativeTrialBranchSeed.seed_first_sheet
