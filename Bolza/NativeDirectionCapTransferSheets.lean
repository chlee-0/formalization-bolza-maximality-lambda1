/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeChamberFirstSheet
public import Bolza.ThinPartGnomonicJacobian
import Mathlib.Tactic.FinCases

/-! The open coordinate chamber is covered by the two record sheets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeDirectionCapTransferSheets

open GluedCurve
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding piF)
open ThinPartGnomonicJacobian (point)

local notation "rect" => ThinPartGnomonicChamber.rectangle
local notation "sheets" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding
local notation "T" => ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain
local notation "crd" => SphereGeneratorAction.coordinates
local notation "deck" => NativeChamberSheetBudgets.hyperellipticDiffeo

/-- Each point of the open chamber is a first-sheet record point or its deck image. -/
theorem chamber_sheet (y : Space) (hy : y ∈ ThinPartCoordinateChambers.sourceChamber crd) :
    ∃ w ∈ rect, y = (sheets 0).symm (point w) ∨ y = deck ((sheets 0).symm (point w)) := by
  have hplane : piF y ∈ T := by
    change y ∈ piF ⁻¹' T
    rwa [NativeChamberFirstSheet.preimage_chamber]
  obtain ⟨z, hz, hze⟩ := hplane
  obtain ⟨w, hw, hwz⟩ := ThinPartGnomonicChamber.chamberPoint_bijOn.2.2 hz
  have hp : point w = piF y := by
    unfold ThinPartGnomonicJacobian.point
    rw [hwz]
    exact hze
  have hpT : point w ∈ T := ⟨z, hz, by rwa [hp]⟩
  obtain ⟨i, hi⟩ := ThinPartPromotedSheets.charts_coverage firstInclusion
    firstInclusion_openEmbedding piF NativeChamberFirstSheet.piF_sheet
    NativeChamberFirstSheet.piF_range y (hp ▸ hpT)
  have hsheet : (sheets i).symm (point w) = y := by
    rw [hp, ThinPartPromotedSheets.charts_projection firstInclusion
      firstInclusion_openEmbedding piF NativeChamberFirstSheet.piF_sheet i y hi]
    exact (sheets i).left_inv hi
  refine ⟨w, hw, ?_⟩
  fin_cases i
  · exact Or.inl hsheet.symm
  · exact Or.inr (hsheet.symm.trans
      (ThinPartPromotedSheets.charts_swap firstInclusion firstInclusion_openEmbedding deck
        NativeChamberFirstSheet.first_flip (point w) hpT).symm)

end Bolza.NativeDirectionCapTransferSheets
