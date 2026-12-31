/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonReflectedAnchor
import Bolza.KYBall.OctagonFirstSheetImage

/-! The two axis marks choose the reflected arithmetic development of
the whole first-sheet chart. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.OctagonFirstSheetFromMarks

open Set Topology GluedCurve
open scoped UpperHalfPlane
open R2EOctagonBelyiSide.Action (pOct)
open R2EOctagonBelyiSide.Points (midpoint)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open WPNativeBolzaEvaluation (Geometry)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)

local notation "rotation" => R2EOctagonBelyiSide.Action.rotation
local notation "center" => R2EOctagonBelyiSide.Points.center
local notation "branch" => BranchProjection.branch
local notation "coord" => SphereGeneratorAction.coordinates
local notation "C" => ThinPartPromotedSheets.charts NativeChamberFirstSheet.firstInclusion
  NativeChamberFirstSheet.firstInclusion_openEmbedding

/-- The signed interior point is supplied by axis continuation. The two
original marks suffice to relate the reflected chamber to the entire
first native sheet. -/
theorem exists_developing_homeomorph (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : branch (F.homeomorph (pOct center)) = ((0 : ℂ) : OnePoint ℂ))
    (hm : branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ)) :
    ∃ e : ℍ ≃ᵢ ℍ, (e = 1 ∨ e = rotation ^ 4) ∧
      (∀ z, coord (point G F (e z)) = coord (point G F z)) ∧
      ∃ H : reflectedRegion ≃ₜ (C 0).source,
        ∀ z : reflectedRegion, (H z : Space) = point G F (e z) := by
  obtain ⟨a, ha, h⟩ := OctagonReflectedAnchor.exists_anchor G F hm
  have hmark : point G F a ∈ ThinPartCoordinateChambers.sourceChamber coord :=
    (ThinPartCoordinateChambers.chamber_iff _).mpr h
  obtain ⟨e, he, hcoord, hbij⟩ :=
    OctagonFirstSheetImage.exists_first_sheet_bijOn G F hc hm ha hmark
  exact ⟨e, he, hcoord, OctagonFirstSheetImage.firstSheetHomeomorph G F e hbij,
    OctagonFirstSheetImage.firstSheetHomeomorph_apply G F e hbij⟩

end Bolza.KYBall.OctagonFirstSheetFromMarks

#print axioms Bolza.KYBall.OctagonFirstSheetFromMarks.exists_developing_homeomorph
