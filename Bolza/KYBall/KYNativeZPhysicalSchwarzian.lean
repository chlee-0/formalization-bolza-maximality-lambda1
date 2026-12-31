/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMarkedPullback
import Bolza.KYBall.KYRamifiedEulerSchwarzian
import Bolza.KYBall.KYCoarsePhysicalFormula
import Bolza.KYBall.OctagonFirstSheetFromMarks

/-! Identify the Schwarzian of the actual marked inverse and discharge the
Schwarzian premise of the bounded-square normalization. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZPhysicalSchwarzian

open Filter Set Topology GluedCurve
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open KYNativeZMarkedScale (markedInverse)
open KYRatioSchwarzian (schwarzian)
open KYSquareInverseGerm (ramifiedInverse)

local notation "sheet" =>
  ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0

theorem eventually_formula (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ),
      schwarzian (markedInverse G F e hc he) u = 24 * u ^ 6 / (1 - u ^ 8) ^ 2 := by
  exact KYNativeZMarkedPullback.eventually_formula_of_coarse G F e hc he
    (fun _ hw => KYCoarsePhysicalFormula.potential_eq_model G F hw)

theorem frequently_matches_euler (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4) :
    ∃ᶠ u in 𝓝[≠] (0 : ℂ),
      schwarzian (markedInverse G F e hc he) u = schwarzian ramifiedInverse u := by
  apply Filter.Eventually.frequently
  filter_upwards [eventually_formula G F e hc he,
    KYRamifiedEulerSchwarzian.eventually_formula.filter_mono nhdsWithin_le_nhds] with u hu hv
  exact hu.trans hv.symm

theorem bounded_inverse (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (hm : MidpointMark F) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z)) :
    ∃ C ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ),
      KYNativeZIntegral.MarkedInverseOnSquare G F e C :=
  KYNativeZMarkedScale.of_marked_inverse G F e hc hm he H hH
    (frequently_matches_euler G F e hc he)

/-- Select the axis marking and the corresponding full first-sheet chart
on the supplied native metric. -/
theorem exists_bounded_inverse (G : Geometry) :
    ∃ (N : Normalization) (F : BiholomorphicComparison (octagonQuotient N))
      (e : ℍ ≃ᵢ ℍ) (H : reflectedRegion ≃ₜ (sheet).source),
      CenterMark F ∧ MidpointMark F ∧ (e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4) ∧
        (∀ z, SphereGeneratorAction.coordinates (point G F (e z)) =
          SphereGeneratorAction.coordinates (point G F z)) ∧
        (∀ z : reflectedRegion, (H z : Space) = point G F (e z)) ∧
        ∃ C ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ),
          KYNativeZIntegral.MarkedInverseOnSquare G F e C := by
  obtain ⟨N⟩ := OctagonMarkedDeveloping.normalization_nonempty
  obtain ⟨F, hc, hm⟩ := OctagonMarkedDeveloping.exists_axis_comparison N
  obtain ⟨e, he, hcoord, H, hH⟩ := OctagonFirstSheetFromMarks.exists_developing_homeomorph G F hc hm
  exact ⟨N, F, e, H, hc, hm, he, hcoord, hH, bounded_inverse G F e hc hm he H hH⟩

end Bolza.KYBall.KYNativeZPhysicalSchwarzian

#print axioms Bolza.KYBall.KYNativeZPhysicalSchwarzian.eventually_formula
#print axioms Bolza.KYBall.KYNativeZPhysicalSchwarzian.frequently_matches_euler
#print axioms Bolza.KYBall.KYNativeZPhysicalSchwarzian.bounded_inverse

#print axioms Bolza.KYBall.KYNativeZPhysicalSchwarzian.exists_bounded_inverse
