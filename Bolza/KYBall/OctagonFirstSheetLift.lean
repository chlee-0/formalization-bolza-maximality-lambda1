/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonFirstSheetImage
import Bolza.NativeChamberRecordDensity

/-! The inverse of the marked first-sheet development is an analytic
lift. Its coefficient is the existing native first-sheet Gram density. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.OctagonFirstSheetLift

open Set Filter Topology GluedCurve
open scoped UpperHalfPlane Manifold ContDiff
open R2EOctagonBelyiSide.Action (pOct rotation)
open R2EOctagonBelyiSide.Points (center midpoint)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open WPNativeBolzaEvaluation (Geometry)
open OctagonMarkedInterior (point)
open OctagonMarkedDeveloping (comparisonIsometry)
open OctagonTriangleInteriors (reflectedRegion)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)

local notation "CC" => 𝓘(ℂ)
local notation "D" => ThinPartChamberTopology.domain
local notation "C" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "c" => ThinPartHolomorphicSheets.complexCharts firstInclusion firstInclusion_openEmbedding 0
local notation "X" => ThinPartRealModel.coordinates

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (e : ℍ ≃ᵢ ℍ) (H : reflectedRegion ≃ₜ (C).source)

private theorem complex_target : (c).target = D :=
  ThinPartHolomorphicSheets.complexCharts_target firstInclusion firstInclusion_openEmbedding 0

private theorem inverse_eq (w : ℂ) : (c).symm w = (C).symm (X w) := by
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using
    ThinPartHolomorphicSheets.inverse_coordinates firstInclusion firstInclusion_openEmbedding 0 (X w)

private theorem inverse_mem {w : ℂ} (hw : w ∈ D) : (c).symm w ∈ (C).source := by
  rw [inverse_eq]
  apply (C).map_target
  rw [ThinPartPromotedSheets.charts_target]
  exact mem_image_of_mem X hw

/-- Transport the first-sheet inverse through the marked development and
then through the chosen isometry into the fixed cover. -/
def branchLift (w : ℂ) : ℍ := by
  classical
  exact if hw : w ∈ D then comparisonIsometry G F (e (H.symm ⟨(c).symm w, inverse_mem hw⟩))
    else UpperHalfPlane.I

theorem branchLift_eq {w : ℂ} (hw : w ∈ D) :
    branchLift G F e H w = comparisonIsometry G F (e (H.symm ⟨(c).symm w, inverse_mem hw⟩)) := by
  simp [branchLift, hw]

theorem branchLift_continuous : ContinuousOn (branchLift G F e H) D := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let f (w : D) : (C).source := ⟨(c).symm w, inverse_mem w.property⟩
  have hf : Continuous f := by
    have h : ContinuousOn (c).symm D := by rw [← complex_target]; exact (c).continuousOn_symm
    exact h.domRestrict.subtype_mk _
  have he : (D).domRestrict (branchLift G F e H) =
      comparisonIsometry G F ∘ e ∘ Subtype.val ∘ H.symm ∘ f := by
    funext w
    exact branchLift_eq G F e H w.property
  rw [he]
  exact (comparisonIsometry G F).continuous.comp
    (e.continuous.comp (continuous_subtypeVal.comp (H.symm.continuous.comp hf)))

variable (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))

include hH

theorem branchLift_projection {w : ℂ} (hw : w ∈ D) :
    G.projection (branchLift G F e H w) = (c).symm w := by
  rw [branchLift_eq G F e H hw]
  let p : (C).source := ⟨(c).symm w, inverse_mem hw⟩
  exact (hH (H.symm p)).symm.trans (congrArg Subtype.val (H.apply_symm_apply p))

theorem branchLift_analytic {w : ℂ} (hw : w ∈ D) :
    ContMDiffAt CC CC ω (branchLift G F e H) w := by
  let L := branchLift G F e H
  let B := T3NativeWPCover.complex_localDiffeo G (L w)
  have hw' : w ∈ (c).target := by rwa [complex_target]
  have hL : ContinuousAt L w :=
    (branchLift_continuous G F e H).continuousAt
      (by simpa only [complex_target] using (c).open_target.mem_nhds hw')
  have he : L =ᶠ[𝓝 w] B.localInverse ∘ (c).symm := by
    filter_upwards [(c).open_target.mem_nhds hw',
      hL.tendsto.eventually (B.localInverse.open_target.mem_nhds B.localInverse_mem_target)]
      with v hv hvL
    have hp := branchLift_projection G F e H hH (show v ∈ D by rwa [← complex_target])
    have hinv := B.localInverse_left_inv hvL
    change B.localInverse (G.projection (L v)) = L v at hinv
    rw [hp] at hinv
    exact hinv.symm
  have hi := B.contMDiffAt_localInverse
  change ContMDiffAt CC CC ω B.localInverse (G.projection (L w)) at hi
  rw [branchLift_projection G F e H hH hw] at hi
  exact (hi.comp w (contMDiffAt_symm_of_mem_maximalAtlas
    NativeChamberFirstSheet.first_sheet_chart_maximal hw')).congr_of_eventuallyEq he

theorem branchLift_metric {w : ℂ} (hw : w ∈ D) :
    NativeChamberRecordDensity.gramDensity G (X w) =
      ThinPartUniformizingCoefficient.coefficient (branchLift G F e H) (X w) := by
  apply NativeChamberRecordDensity.branch_coefficient G (branchLift G F e H)
    (fun v hv => branchLift_analytic G F e H hH hv)
  · rintro _ ⟨v, hv, rfl⟩
    change G.projection (branchLift G F e H ((X).symm (X v))) = (C).symm (X v)
    rw [ContinuousLinearEquiv.symm_apply_apply, branchLift_projection G F e H hH hv, inverse_eq]
  · exact mem_image_of_mem X hw

end Bolza.KYBall.OctagonFirstSheetLift

#print axioms Bolza.KYBall.OctagonFirstSheetLift.branchLift_projection
#print axioms Bolza.KYBall.OctagonFirstSheetLift.branchLift_analytic
#print axioms Bolza.KYBall.OctagonFirstSheetLift.branchLift_metric
