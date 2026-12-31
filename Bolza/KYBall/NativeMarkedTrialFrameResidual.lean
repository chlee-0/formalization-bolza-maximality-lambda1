/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedTrialResidual
import Bolza.KYBall.NativeMarkedTrialClosedFold
import Batteries.Tactic.OpenPrivate

/-! Read the closed marked fold in the same order as the residual and the KY frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedTrialFrameResidual

open GluedCurve MeasureTheory Set
open scoped UpperHalfPlane InnerProductSpace
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (V chamber)
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonTriangleReadout (openSeed readout readout_bijOn)
open OctagonTrialFold (extend)
open OctagonTrialColumns (column)
open KleinTrialLaplacian (laplacian)
open NativeMarkedClosedChamber (CenterMark MidpointMark closedSeed closedSeed_open)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)

open private coordinates_unit exists_first_sheet_coordinates from Bolza.KYBall.NativeMarkedClosedChamber

local notation "C" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "coord" => SphereGeneratorAction.coordinates
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

/-- Translate native Z, X, Y indices to the literal X, Y, Z column order.
Its inverse takes the frame index to the native index. -/
def literalColumn : Equiv.Perm (Fin 3) where
  toFun i := i + 2
  invFun i := i + 1
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

theorem frame_column (i : Fin 3) : literalColumn (i + 1) = i :=
  literalColumn.apply_symm_apply i

variable (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
variable (hc : CenterMark F) (hm : MidpointMark F)

theorem closedFold_ae_eq_open (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z, coord (OctagonMarkedInterior.point G F (e z)) = coord (OctagonMarkedInterior.point G F z))
    (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = OctagonMarkedInterior.point G F (e z)) :
    (fun p : Space => extend (closedSeed G F hc hm) (coord p)) =ᵐ[μ[G]]
      (fun p : Space => extend (openSeed H (fun q i => column q (literalColumn i))) (coord p)) := by
  apply NativeTrialFoldMemLp.extend_ae_eq_of_eqOn G
  intro x hx
  obtain ⟨z, hz⟩ := hx.2
  obtain ⟨y, hy⟩ := exists_first_sheet_coordinates
    (x := x) ⟨hx.1, hz ▸ coordinates_unit z⟩
  have hcy : C (y : Space) ∈ ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain := by
    have ht := (C).map_source y.property
    rwa [ThinPartPromotedSheets.charts_target] at ht
  obtain ⟨q, hq, hq'⟩ := (readout_bijOn H).surjOn hcy
  have hcoord : coord ((C).symm (readout H q)) = x := by
    rw [hq', (C).left_inv y.property]
    exact hy
  rw [← hcoord]
  exact closedSeed_open G F hc hm e he H hH hq

/-- Use the closed fold in the frame slot selected by its actual marking.
The H¹ realization and the weak equation for that slot remain inputs. -/
theorem normalize_frame_of_weak
    {A : ThinPartAmbientL2.Cover G.group G.disjoint} (e : ℍ ≃ᵢ ℍ)
    (he : ∀ z, coord (OctagonMarkedInterior.point G F (e z)) = coord (OctagonMarkedInterior.point G F z))
    (H : reflectedRegion ≃ₜ (C).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = OctagonMarkedInterior.point G F (e z))
    (u : Fin 3 → Reference.H1 G A) (i : Fin 3)
    (hu : ∀ j, (Reference.value G A (u j) : Space → ℝ) =ᵐ[μ[G]]
      fun p => extend (closedSeed G F hc hm) (coord p) j)
    (hweak : ∀ v, Reference.energy G A (u (i + 1)) v =
      ∫ p, extend (openSeed H (fun q k => laplacian (fun w => column w (literalColumn k)) q))
        (coord p) (i + 1) * Reference.value G A v p ∂μ[G]) :
    ∃ h : Reference.H1 G A, ∃ r : Lp ℝ 2 μ[G],
      Reference.mass G A h h = 1 ∧ ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ) ∧
      ∀ t, Reference.energy G A h t - (3.83888726 : ℝ) * Reference.mass G A h t =
        inner ℝ r (Reference.value G A t) := by
  apply NativeMarkedTrialResidual.normalize_of_certified_triangle F e H hH u literalColumn (i + 1) _ hweak
  intro j
  exact (hu j).trans ((closedFold_ae_eq_open G F hc hm e he H hH).mono
    (fun _ h => congrFun h j))

end Bolza.KYBall.NativeMarkedTrialFrameResidual

#print axioms Bolza.KYBall.NativeMarkedTrialFrameResidual.frame_column
#print axioms Bolza.KYBall.NativeMarkedTrialFrameResidual.closedFold_ae_eq_open
#print axioms Bolza.KYBall.NativeMarkedTrialFrameResidual.normalize_frame_of_weak
