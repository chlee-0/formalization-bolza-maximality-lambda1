/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLiftGerm
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPlacedPieces
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionShear
import Bolza.PaperSkeleton.IntegratedChart.LengthOriented
import Bolza.PaperSkeleton.IntegratedChart.LengthTileDomain
import Bolza.ThetaFamily.OrbitSurface.ClosedDouble

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOffBand

open Set Filter Model Theta
open HyperbolicPants.Gluing (Piece Pants)
open ThetaFamily.Double (Double incl)
open ThetaFamily.DoubleAtlasBall (pieceOrientation pieceInclusion)
open ThetaFamily.OrbitSurface.ClosedDouble
  (closedDoubleSurface closedDoubleHomeomorph closedDoubleHomeomorph_projection)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThinPartUniformizingAction (nativeSL2)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open WPNativeBeltramiDifferential (linearPart antiPart)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open LengthTileDomain (motion)
open AC0070ThetaDistortionLiftGerm (eventually_eq_deck_of_projection)
open AC0070ThetaDistortionPlacedPieces (openHexagon openHexagon_isOpen openHexagon_subset)
open AC0070ThetaDistortionShear (composition_hasFDerivAt)
open scoped UpperHalfPlane MatrixGroups Topology

local notation "K" => thetaHexagon BolzaFN.lengths

/-- Fixing every point outside the three closed bands gives the identity
germ at each point of their open complement. -/
theorem pants_twist_identity_germ (Q : Pants K ≃ₜ Pants K) {C : Fin 3 → Set (Pants K)}
    (hC : ∀ i, IsClosed (C i)) (hOff : ∀ x, (∀ i, x ∉ C i) → Q x = x)
    {x : Pants K} (hx : ∀ i, x ∉ C i) :
    (Q : Pants K → Pants K) =ᶠ[𝓝 x] id := by
  have hOpen : IsOpen (⋂ i, (C i)ᶜ) :=
    isOpen_iInter_of_finite fun i => (hC i).isOpen_compl
  filter_upwards [hOpen.mem_nhds (mem_iInter.mpr hx)] with y hy
  exact hOff y (mem_iInter.mp hy)

set_option maxHeartbeats 8000000 in
/-- Where the pant map has the identity germ, the chosen native
twist lift agrees locally with a determinant-one motion. -/
theorem off_band_native_germ (t u : Triple)
    (a c : Bool × Bool → SL(2, ℝ))
    (ha : ∀ j (v : Piece K), (pieceCover K t).pr (motion a j v.val) = pieceMap K t j v)
    (hc : ∀ j (v : Piece K), (pieceCover K u).pr (motion c j v.val) = pieceMap K u j v)
    (Q : Pants K ≃ₜ Pants K) (F : Double K t ≃ₜ Double K u) (T : ℍ ≃ₜ ℍ)
    (hF : ∀ j v, F (incl K t j v) = incl K u j (Q v))
    (hT : ∀ v, (closedDoubleSurface BolzaFN.lengths u).projection (T v) =
      (closedDoubleHomeomorph BolzaFN.lengths u).symm
        (F (closedDoubleHomeomorph BolzaFN.lengths t
          ((closedDoubleSurface BolzaFN.lengths t).projection v))))
    (j : Bool × Bool) (x : Piece K) (hx : x.val ∈ openHexagon K)
    (hQ : (Q : Pants K → Pants K) =ᶠ[𝓝 (pieceInclusion K j.2 x)] id) :
    ∃ m : SL(2, ℝ), (T : ℍ → ℍ) =ᶠ[𝓝 (motion a j x.val)] nativeSL2 m := by
  let Y := closedDoubleSurface BolzaFN.lengths u
  let m := c j * (a j)⁻¹
  let g := nativeSL2 m
  have hMove (w : ℍ) : g (motion a j w) = motion c j w := by
    change (nativeSL2 m * nativeSL2 (a j)) (pieceOrientation j.2 w) =
      nativeSL2 (c j) (pieceOrientation j.2 w)
    rw [← nativeSL2.map_mul, show m * a j = c j by
      dsimp only [m]
      rw [mul_assoc, inv_mul_cancel, mul_one]]
  let W := openHexagon K
  let xW : W := ⟨x.val, hx⟩
  let pieceOf (w : W) : Piece K := ⟨w.val, openHexagon_subset K w.property⟩
  have hPiece : Continuous pieceOf := continuous_subtypeVal.subtype_mk _
  have hIncl : Continuous (fun w : W => pieceInclusion K j.2 (pieceOf w)) :=
    (ThetaFamily.DoubleAtlasBall.pieceInclusion_isometry K j.2).continuous.comp hPiece
  have hPieceAt : pieceOf xW = x := Subtype.ext rfl
  have hQAt : ∀ᶠ y in 𝓝 (pieceInclusion K j.2 (pieceOf xW)), Q y = y := by
    rw [hPieceAt]
    exact hQ
  have hAt : ContinuousAt (fun w : W => pieceInclusion K j.2 (pieceOf w)) xW :=
    hIncl.continuousAt
  have hV : ∀ᶠ w : W in 𝓝 xW,
      Q (pieceInclusion K j.2 (pieceOf w)) = pieceInclusion K j.2 (pieceOf w) :=
    hAt.tendsto.eventually hQAt
  let z := motion a j x.val
  have hProj : Y.projection ∘ T =ᶠ[𝓝 z] Y.projection ∘ g := by
    rw [show z = (motion a j).toHomeomorph x.val from rfl,
      ← (motion a j).toHomeomorph.map_nhds_eq]
    change ∀ᶠ w : ℍ in Filter.map (motion a j).toHomeomorph (𝓝 x.val),
      Y.projection (T w) = Y.projection (g w)
    rw [Filter.eventually_map]
    rw [show x.val = xW.val from rfl,
      ← (openHexagon_isOpen K).isOpenEmbedding_subtypeVal.map_nhds_eq xW,
      Filter.eventually_map]
    filter_upwards [hV] with w hv
    let v := pieceOf w
    change Y.projection (T (motion a j v.val)) = Y.projection (g (motion a j v.val))
    rw [hT, closedDoubleHomeomorph_projection, ha, hMove]
    change (closedDoubleHomeomorph BolzaFN.lengths u).symm
      (F (incl K t j.1 (pieceInclusion K j.2 v))) = Y.projection (motion c j v.val)
    rw [hF, hv]
    apply (closedDoubleHomeomorph BolzaFN.lengths u).injective
    rw [Homeomorph.apply_symm_apply, closedDoubleHomeomorph_projection, hc]
    rfl
  obtain ⟨d, hd⟩ := eventually_eq_deck_of_projection Y T.continuous.continuousAt
    g.continuous.continuousAt hProj
  obtain ⟨s, hs⟩ := Y.orientation d
  refine ⟨s⁻¹ * m, ?_⟩
  filter_upwards [hd] with w hw
  apply (d : ℍ ≃ᵢ ℍ).injective
  rw [hw, ← hs, nativeSL2.map_mul, nativeSL2.map_inv]
  change g w = (nativeSL2 s) ((nativeSL2 s).symm (g w))
  rw [IsometryEquiv.apply_symm_apply]

/-- Read the complex derivative of the twist where its germ is a
single native determinant-one motion. -/
theorem derivative_of_motion_germ (T : ℍ ≃ₜ ℍ) (z : ℍ) (m : SL(2, ℝ))
    (h : (T : ℍ → ℍ) =ᶠ[𝓝 z] nativeSL2 m) :
    ∃ α : ℂ, α ≠ 0 ∧ HasDerivAt (upperExpression T) α (z : ℂ) := by
  obtain ⟨α, hα, hm⟩ := LengthMap.motion_deriv m z
  have he : upperExpression T =ᶠ[𝓝 (z : ℂ)] upperExpression (nativeSL2 m) := by
    have hCoe := UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z
    rw [← hCoe]
    change ∀ᶠ w : ℂ in Filter.map UpperHalfPlane.coe (𝓝 z),
      upperExpression T w = upperExpression (nativeSL2 m) w
    rw [Filter.eventually_map]
    filter_upwards [h] with v hv
    rw [upperExpression_apply, upperExpression_apply, hv]
  exact ⟨α, hα, hm.congr_of_eventuallyEq he⟩

/-- A determinant-one germ of the twist leaves the distortion of the
actual length derivative at the twist image unchanged. -/
theorem composition_density_of_motion_germ (L T : ℍ ≃ₜ ℍ) (z : ℍ) (m : SL(2, ℝ))
    (h : (T : ℍ → ℍ) =ᶠ[𝓝 z] nativeSL2 m)
    (hL : DifferentiableAt ℝ (upperExpression L) (T z : ℂ)) :
    CalibrationSum.distortion (coeff (T.trans L)) z =
      CalibrationSum.distortion (coeff L) (T z) := by
  obtain ⟨α, hα, hDerivative⟩ := derivative_of_motion_germ T z m h
  have hTd := hDerivative.hasFDerivAt.restrictScalars ℝ
  have hD := (composition_hasFDerivAt L T z hL hTd.differentiableAt).fderiv
  let A := fderiv ℝ (upperExpression L) (T z : ℂ)
  let B := fderiv ℝ (upperExpression (T.trans L)) (z : ℂ)
  have hFrame (v : ℂ) : B v = 1 * A (α * v) := by
    change fderiv ℝ (upperExpression (T.trans L)) (z : ℂ) v = _
    rw [hD, ContinuousLinearMap.comp_apply, hTd.fderiv, one_mul]
    change A (v * α) = A (α * v)
    rw [mul_comm v α]
  have hNorm := (LengthMap.conformal_change (D := A) (D' := B) hα one_ne_zero hFrame).2
  have hC : coeff (T.trans L) (z : ℂ) = antiPart B / linearPart B := ite_eq_left z.im_pos
  have hL' : coeff L (T z : ℂ) = antiPart A / linearPart A := ite_eq_left (T z).im_pos
  simp only [CalibrationSum.distortion, hC, hL', hNorm]

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOffBand

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOffBand.off_band_native_germ

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOffBand.composition_density_of_motion_germ
