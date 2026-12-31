/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionDeckDistortion
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPlacedReflection
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPlacedPieces
import Bolza.ThetaFamily.OrbitSurface.ClosedDouble

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionDeckReflection

open Set Filter Model Theta
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing (Piece)
open ThetaFamily.Double (incl)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.OrbitSurface.ClosedDouble
  (closedDoubleSurface closedDoubleHomeomorph closedDoubleHomeomorph_projection)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection)
open ThetaChart.MarkingReplacement (Fibres)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open LengthTileDomain (motion tile)
open AC0070ThetaDistortionDeckDistortion (deck_equivariance)
open AC0070ThetaDistortionLengthWitness
  (sheetReflection lift_commutes_with_sheetReflection source_sheetReflection_projection)
open AC0070ThetaDistortionPlacedPieces (openHexagon openHexagon_isOpen openHexagon_subset)
open scoped UpperHalfPlane MatrixGroups Topology

/-- Pass a germ of two native maps to the same upper-half-plane complex
chart. This uses the open embedding of the upper half-plane. -/
theorem upper_germ_of_native {f g : ℍ → ℍ} {z : ℍ} (h : f =ᶠ[𝓝 z] g) :
    upperExpression f =ᶠ[𝓝 (z : ℂ)] upperExpression g := by
  rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z]
  change ∀ᶠ w : ℂ in Filter.map UpperHalfPlane.coe (𝓝 z),
    upperExpression f w = upperExpression g w
  rw [Filter.eventually_map]
  refine h.mono fun w hw => ?_
  rw [upperExpression_apply, upperExpression_apply, hw]

/-- Native composition of three maps induces the corresponding complex
composition on a neighborhood of each genuine upper-half-plane point. -/
theorem upper_composition_germ (f g h : ℍ → ℍ) (z : ℍ) :
    upperExpression (f ∘ g ∘ h) =ᶠ[𝓝 (z : ℂ)]
      upperExpression f ∘ upperExpression g ∘ upperExpression h := by
  rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z]
  change ∀ᶠ w : ℂ in Filter.map UpperHalfPlane.coe (𝓝 z),
    upperExpression (f ∘ g ∘ h) w = (upperExpression f ∘ upperExpression g ∘ upperExpression h) w
  rw [Filter.eventually_map]
  exact Eventually.of_forall fun w => by
    simp only [Function.comp_apply, upperExpression_apply]

/-- Recenter the tile reflection at any lifts of the given native pair.
On the target the recentered motion is still a whole-pant reflection germ. -/
theorem deck_adjusted_seam_equivariance (l : Lengths) (t : Triple)
    {J : RightAngledHexagon} (Y : Surface) (L : Piece (thetaHexagon l) ≃ₜ Piece J) (U : ℍ ≃ₜ ℍ)
    (a b : Bool × Bool → SL(2, ℝ))
    (ha : ∀ j (v : Piece (thetaHexagon l)),
      (pieceCover (thetaHexagon l) t).pr (motion a j v.val) = pieceMap (thetaHexagon l) t j v)
    (hTile : ∀ j (v : Piece (thetaHexagon l)), U (motion a j v.val) = motion b j (L v).val)
    (hU : Fibres (closedDoubleSurface l t) Y U)
    (j : Bool × Bool) (v : Piece (thetaHexagon l)) (hv : v.val ∈ openHexagon (thetaHexagon l))
    (z z' : ℍ)
    (hz : (closedDoubleSurface l t).projection z =
      (closedDoubleSurface l t).projection (motion a j v.val))
    (hz' : closedDoubleHomeomorph l t ((closedDoubleSurface l t).projection z') =
      incl (thetaHexagon l) t j.1 (seamReflection (thetaHexagon l) (pieceInclusion (thetaHexagon l) j.2 v))) :
    let X := closedDoubleSurface l t
    ∃ (g₀ g₁ : X.group) (d₀ d₁ : Y.group),
      let sourceReflection := ((g₀ : ℍ ≃ᵢ ℍ).trans (sheetReflection a j)).trans (g₁ : ℍ ≃ᵢ ℍ)
      let R := ((d₀ : ℍ ≃ᵢ ℍ).trans (sheetReflection b j)).trans (d₁ : ℍ ≃ᵢ ℍ)
      sourceReflection z = z' ∧
      (U ∘ sourceReflection =ᶠ[𝓝 z] R ∘ U) ∧
      (∀ᶠ w in 𝓝 z, ∃ p : Piece (thetaHexagon l),
        closedDoubleHomeomorph l t (X.projection w) =
          incl (thetaHexagon l) t j.1 (pieceInclusion (thetaHexagon l) j.2 p) ∧
        closedDoubleHomeomorph l t (X.projection (sourceReflection w)) =
          incl (thetaHexagon l) t j.1 (seamReflection (thetaHexagon l) (pieceInclusion (thetaHexagon l) j.2 p))) := by
  let K := thetaHexagon l
  let X := closedDoubleSurface l t
  let e := closedDoubleHomeomorph l t
  let x := motion a j v.val
  let x' := sheetReflection a j x
  obtain ⟨g₀, hg₀⟩ := (projection_eq_iff_deck X z x).mp hz
  have hx' : X.projection x' = X.projection z' := by
    apply e.injective
    rw [hz', closedDoubleHomeomorph_projection]
    exact source_sheetReflection_projection K t a ha j v
  obtain ⟨g₁, hg₁⟩ := (projection_eq_iff_deck X x' z').mp hx'
  obtain ⟨d₀, hd₀⟩ := deck_equivariance U hU g₀
  obtain ⟨d₁, hd₁⟩ := deck_equivariance U hU g₁
  let sourceReflection := ((g₀ : ℍ ≃ᵢ ℍ).trans (sheetReflection a j)).trans (g₁ : ℍ ≃ᵢ ℍ)
  let R := ((d₀ : ℍ ≃ᵢ ℍ).trans (sheetReflection b j)).trans (d₁ : ℍ ≃ᵢ ℍ)
  have hAt : sourceReflection z = z' := by
    change (g₁ : ℍ ≃ᵢ ℍ) (sheetReflection a j ((g₀ : ℍ ≃ᵢ ℍ) z)) = z'
    rw [hg₀]
    exact hg₁
  have hOpen : motion a j '' openHexagon K ∈ 𝓝 ((g₀ : ℍ ≃ᵢ ℍ) z) := by
    rw [hg₀]
    exact (((motion a j).toHomeomorph.isOpenMap) _ (openHexagon_isOpen K)).mem_nhds
      (mem_image_of_mem _ hv)
  have hHere : ∀ᶠ w : ℍ in 𝓝 z, (g₀ : ℍ ≃ᵢ ℍ) w ∈ motion a j '' openHexagon K :=
    (g₀ : ℍ ≃ᵢ ℍ).continuous.continuousAt hOpen
  refine ⟨g₀, g₁, d₀, d₁, hAt, ?_, ?_⟩
  · filter_upwards [hHere] with w hw
    obtain ⟨y, hy, he⟩ := hw
    let p : Piece K := ⟨y, openHexagon_subset K hy⟩
    change U ((g₁ : ℍ ≃ᵢ ℍ) (sheetReflection a j ((g₀ : ℍ ≃ᵢ ℍ) w))) =
      (d₁ : ℍ ≃ᵢ ℍ) (sheetReflection b j ((d₀ : ℍ ≃ᵢ ℍ) (U w)))
    rw [hd₀, ← hd₁, ← he]
    exact congrArg (d₁ : ℍ ≃ᵢ ℍ) (lift_commutes_with_sheetReflection L U a b hTile j p)
  · filter_upwards [hHere] with w hw
    obtain ⟨y, hy, he⟩ := hw
    let p : Piece K := ⟨y, openHexagon_subset K hy⟩
    refine ⟨p, ?_, ?_⟩
    · rw [← projection_invariant X g₀ w, ← he, closedDoubleHomeomorph_projection, ha j p]
      rfl
    · change e (X.projection ((g₁ : ℍ ≃ᵢ ℍ) (sheetReflection a j ((g₀ : ℍ ≃ᵢ ℍ) w)))) = _
      rw [projection_invariant X g₁, ← he, closedDoubleHomeomorph_projection]
      exact source_sheetReflection_projection K t a ha j p

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionDeckReflection

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionDeckReflection.upper_germ_of_native

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionDeckReflection.upper_composition_germ
