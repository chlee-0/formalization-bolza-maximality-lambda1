/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPhysicalTwistGerm
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSeamContinuation
import Bolza.HyperbolicPolygons.AreaComplete

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalBank

open Set Filter Topology Model Theta MeasureTheory
open PaperSkeleton.ClosedGeodesicsLoops (projection_continuous projection_invariant)
open PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.TransferCuffRescale (rescale_coe)
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing (Pants Piece)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.LiftedSides (piece piece_mem_projects)
open ThetaFamily.CuffCircle (period period_pos)
open ThetaFamily.Double (Double incl)
open ThetaFamily.DoubleTopology (incl_continuous)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs piece_mem_pantsOpen)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph
  closedDoubleHomeomorph_projection)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open AC0070ThetaDistortionBankPlane
open AC0070ThetaDistortionCutArea (projectPant)
open AC0070ThetaDistortionCutPantsReflection (openPlacement openPlacement_val)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionMotionContinuation (continue_projected_motion)
open AC0070ThetaDistortionPantsBandCoordinates (bandCoordinates bandCoordinates_continuous)
open AC0070ThetaDistortionPantsBandReflection (band_positive_off_cuffs)
open AC0070ThetaDistortionPhysicalTwistGerm (planeBank)
open AC0070ThetaDistortionPlacedPieces
open AC0070ThetaDistortionReferenceBands (band band_embedding)
open AC0070ThetaDistortionSeamContinuation (first_openHexagon_subset_piece)
open AC0070ThetaDistortionSeamPlacement (placeCuff placeCuff_mem_piece)
open AC0070ThetaDistortionSewnBankGerm
open ThinPartFermi (Plane)
open LengthTileDomain (motion)
open scoped UpperHalfPlane MatrixGroups ENNReal unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

private theorem has_openHexagon : (openHexagon K).Nonempty := by
  by_contra h
  have ha := openHexagon_diff_null K
  rw [not_nonempty_iff_eq_empty.mp h, sdiff_empty] at ha
  have hp := HyperbolicPolygons.AreaComplete.hexagon_area_eq_pi K
  rw [ha, ENNReal.toReal_zero] at hp
  exact Real.pi_ne_zero hp.symm

private def extendPlacement (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ i, m ((K).vertex i) = P.G₀.hexagon.vertex i) (t : Triple) (j : Bool) :
    X.val.carrier → (closedDoubleSurface BolzaFN.lengths t).carrier :=
  Function.extend (Subtype.val : D.side b → X.val.carrier)
    (Subtype.val ∘ sewnBankPlacement P m hm t j)
    (fun _ => (closedDoubleSurface BolzaFN.lengths t).projection UpperHalfPlane.I)

private theorem extendPlacement_apply (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ i, m ((K).vertex i) = P.G₀.hexagon.vertex i) (t : Triple) (j : Bool) (x : D.side b) :
    extendPlacement P m hm t j x.val = (sewnBankPlacement P m hm t j x).val :=
  Subtype.val_injective.extend_apply _ _ x

/-- On an entire developed fixed pant the same motion reads out
the sewn placement. Its choice is specified on the first hexagon. -/
theorem sewn_placement_on_developed_pant (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ i, m ((K).vertex i) = P.G₀.hexagon.vertex i) (t : Triple) (j : Bool)
    (a : Bool × Bool → SL(2, ℝ))
    (ha : ∀ k (v : Piece K), (pieceCover K t).pr (motion a k v.val) = pieceMap K t k v)
    {z : ℍ} (hz : z ∈ piece X.val (D.side b) cut.z) :
    (sewnBankPlacement P m hm t j ⟨X.val.projection z, piece_mem_projects hz⟩).val =
      (closedDoubleSurface BolzaFN.lengths t).projection (motion a (j, false) (m.symm z)) := by
  let Y := closedDoubleSurface BolzaFN.lengths t
  let F := extendPlacement P m hm t j ∘ X.val.projection
  let A := m.symm.trans (motion a (j, false))
  have hLoc (x : ℍ) (hx : x ∈ piece X.val (D.side b) cut.z) :
      ∃ B : ℍ ≃ᵢ ℍ, F =ᶠ[𝓝 x] Y.projection ∘ B := by
    obtain ⟨B, hB⟩ := sewnBankPlacement_native_germ P m hm t j a ha x (piece_mem_projects hx)
    exact ⟨B, hB.mono fun y ⟨hy, hEq⟩ => (extendPlacement_apply P m hm t j
      ⟨X.val.projection y, hy⟩).trans hEq⟩
  have hRead : EqOn F (Y.projection ∘ A) (m '' openHexagon K) := by
    rintro _ ⟨x, hx, rfl⟩
    let v : Piece K := ⟨x, openHexagon_subset K hx⟩
    let y : ↥((pantsCuffs K)ᶜ) := ⟨pieceInclusion K false v,
      (piece_mem_pantsOpen K false v).mpr (fun i =>
        mem_iInter.mp hx (HyperbolicPants.Gluing.cuffIndex i))⟩
    let y' := openPlacement P m hm y
    have hy : y'.val = X.val.projection (m x) := by
      rw [show y'.val = projectPant P m hm y.val from openPlacement_val P m hm y]
      exact projection_development P m hm false v
    change extendPlacement P m hm t j (X.val.projection (m x)) =
      Y.projection (motion a (j, false) (m.symm (m x)))
    rw [← hy, extendPlacement_apply, show y' = openPlacement P m hm y from rfl,
      sewnBankPlacement_openPlacement, m.symm_apply_apply]
    apply (closedDoubleHomeomorph BolzaFN.lengths t).injective
    rw [Homeomorph.apply_symm_apply, closedDoubleHomeomorph_projection, ha (j, false) v]
    rfl
  obtain ⟨x, hx⟩ := has_openHexagon
  have hx' : m x ∈ m '' openHexagon K := mem_image_of_mem _ hx
  have hNear : ∀ᶠ y in 𝓝 (m x), y ∈ m '' openHexagon K :=
    (m.toHomeomorph.isOpenMap _ (openHexagon_isOpen K)).mem_nhds hx'
  have hSeed := hNear.mono fun _ hx₀ => hRead hx₀
  have he := continue_projected_motion Y isPreconnected_connectedComponentIn A hLoc
    (first_openHexagon_subset_piece P m hm hx') hSeed hz
  exact (extendPlacement_apply P m hm t j ⟨X.val.projection z, piece_mem_projects hz⟩).symm.trans he

/-- The cuff deck placement into the fixed cut followed by the first
hexagon motion of the chosen sewn placement. -/
def bankMotion (P : CutPants cut) (m : ℍ ≃ᵢ ℍ) (i : Fin 3) (j : Bool)
    (a : Bool × Bool → SL(2, ℝ)) : ℍ ≃ᵢ ℍ :=
  ((placeCuff P i : ℍ ≃ᵢ ℍ).trans m.symm).trans (motion a (j, false))

/-- The native Fermi expression on a sewn sheet uses the prescribed
first-hexagon motion at every point of the open bank. -/
theorem canonical_bank_projects (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) (t : Triple) (j : Bool)
    (a : Bool × Bool → SL(2, ℝ))
    (ha : ∀ k (v : Piece K), (pieceCover K t).pr (motion a k v.val) = pieceMap K t k v)
    {q : Plane} (hq : q ∈ openBankPlane) :
    (closedDoubleSurface BolzaFN.lengths t).projection
      (bankMotion P m i j a (fixedBankPlane P i q)) =
        (closedDoubleHomeomorph BolzaFN.lengths t).symm
          (incl K t j (planeBank P hL m hm i hw q)) := by
  let v := bandCoordinates (period_pos K i) (9 / 16) (periodPoint q)
  let y : ↥((pantsCuffs K)ᶜ) := ⟨planeBank P hL m hm i hw q,
    band_positive_off_cuffs P hL m hm i hw v.1 v.2 (plane_band_radius_pos (period_pos K i) hq)⟩
  let z := (placeCuff P i : ℍ ≃ᵢ ℍ) (fixedBankPlane P i q)
  have hz : z ∈ piece X.val (D.side b) cut.z :=
    placeCuff_mem_piece P hL i hw _ _ hq.1.1 hq.1.2.le
  have he : (⟨X.val.projection z, piece_mem_projects hz⟩ : D.side b) = openPlacement P m hm y := by
    apply Subtype.ext
    rw [openPlacement_val]
    change X.val.projection ((placeCuff P i : ℍ ≃ᵢ ℍ) (fixedBankPlane P i q)) = _
    rw [projection_invariant]
    exact fixedBankPlane_projects P hL m hm i hw hq
  have h := sewn_placement_on_developed_pant P m hm t j a ha hz
  rw [he, sewnBankPlacement_openPlacement] at h
  exact h.symm

/-- The chosen source placement projects to the physical bank all
the way to its cuff and its outer edge. -/
theorem canonical_bank_projects_closed (P : CutPants cut)
    (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) (t : Triple) (j : Bool)
    (a : Bool × Bool → SL(2, ℝ))
    (ha : ∀ k (v : Piece K), (pieceCover K t).pr (motion a k v.val) = pieceMap K t k v)
    (q : Plane) (h₀ : 0 ≤ q.1) (h₁ : q.1 ≤ 9 / 16) :
    (closedDoubleSurface BolzaFN.lengths t).projection
      (bankMotion P m i j a (fixedBankPlane P i q)) =
        (closedDoubleHomeomorph BolzaFN.lengths t).symm
          (incl K t j (planeBank P hL m hm i hw q)) := by
  let M := closedDoubleSurface BolzaFN.lengths t
  let f := M.projection ∘ bankMotion P m i j a ∘ fixedBankPlane P i
  let g := (closedDoubleHomeomorph BolzaFN.lengths t).symm ∘ incl K t j ∘
    planeBank P hL m hm i hw
  have hf : Continuous f := (projection_continuous M).comp
    ((bankMotion P m i j a).continuous.comp (fixedBankPlane_continuous P i))
  have hBank : Continuous (planeBank P hL m hm i hw) :=
    (band_embedding P hL m hm i hw).continuous.comp
      ((bandCoordinates_continuous (period_pos K i) (9 / 16)).comp periodPoint_continuous)
  have hg : Continuous g := (closedDoubleHomeomorph BolzaFN.lengths t).symm.continuous.comp
    ((incl_continuous K t j).comp hBank)
  have hfg : EqOn f g openBankPlane :=
    fun _ hv => canonical_bank_projects P hL m hm i hw t j a ha hv
  have hq : q ∈ closure openBankPlane := by
    rw [openBankPlane, closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 9 / 16),
      closure_univ]
    exact ⟨⟨h₀, h₁⟩, mem_univ _⟩
  exact hfg.closure hf hg hq

/-- Unwrap the model angle with the physical period. Points on the
two closed edges keep radial coordinate zero or `9 / 16`. -/
theorem exists_planeBank_coordinate (i : Fin 3) (v : AddCircle (period K i) × unitInterval) :
    ∃ q : Plane, q.1 = (9 / 16 : ℝ) * v.2.val ∧
      bandCoordinates (period_pos K i) (9 / 16) (periodPoint q) = v := by
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective v.1
  refine ⟨((9 / 16 : ℝ) * v.2.val, s / period K i), rfl, Prod.ext ?_ ?_⟩
  · dsimp only [bandCoordinates, periodPoint]
    rw [rescale_coe, div_one, mul_div_cancel₀ _ (period_pos K i).ne']
    exact hs
  · change projIcc 0 1 zero_le_one (((9 / 16 : ℝ) * v.2.val) / (9 / 16 : ℝ)) = v.2
    rw [mul_div_cancel_left₀ _ (by norm_num : (9 / 16 : ℝ) ≠ 0)]
    exact projIcc_val zero_le_one v.2

#print axioms canonical_bank_projects_closed
#print axioms exists_planeBank_coordinate

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalBank
