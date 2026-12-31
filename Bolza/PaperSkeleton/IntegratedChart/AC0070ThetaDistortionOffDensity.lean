/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankEdge
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOffBand
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOpenTiles
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewnReflection

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOffDensity

open Set Filter MeasureTheory Model Theta
open HyperbolicPants.Gluing (Pants Piece cuffIndex)
open HyperbolicPants.Area (pantsArea)
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open MetricPants.ActualCutInputs (CutInputs)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.Double (Double incl)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs piece_mem_pantsOpen)
open ThetaFamily.DoubleTopology (incl_closedEmbedding)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ClosedDouble
  (closedDoubleSurface closedDoubleHomeomorph closedDoubleHomeomorph_projection)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoubleArea (closedDouble_volume_transport)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open ThetaFamily.OrbitSurface.DoubleVolumeData (sewnVolume)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open WPNativeQuadraticPullback (upperExpression)
open AC0070ThetaDistortionBankEdge (ae_outside_closed_bands)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionOffBand
open AC0070ThetaDistortionOpenTiles (ae_open_tile open_tile_reads_bank)
open AC0070ThetaDistortionPantsBandCoordinates (openPantsBand)
open AC0070ThetaDistortionProjectionNull (ae_all_lifts)
open AC0070ThetaDistortionReferenceBands (band band_embedding)
open AC0070ThetaDistortionSewnReflection (sewnCollar)
open LengthTileDomain (motion)
open ThinPartUniformizingAction (nativeSL2)
open scoped UpperHalfPlane MatrixGroups unitInterval Topology

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

/-- Any almost-everywhere pants property gives a representative with
that property almost everywhere on the native sewn surface. -/
theorem ae_represented_by_pants (l : Lengths) (t : Triple)
    {P : Pants (thetaHexagon l) → Prop} (h : ∀ᵐ p ∂pantsArea (thetaHexagon l), P p) :
    ∀ᵐ x ∂PaperSkeleton.Model.volume (closedDoubleSurface l t), ∃ j p,
      P p ∧ closedDoubleHomeomorph l t x = incl (thetaHexagon l) t j p := by
  let H := thetaHexagon l
  let X := closedDoubleSurface l t
  let e := closedDoubleHomeomorph l t
  let N : Set (Double H t) := {x | ¬ ∃ j p, P p ∧ x = incl H t j p}
  have hN (j : Bool) : (pantsArea H) (incl H t j ⁻¹' N) = 0 := by
    rw [ae_iff] at h
    refine measure_mono_null ?_ h
    intro p hBad hGood
    change ¬ ∃ k q, P q ∧ incl H t j p = incl H t k q at hBad
    exact hBad ⟨j, p, hGood, rfl⟩
  have hMap : Measure.map e (PaperSkeleton.Model.volume X) = sewnVolume H t :=
    closedDouble_volume_transport l t
  rw [ae_iff]
  change PaperSkeleton.Model.volume X (e ⁻¹' N) = 0
  rw [← e.measurableEmbedding.map_apply, hMap, sewnVolume, Measure.add_apply,
    (incl_closedEmbedding H t false).measurableEmbedding.map_apply,
    (incl_closedEmbedding H t true).measurableEmbedding.map_apply, hN false, hN true, add_zero]

/-- The diagonal half-band shear preserves the open part of each closed
band because its outward radius is fixed. -/
theorem pants_twist_maps_open_band {H : RightAngledHexagon} {ell a : ℝ}
    (Q : Pants H → Pants H) (E : AddCircle ell × unitInterval → Pants H)
    (hQ : ∀ v, Q (E v) = E (TwistHalfBand.shear ell w a v)) :
    MapsTo Q (openPantsBand E) (openPantsBand E) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [hQ]
  exact ⟨TwistHalfBand.shear ell w a v, hv, rfl⟩

/-- Away from the sewn open bands, almost every point has a lift on
which the chosen twist is locally a native motion. -/
theorem ae_off_bank_motion_representatives {X : GenusTwo} {l : Lengths}
    {D : PantsDecomposition X l} {b : Bool} {cut : CutInputs D b}
    (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (hw : ∀ i, BankWidth cut i) (t u : Triple) (T : ℍ ≃ₜ ℍ)
    (a c : Bool × Bool → SL(2, ℝ))
    (ha : ∀ k (v : Piece K), (pieceCover K t).pr (motion a k v.val) = pieceMap K t k v)
    (hc : ∀ k (v : Piece K), (pieceCover K u).pr (motion c k v.val) = pieceMap K u k v)
    (Q : Pants K ≃ₜ Pants K) (F : Double K t ≃ₜ Double K u) (shift : Fin 3 → ℝ) :
    let M := closedDoubleSurface BolzaFN.lengths t
    let N := closedDoubleSurface BolzaFN.lengths u
    let e := closedDoubleHomeomorph BolzaFN.lengths u
    let S := ((closedDoubleHomeomorph BolzaFN.lengths t).trans F).trans e.symm
    let E (i : Fin 3) := band P hL m hm i (hw i)
    let B (i : Fin 3) := openPantsBand (E i)
    (∀ i v, Q (E i v) = E i (TwistHalfBand.shear (period K i) w (shift i) v)) →
    (∀ x, (∀ i, x ∉ range (E i)) → Q x = x) →
    (∀ j v, F (incl K t j v) = incl K u j (Q v)) →
    (∀ z, N.projection (T z) = S (M.projection z)) →
    MeasurePreserving S (PaperSkeleton.Model.volume M) (PaperSkeleton.Model.volume N) →
    ∀ᵐ x ∂PaperSkeleton.Model.volume N,
      x ∉ ⋃ i, e ⁻¹' sewnCollar K u (B i) →
        ∃ (z : ℍ) (g : SL(2, ℝ)), N.projection (T z) = x ∧
          (T : ℍ → ℍ) =ᶠ[𝓝 z] nativeSL2 g := by
  dsimp only
  intro hQ hOff hF hT hS
  let M := closedDoubleSurface BolzaFN.lengths t
  let N := closedDoubleSurface BolzaFN.lengths u
  let e₀ := closedDoubleHomeomorph BolzaFN.lengths t
  let e := closedDoubleHomeomorph BolzaFN.lengths u
  let S := (e₀.trans F).trans e.symm
  let E (i : Fin 3) := band P hL m hm i (hw i)
  let B (i : Fin 3) := openPantsBand (E i)
  have hp : ∀ᵐ y ∂pantsArea K, y ∈ (pantsCuffs K)ᶜ ∧
      ((∀ i, y ∉ B i) → ∀ i, y ∉ range (E i)) := by
    have hC : ∀ᵐ y ∂pantsArea K, y ∉ pantsCuffs K := by
      rw [ae_iff]
      have he : {y | ¬ y ∉ pantsCuffs K} = pantsCuffs K := Set.ext fun _ => not_not
      rw [he]
      exact ThetaFamily.DoubleDecomposition.SideArea.pantsCuffs_null K
    filter_upwards [hC, ae_outside_closed_bands P hL m hm hw] with y hy hOutside
    exact ⟨hy, hOutside⟩
  have hSource := ae_represented_by_pants BolzaFN.lengths t hp
  have hInverse := (hS.symm S.toMeasurableEquiv).quasiMeasurePreserving
  filter_upwards [hInverse.ae hSource, hInverse.ae (ae_open_tile BolzaFN.lengths t a ha)] with x hx hTile
  intro hxOff
  obtain ⟨j, y, ⟨hy, hyClosed⟩, hRead⟩ := hx
  obtain ⟨k, v, hv, hkv⟩ := hTile
  let z := motion a k v.val
  have hz : M.projection z = S.symm x := hkv
  have he₀ : e₀ (M.projection z) = incl K t j y := (congrArg e₀ hz).trans hRead
  obtain ⟨hk, hvRead⟩ := open_tile_reads_bank BolzaFN.lengths t a ha k v j y hy he₀
  have hAt : N.projection (T z) = x := by
    rw [hT, hz, S.apply_symm_apply]
  have he : e x = incl K u j (Q y) := by
    rw [← hAt, hT]
    change e (e.symm (F (e₀ (M.projection z)))) = _
    rw [e.apply_symm_apply, he₀, hF]
  have hyOpen (i : Fin 3) : y ∉ B i := by
    intro hyi
    have hQi := pants_twist_maps_open_band Q (E i) (hQ i) hyi
    apply hxOff
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change e x ∈ sewnCollar K u (B i)
    rw [he]
    cases j
    · exact Or.inl (mem_image_of_mem _ hQi)
    · exact Or.inr (mem_image_of_mem _ hQi)
  have hQGerm := pants_twist_identity_germ Q (fun i => (band_embedding P hL m hm i (hw i)).isClosed_range)
    hOff (hyClosed hyOpen)
  rw [← hvRead] at hQGerm
  obtain ⟨g, hg⟩ := off_band_native_germ t u a c ha hc Q F T hF hT k v hv hQGerm
  exact ⟨z, g, hAt, hg⟩

/-- Away from the three physical collars the same lift composition has
the native length distortion. The cuff and both edge slices are null. -/
theorem ae_physical_off_bank {X : GenusTwo} {l : Lengths}
    {D : PantsDecomposition X l} {b : Bool} {cut : CutInputs D b}
    (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (hw : ∀ i, BankWidth cut i) (t u : Triple) (L T : ℍ ≃ₜ ℍ)
    (a c : Bool × Bool → SL(2, ℝ))
    (ha : ∀ k (v : Piece K), (pieceCover K t).pr (motion a k v.val) = pieceMap K t k v)
    (hc : ∀ k (v : Piece K), (pieceCover K u).pr (motion c k v.val) = pieceMap K u k v)
    (Q : Pants K ≃ₜ Pants K) (F : Double K t ≃ₜ Double K u) (shift : Fin 3 → ℝ) :
    let M := closedDoubleSurface BolzaFN.lengths t
    let N := closedDoubleSurface BolzaFN.lengths u
    let e := closedDoubleHomeomorph BolzaFN.lengths u
    let S := ((closedDoubleHomeomorph BolzaFN.lengths t).trans F).trans e.symm
    let E (i : Fin 3) := band P hL m hm i (hw i)
    let B (i : Fin 3) := openPantsBand (E i)
    (∀ i v, Q (E i v) = E i (TwistHalfBand.shear (period K i) w (shift i) v)) →
    (∀ x, (∀ i, x ∉ range (E i)) → Q x = x) →
    (∀ j v, F (incl K t j v) = incl K u j (Q v)) →
    (∀ z, N.projection (T z) = S (M.projection z)) →
    MeasurePreserving S (PaperSkeleton.Model.volume M) (PaperSkeleton.Model.volume N) →
    (∀ᵐ z : ℍ ∂(volume : Measure ℍ), DifferentiableAt ℝ (upperExpression L) (z : ℂ)) →
    ∀ δ ε : N.carrier → ℝ,
      (∀ z, CalibrationSum.distortion (coeff L) z = δ (N.projection z)) →
      (∀ z, CalibrationSum.distortion (coeff (T.trans L)) z = ε (N.projection (T z))) →
      ∀ᵐ x ∂PaperSkeleton.Model.volume N,
        x ∉ ⋃ i, e ⁻¹' sewnCollar K u (B i) → ε x = δ x := by
  dsimp only
  intro hQ hOff hF hT hS hLreg δ ε hδ hε
  let N := closedDoubleSurface BolzaFN.lengths u
  have hMotion := ae_off_bank_motion_representatives P hL m hm hw t u T a c ha hc Q F shift
    hQ hOff hF hT hS
  filter_upwards [hMotion, ae_all_lifts N hLreg] with x hx hReg
  intro hxOff
  obtain ⟨z, g, hAt, hg⟩ := hx hxOff
  have hDensity := composition_density_of_motion_germ L T z g hg (hReg (T z) hAt)
  simpa only [hδ, hε, hAt] using hDensity

#print axioms ae_represented_by_pants
#print axioms ae_off_bank_motion_representatives
#print axioms ae_physical_off_bank

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOffDensity
