/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070TwistGermMetric
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalShear
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankParameters
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionOffBand

/-! Local distance on both open parts of the sewn twist, at every lift. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070TwistSheetMetric

open Set Filter Topology Model Theta
open HyperbolicPants.Gluing (Pants Piece)
open MetricPants.ActualCutInputs (CutInputs)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.Double (Double incl)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon pieceCover)
open ThetaFamily.OrbitSurface.DoublePieces (pieceMap)
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant projection_continuous)
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open LengthTileDomain (motion)
open ThinPartEdgePrimitive (phase)
open AC0070ThetaDistortionBankPlane (fixedBankPlane)
open AC0070ThetaDistortionBankParameters (planeBank_surj_open)
open AC0070ThetaDistortionCanonicalBank (bankMotion canonical_bank_projects)
open AC0070ThetaDistortionCanonicalShear (canonical_twist_germ)
open AC0070ThetaDistortionCutPantsReflection (openPlacement)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionLength (intermediate)
open AC0070ThetaDistortionLiftGerm (twist_lift_germ)
open AC0070ThetaDistortionOffBand (pants_twist_identity_germ)
open AC0070ThetaDistortionPantsBandCoordinates (openPantsBand)
open AC0070ThetaDistortionReferenceBands (band band_embedding band_cuff)
open AC0070ThetaDistortionSewing (halfTwist)
open AC0070ThetaDistortionSewnBankGerm
  (sewnBankPlacement sewnBankPlacement_openPlacement sewnBankPlacement_native_germ)
open AC0070TwistGermMetric (local_dist_of_germ)
open scoped UpperHalfPlane MatrixGroups unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)
local notation "M" => closedDoubleSurface BolzaFN.lengths
local notation "e" => closedDoubleHomeomorph BolzaFN.lengths

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- A neighborhood estimate on a single lift transfers to the entire
projection fibre. The target motion is fixed on the transferred neighborhood. -/
theorem local_dist_of_fibre {U V : Surface} (T : ℍ ≃ₜ ℍ) (S : U.carrier → V.carrier)
    (hT : ∀ z, V.projection (T z) = S (U.projection z)) {x y : ℍ}
    (hxy : U.projection x = U.projection y) {C : ℝ}
    (h : ∃ s ∈ 𝓝 x, ∀ z ∈ s, ∀ u ∈ s, dist (T z) (T u) ≤ C * dist z u) :
    ∃ s ∈ 𝓝 y, ∀ z ∈ s, ∀ u ∈ s, dist (T z) (T u) ≤ C * dist z u := by
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck U x y).mp hxy
  let A := (k : ℍ ≃ᵢ ℍ)
  have hProj : S ∘ U.projection ∘ A =ᶠ[𝓝 x] V.projection ∘ T :=
    Eventually.of_forall fun v => (congrArg S (projection_invariant U k v)).trans (hT v).symm
  obtain ⟨d, hd⟩ := twist_lift_germ U V T hT A.continuous.continuousAt
    T.continuous.continuousAt hProj
  obtain ⟨s, hs, hdist⟩ := h
  let W := {v | (d : ℍ ≃ᵢ ℍ) (T (A v)) = T v}
  have hW : W ∈ 𝓝 x := hd
  rw [← hk]
  refine ⟨A '' (s ∩ W), A.toHomeomorph.isOpenMap.image_mem_nhds (inter_mem hs hW), ?_⟩
  rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩ _ ⟨u, ⟨hu, hu'⟩, rfl⟩
  change (d : ℍ ≃ᵢ ℍ) (T (A z)) = T z at hz'
  change (d : ℍ ≃ᵢ ℍ) (T (A u)) = T u at hu'
  rw [← (d : ℍ ≃ᵢ ℍ).dist_eq, hz', hu', A.dist_eq]
  exact hdist z hz u hu

/-- On the complement of the closed collars, the two sewn placements
of the same open pant give the twist lift a single isometry germ. -/
theorem off_band_motion (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (t u : Triple) (a c : Bool × Bool → SL(2, ℝ))
    (ha : ∀ k (v : Piece K), (pieceCover K t).pr (motion a k v.val) = pieceMap K t k v)
    (hc : ∀ k (v : Piece K), (pieceCover K u).pr (motion c k v.val) = pieceMap K u k v)
    (Q : Pants K ≃ₜ Pants K) (F : Double K t ≃ₜ Double K u) (T : ℍ ≃ₜ ℍ)
    (hF : ∀ j v, F (incl K t j v) = incl K u j (Q v))
    (hT : ∀ v, (M u).projection (T v) = (e u).symm (F (e t ((M t).projection v))))
    (j : Bool) (x : ↥((pantsCuffs K)ᶜ)) (hx : (Q : Pants K → Pants K) =ᶠ[𝓝 x.val] id)
    (z : ℍ) (hz : e t ((M t).projection z) = incl K t j x.val) :
    ∃ A : ℍ ≃ᵢ ℍ, (T : ℍ → ℍ) =ᶠ[𝓝 z] A := by
  let R := openPlacement P m hm
  obtain ⟨v, hv⟩ := projection_surjective X.val (R x).val
  have hv' : X.val.projection v ∈ D.side b := hv ▸ (R x).property
  obtain ⟨A, hA⟩ := sewnBankPlacement_native_germ P m hm t j a ha v hv'
  obtain ⟨B, hB⟩ := sewnBankPlacement_native_germ P m hm u j c hc v hv'
  obtain ⟨hv₀, h₀⟩ := hA.self_of_nhds
  have hAt : (M t).projection (A v) = (M t).projection z := by
    rw [← h₀, show (⟨X.val.projection v, hv₀⟩ : D.side b) = R x from Subtype.ext hv,
      sewnBankPlacement_openPlacement, ← hz, Homeomorph.symm_apply_apply]
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck (M t) _ _).mp hAt
  let J := A.trans (k : ℍ ≃ᵢ ℍ)
  let S := (e u).symm ∘ F ∘ e t
  let V : Set ℍ := X.val.projection ⁻¹' D.side b
  let f : ↥V → Pants K := fun z' => (R.symm ⟨X.val.projection z'.val, z'.property⟩).val
  let v₀ : ↥V := ⟨v, hv'⟩
  have hf : Continuous f :=
    continuous_subtype_val.comp (R.symm.continuous.comp
      (((projection_continuous X.val).comp continuous_subtype_val).subtype_mk
        (fun z' : ↥V => z'.property)))
  have hf₀ : f v₀ = x.val := by
    change (R.symm ⟨X.val.projection v, hv'⟩).val = x.val
    rw [show (⟨X.val.projection v, hv'⟩ : D.side b) = R x from Subtype.ext hv,
      R.symm_apply_apply]
  have hFix : ∀ᶠ z' in 𝓝 v₀, Q (f z') = f z' :=
    hf.continuousAt (show {y | Q y = y} ∈ 𝓝 (f v₀) by rw [hf₀]; exact hx)
  have hRead : S ∘ (M t).projection ∘ J =ᶠ[𝓝 v] (M u).projection ∘ B := by
    have hV : IsOpen V := (D.openSide b).preimage (projection_continuous X.val)
    change ∀ᶠ y in 𝓝 v, S ((M t).projection (J y)) = (M u).projection (B y)
    have hMap := hV.isOpenEmbedding_subtypeVal.map_nhds_eq v₀
    rw [show v = v₀.val from rfl, ← hMap, Filter.eventually_map]
    rw [show v = v₀.val from rfl, ← hMap, Filter.eventually_map] at hA hB
    filter_upwards [hFix, hA, hB] with z' hw h₁ h₂
    obtain ⟨hw₁, h₁⟩ := h₁
    obtain ⟨hw₂, h₂⟩ := h₂
    let y := R.symm ⟨X.val.projection z'.val, z'.property⟩
    have hy : R y = ⟨X.val.projection z'.val, z'.property⟩ := R.apply_symm_apply _
    change S ((M t).projection ((k : ℍ ≃ᵢ ℍ) (A z'.val))) = (M u).projection (B z'.val)
    rw [projection_invariant, ← h₁, ← h₂,
      show (⟨X.val.projection z'.val, hw₁⟩ : D.side b) = openPlacement P m hm y from hy.symm,
      sewnBankPlacement_openPlacement, sewnBankPlacement_openPlacement]
    change (e u).symm (F (e t ((e t).symm (incl K t j y.val)))) = _
    rw [Homeomorph.apply_symm_apply, hF, show Q y.val = y.val from hw]
  obtain ⟨d, hd⟩ := twist_lift_germ (M t) (M u) T (S := S) hT
    J.continuous.continuousAt B.continuous.continuousAt hRead
  refine ⟨J.symm.trans (B.trans (d : ℍ ≃ᵢ ℍ).symm), ?_⟩
  change ∀ᶠ y in 𝓝 z, T y = (d : ℍ ≃ᵢ ℍ).symm (B (J.symm y))
  rw [show z = J.toHomeomorph v from hk.symm, ← J.toHomeomorph.map_nhds_eq, Filter.eventually_map]
  filter_upwards [hd] with z' hw
  change (d : ℍ ≃ᵢ ℍ) (T (J z')) = B z' at hw
  change T (J z') = (d : ℍ ≃ᵢ ℍ).symm (B (J.symm (J z')))
  rw [J.symm_apply_apply, ← hw, IsometryEquiv.symm_apply_apply]

/-- Every point outside the closed collars is in the open pant.
At all such points the twist is locally an isometry. At every point
of an open collar the canonical twist estimate applies on any lift. -/
theorem local_dist_of_sheet (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (hw : ∀ i, BankWidth cut i) (p : Point) (a c : Bool × Bool → SL(2, ℝ)) :
    let t := twist BolzaFN.point
    let u := twist (intermediate p)
    let E (i : Fin 3) := band P hL m hm i (hw i)
    (∀ k (v : Piece K), (pieceCover K t).pr (motion a k v.val) = pieceMap K t k v) →
    (∀ k (v : Piece K), (pieceCover K u).pr (motion c k v.val) = pieceMap K u k v) →
    ∀ (Q : Pants K ≃ₜ Pants K) (F : Double K t ≃ₜ Double K u) (T : ℍ ≃ₜ ℍ),
      (∀ i v, Q (E i v) = E i (TwistHalfBand.shear (period K i) w (halfTwist p i) v)) →
      (∀ y, (∀ i, y ∉ range (E i)) → Q y = y) →
      (∀ j v, F (incl K t j v) = incl K u j (Q v)) →
      (∀ v, (M u).projection (T v) = (e u).symm (F (e t ((M t).projection v)))) →
      ∀ (j : Bool) (y : Pants K) (z : ℍ), e t ((M t).projection z) = incl K t j y →
        ((∀ i, y ∉ range (E i)) → ∃ A : ℍ ≃ᵢ ℍ, (T : ℍ → ℍ) =ᶠ[𝓝 z] A) ∧
        (∀ i, y ∈ openPantsBand (E i) →
          ∃ s ∈ 𝓝 z, ∀ v ∈ s, ∀ r ∈ s,
            dist (T v) (T r) ≤ (1 + Real.cosh w * (|halfTwist p i| / phase w)) * dist v r) := by
  dsimp only
  intro ha hc Q F T hQ hOff hF hT j y z hz
  let t := twist BolzaFN.point
  let u := twist (intermediate p)
  constructor
  · intro hy
    have hy' : y ∈ (pantsCuffs K)ᶜ := by
      intro h
      obtain ⟨i, s, hs⟩ := mem_iUnion.mp h
      exact hy i ⟨(s, 0), (band_cuff P hL m hm i (hw i) s).trans hs⟩
    have hg := pants_twist_identity_germ Q
      (fun i => (band_embedding P hL m hm i (hw i)).isClosed_range) hOff hy
    exact off_band_motion P m hm t u a c ha hc Q F T hF hT j ⟨y, hy'⟩ hg z hz
  · intro i hy
    obtain ⟨q, hq, hqY⟩ := planeBank_surj_open P hL m hm i (hw i) hy
    let A := bankMotion P m i j a
    let B := bankMotion P m i j c
    have hRead : (M t).projection (A (fixedBankPlane P i q)) = (M t).projection z := by
      rw [show (M t).projection (A (fixedBankPlane P i q)) = _ from
        canonical_bank_projects P hL m hm i (hw i) t j a ha hq, hqY, ← hz,
        Homeomorph.symm_apply_apply]
    obtain ⟨G, _, hg⟩ := canonical_twist_germ P hL m hm p i (hw i) j a c ha hc Q
      (hQ i) F T hF hT hq
    exact local_dist_of_fibre T ((e u).symm ∘ F ∘ e t) hT hRead
      (local_dist_of_germ P hL p i A B T G hq hg)

end Bolza.PaperSkeleton.IntegratedChart.AC0070TwistSheetMetric

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070TwistSheetMetric.local_dist_of_fibre
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070TwistSheetMetric.off_band_motion
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070TwistSheetMetric.local_dist_of_sheet
