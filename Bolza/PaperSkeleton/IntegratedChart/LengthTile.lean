/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthOriented
import Bolza.PaperSkeleton.IntegratedChart.LengthMapSewn
import Bolza.PaperSkeleton.IntegratedChart.ReflectedLengthDensity
import Bolza.HyperbolicPants.Topology

/-! The energy of the length map on each moved tile of both sheets. A lift `U` with `U ∘ (g ∘ σ) = (g' ∘ σ) ∘ L` on a hexagon `K`, where `σ` is the
orientation of the sheet (the identity or the reflection of the second sheet), has the derivative bounds of `L` and the same energy on the tile
`g (σ K)`. The lemmas for the reflection are those of `ReflectedLengthDensity`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap
open HyperbolicPolygons HyperbolicPolygons.Hexagon HyperbolicPants.Gluing WPNativeBeltramiDifferential MeasureTheory ThinPartUniformizingAction WPNativeQuadraticPullback
open ThetaChart.ProjectiveDeckCovariance ReflectedLengthDensity
open ThetaFamily.Reflection (conjugation conjugation_involutive)
open ThetaFamily.DoubleAtlasBall (pieceOrientation)
open scoped UpperHalfPlane Topology ENNReal NNReal MatrixGroups

/-- The conclusions of the length map on a set: derivative, positive determinant and coefficient at most `k` almost everywhere, and energy `E`. -/
def EnergyOn (k E : ℝ) (U : ℍ ≃ₜ ℍ) (A : Set ℍ) : Prop :=
  (∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict A, DifferentiableAt ℝ (upperExpression U) (z : ℂ) ∧ 0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ)) ∧ ‖coeff U (z : ℂ)‖ ≤ k) ∧
    IntegrableOn (CalibrationSum.distortion (coeff U)) A ∧ ∫ z : ℍ in A, CalibrationSum.distortion (coeff U) z = E

/-- `U` between two motions. -/
def moved (a b : SL(2, ℝ)) (U : ℍ ≃ₜ ℍ) : ℍ ≃ₜ ℍ := ((nativeSL2 a).toHomeomorph.trans U).trans (nativeSL2 b).toHomeomorph

theorem moved_apply (a b : SL(2, ℝ)) (U : ℍ ≃ₜ ℍ) (z : ℍ) : moved a b U z = nativeSL2 b (U (nativeSL2 a z)) := rfl

theorem moved_chart (a b : SL(2, ℝ)) (U : ℍ ≃ₜ ℍ) (z : ℍ) (h : DifferentiableAt ℝ (upperExpression U) (nativeSL2 a z : ℍ)) :
    DifferentiableAt ℝ (upperExpression (moved a b U)) (z : ℂ) ∧
      (0 < realDet (fderiv ℝ (upperExpression U) (nativeSL2 a z : ℍ)) → 0 < realDet (fderiv ℝ (upperExpression (moved a b U)) (z : ℂ))) ∧
      ‖coeff (moved a b U) (z : ℂ)‖ = ‖coeff U (nativeSL2 a z : ℍ)‖ := by
  obtain ⟨α, hα, A⟩ := motion_deriv a z
  obtain ⟨β, hβ, B⟩ := motion_deriv b (U (nativeSL2 a z))
  have ea : upperExpression (nativeSL2 a) (z : ℂ) = (nativeSL2 a z : ℍ) := upperExpression_apply _ z
  have e : upperExpression (moved a b U) =ᶠ[𝓝 (z : ℂ)] upperExpression (nativeSL2 b) ∘ upperExpression U ∘ upperExpression (nativeSL2 a) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    let u : ℍ := ⟨w, hw⟩
    change upperExpression (moved a b U) (u : ℂ) = upperExpression (nativeSL2 b) (upperExpression U (upperExpression (nativeSL2 a) (u : ℂ)))
    rw [upperExpression_apply, upperExpression_apply, upperExpression_apply, upperExpression_apply, moved_apply]
  have hB : HasDerivAt (upperExpression (nativeSL2 b)) β (upperExpression U (nativeSL2 a z : ℍ)) := by rw [upperExpression_apply]; exact B
  have hD : HasFDerivAt (upperExpression U) (fderiv ℝ (upperExpression U) (nativeSL2 a z : ℍ)) (upperExpression (nativeSL2 a) z) := by rw [ea]; exact h.hasFDerivAt
  have q := HasFDerivAt.comp (z : ℂ) (g := upperExpression (nativeSL2 b)) (f := upperExpression U ∘ upperExpression (nativeSL2 a))
    (by rw [Function.comp_apply, ea]; exact hB.hasFDerivAt.restrictScalars ℝ) (hD.comp (z : ℂ) (A.hasFDerivAt.restrictScalars ℝ))
  have q' := q.congr_of_eventuallyEq e
  obtain ⟨c1, c2⟩ := conformal_change (D := fderiv ℝ (upperExpression U) (nativeSL2 a z : ℍ)) (D' := fderiv ℝ (upperExpression (moved a b U)) z) hα hβ fun t => by
    rw [q'.fderiv]
    change (fderiv ℝ (upperExpression U) (nativeSL2 a z : ℍ)) (t • α) • β = _
    rw [smul_eq_mul, smul_eq_mul, mul_comm, mul_comm t]
  refine ⟨q'.differentiableAt, fun p => ?_, ?_⟩
  · rw [c1]; exact mul_pos (mul_pos (Complex.normSq_pos.mpr hβ) (Complex.normSq_pos.mpr hα)) p
  · have c (U : ℍ ≃ₜ ℍ) (z : ℍ) : coeff U (z : ℂ) = antiPart (fderiv ℝ (upperExpression U) z) / linearPart (fderiv ℝ (upperExpression U) z) :=
      _root_.ite_eq_left z.im_pos
    rw [c, c, c2]

theorem EnergyOn.moved {k E : ℝ} {U : ℍ ≃ₜ ℍ} {A : Set ℍ} (h : EnergyOn k E U A) (hA : MeasurableSet A) (a b : SL(2, ℝ)) :
    EnergyOn k E (moved a b U) (nativeSL2 a ⁻¹' A) := by
  obtain ⟨h1, h2, h3⟩ := h
  have me : MeasurableEmbedding (nativeSL2 a) := (nativeSL2 a).toHomeomorph.measurableEmbedding
  have mr : MeasurePreserving (nativeSL2 a) ((volume : Measure ℍ).restrict (nativeSL2 a ⁻¹' A)) (volume.restrict A) := (motion_measurePreserving a).restrict_preimage hA
  have t := mr.quasiMeasurePreserving.ae h1
  have d : (fun z : ℍ => CalibrationSum.distortion (coeff U) (nativeSL2 a z)) =ᵐ[(volume : Measure ℍ).restrict (nativeSL2 a ⁻¹' A)]
      CalibrationSum.distortion (coeff (LengthMap.moved a b U)) := by
    filter_upwards [t] with z hz
    rw [CalibrationSum.distortion, CalibrationSum.distortion, (moved_chart a b U z hz.1).2.2]
  refine ⟨?_, ((mr.integrable_comp_emb me).mpr h2).congr d, ?_⟩
  · filter_upwards [t] with z hz
    obtain ⟨p1, p2, p3⟩ := moved_chart a b U z hz.1
    exact ⟨p1, p2 hz.2.1, p3.trans_le hz.2.2⟩
  · rw [← h3, ← mr.integral_comp me]; exact integral_congr_ae (d.mono fun z h => h.symm)

theorem EnergyOn.reflected {k E : ℝ} {U : ℍ ≃ₜ ℍ} {A : Set ℍ} (h : EnergyOn k E U A) (hA : MeasurableSet A) :
    EnergyOn k E (reflected U) (conjugation ⁻¹' A) := by
  obtain ⟨p1, p2, p3⟩ := reflected_region U hA h.1 h.2.1
  exact ⟨p1, p2, p3.trans h.2.2⟩

theorem reflected_apply (U : ℍ ≃ₜ ℍ) (z : ℍ) : reflected U z = conjugation (U (conjugation z)) := rfl

theorem reflected_reflected (U : ℍ ≃ₜ ℍ) : reflected (reflected U) = U := by
  ext1 z; rw [reflected_apply, reflected_apply, conjugation_involutive, conjugation_involutive]

/-- **One tile of either sheet.** -/
theorem energy_tile {k E : ℝ} {A : Set ℍ} (hA : MeasurableSet A) {f : A → ℍ} (h : ∀ V : ℍ ≃ₜ ℍ, (∀ z : A, V z.1 = f z) → EnergyOn k E V A)
    (c : Bool) (g g' : SL(2, ℝ)) (U : ℍ ≃ₜ ℍ) (hU : ∀ z : A, U (nativeSL2 g (pieceOrientation c z.1)) = nativeSL2 g' (pieceOrientation c (f z))) :
    EnergyOn k E U ((nativeSL2 g ∘ pieceOrientation c) '' A) := by
  have inv (a : SL(2, ℝ)) (z : ℍ) : nativeSL2 a⁻¹ (nativeSL2 a z) = z := by rw [map_inv]; exact (nativeSL2 a).symm_apply_apply z
  have inv' (a : SL(2, ℝ)) (z : ℍ) : nativeSL2 a (nativeSL2 a⁻¹ z) = z := by rw [map_inv]; exact (nativeSL2 a).apply_symm_apply z
  set V := moved g g'⁻¹ U with hV
  have back : moved g⁻¹ g' V = U := by ext1 z; rw [moved_apply, hV, moved_apply, inv', inv']
  have im (B : Set ℍ) : nativeSL2 g⁻¹ ⁻¹' B = nativeSL2 g '' B := by
    ext z; exact ⟨fun h => ⟨_, h, inv' g z⟩, by rintro ⟨w, hw, rfl⟩; rw [Set.mem_preimage, inv]; exact hw⟩
  rw [Set.image_comp, ← im, ← back]
  cases c with
  | false =>
    have e : (pieceOrientation false '' A : Set ℍ) = A := Set.image_id A
    rw [e]
    exact (h V fun z => (congrArg (nativeSL2 g'⁻¹) (hU z)).trans (inv g' _)).moved hA g⁻¹ g'
  | true =>
    have e : (pieceOrientation true '' A : Set ℍ) = conjugation ⁻¹' A := by
      ext z; exact ⟨by rintro ⟨w, hw, rfl⟩; exact (congrArg (· ∈ A) (conjugation_involutive w)).mpr hw, fun h => ⟨_, h, conjugation_involutive z⟩⟩
    have r : EnergyOn k E (reflected V) A := h _ fun z => by
      have q : V (conjugation z.1) = conjugation (f z) := (congrArg (nativeSL2 g'⁻¹) (hU z)).trans (inv g' _)
      rw [reflected_apply, q, conjugation_involutive]
    have r' := r.reflected hA
    rw [reflected_reflected] at r'
    rw [e]
    exact r'.moved (conjugation.continuous.measurable hA) g⁻¹ g'

/-- Tiles that cover the plane give the bound on the whole plane. -/
theorem ae_of_tiles {ι : Type*} [Countable ι] {k E : ℝ} {U : ℍ ≃ₜ ℍ} {T : ι → Set ℍ} (cover : ⋃ i, T i = Set.univ) (h : ∀ i, EnergyOn k E U (T i)) :
    ∀ᵐ z : ℍ, DifferentiableAt ℝ (upperExpression U) (z : ℂ) ∧ 0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ)) ∧ ‖coeff U (z : ℂ)‖ ≤ k := by
  rw [← Measure.restrict_univ (μ := (volume : Measure ℍ)), ← cover, ae_restrict_iUnion_iff]
  exact fun i => (h i).1

/-- Finitely many tiles with null overlaps: the bounds hold on the union and the energies add. -/
theorem EnergyOn.iUnion {ι : Type*} [Fintype ι] {k E : ℝ} {U : ℍ ≃ₜ ℍ} {T : ι → Set ℍ} (hT : ∀ i, MeasurableSet (T i))
    (hd : Pairwise (Function.onFun (AEDisjoint (volume : Measure ℍ)) T)) (h : ∀ i, EnergyOn k E U (T i)) : EnergyOn k (Fintype.card ι * E) U (⋃ i, T i) := by
  have i : IntegrableOn (CalibrationSum.distortion (coeff U)) (⋃ i, T i) := integrableOn_finite_iUnion.mpr fun i => (h i).2.1
  refine ⟨(ae_restrict_iUnion_iff T _).mpr fun i => (h i).1, i, ?_⟩
  rw [integral_iUnion_ae (fun i => (hT i).nullMeasurableSet) hd i, tsum_fintype, Finset.sum_congr rfl fun i _ => (h i).2.2]
  simp

open HalfLengths in
/-- **The length map for lifts.** The constants depend on the two triples of half-cuffs only. For all positively oriented hexagons `K`, `K'` with these
half-cuffs there is one homeomorphism `L` with labelled sides and seams, scaled cuffs and Lipschitz bounds, such that each homeomorphism `U` of the plane
that is `L` between two tiles of the same sheet has the bounds and a quarter of the length sum on this tile. -/
theorem exists_length_map_on_tiles (H H' : HalfLengths) : ∃ (k : ℝ) (C C' : ℝ≥0), 0 < k ∧ k < 1 ∧ ∀ K K' : RightAngledHexagon,
    (∀ i, K.length (cuffIndex i) = H.a i) → (∀ i, K'.length (cuffIndex i) = H'.a i) →
    0 < HyperbolicPolygons.FanCoverage.orientation K → 0 < HyperbolicPolygons.FanCoverage.orientation K' → ∃ L : Piece K ≃ₜ Piece K',
      (∀ m z, (L z).1 ∈ K'.side m ↔ z.1 ∈ K.side m) ∧ (∀ z, L z ∈ seamSet K' ↔ z ∈ seamSet K) ∧
      (∀ i z w, z.1 ∈ K.side (cuffIndex i) → w.1 ∈ K.side (cuffIndex i) →
        dist (L z) (L w) = K'.length (cuffIndex i) / K.length (cuffIndex i) * dist z w) ∧
      LipschitzWith C L ∧ LipschitzWith C' L.symm ∧
      ∀ (c : Bool) (g g' : SL(2, ℝ)) (U : ℍ ≃ₜ ℍ),
        (∀ z : Piece K, U (nativeSL2 g (pieceOrientation c z.1)) = nativeSL2 g' (pieceOrientation c (L z).1)) →
        EnergyOn k (1 / 4 * lengthSum H H') U ((nativeSL2 g ∘ pieceOrientation c) '' Area.region K) := by
  obtain ⟨k, C, C', k0, k1, h⟩ := exists_oriented_length_map H H'
  refine ⟨k, C, C', k0, k1, fun K K' l l' o o' => ?_⟩
  obtain ⟨-, -, -, L, -, -, -, h1, h2, h3, h4, h5, h6⟩ := h K K' l l' o o'
  exact ⟨L, h1, h2, h3, h4, h5, energy_tile (HyperbolicPants.Topology.region_compact K).isClosed.measurableSet h6⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthMap

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.moved_chart
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.EnergyOn.moved
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.EnergyOn.reflected
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.energy_tile
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.ae_of_tiles
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.EnergyOn.iUnion
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.exists_length_map_on_tiles
