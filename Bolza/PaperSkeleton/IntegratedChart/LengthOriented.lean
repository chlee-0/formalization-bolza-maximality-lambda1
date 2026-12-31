/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthLipschitz
import Bolza.PaperSkeleton.IntegratedChart.LengthMapOrientation
import Bolza.ThinPartUniformizingAction
import Bolza.WPNativeBeltramiDifferential
import Bolza.WPNativeQuadraticPullback

/-! The length map between two arbitrary positively oriented labelled hexagons. It is `nativeMap`
between two motions of `SL(2, ℝ)`, so all conclusions, also the energy, hold for the map that is
sewn. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Real unitInterval HyperbolicPolygons HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing WPNativeBeltramiDifferential MeasureTheory ThinPartUniformizingAction WPNativeQuadraticPullback
open scoped UpperHalfPlane Topology ENNReal NNReal MatrixGroups

/-! ## Motions of `SL(2, ℝ)` -/

/-- A motion has a nonzero complex derivative in the chart of the upper half-plane. -/
theorem motion_deriv (a : SL(2, ℝ)) (z : ℍ) : ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (upperExpression (nativeSL2 a)) c (z : ℂ) := by
  let m := Matrix.SpecialLinearGroup.mapGL ℝ a
  have hm : 0 < m.val.det := by simp [m]
  exact ⟨m.val.det / UpperHalfPlane.denom m z ^ 2, div_ne_zero (by exact_mod_cast hm.ne') (pow_ne_zero 2 (UpperHalfPlane.denom_ne_zero m z)),
    (UpperHalfPlane.hasStrictDerivAt_smul hm z).hasDerivAt⟩

theorem motion_measurePreserving (a : SL(2, ℝ)) : MeasurePreserving (nativeSL2 a) (volume : Measure ℍ) volume :=
  measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ a) (volume : Measure ℍ)

/-- **Conformal changes on both sides** keep the sign of the determinant and the absolute value of the coefficient. -/
theorem conformal_change {D D' : ℂ →L[ℝ] ℂ} {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (h : ∀ t, D' t = β * D (α * t)) :
    realDet D' = Complex.normSq β * Complex.normSq α * realDet D ∧ ‖antiPart D' / linearPart D'‖ = ‖antiPart D / linearPart D‖ := by
  have e1 : linearPart D' = β * α * linearPart D := by
    rw [linearPart, h, h, decomposition D (α * 1), decomposition D (α * Complex.I)]
    simp only [map_mul, Complex.conj_I, mul_one]
    linear_combination (-(β * linearPart D * α) / 2 + β * antiPart D * (starRingEnd ℂ) α / 2) * Complex.I_sq
  have e2 : antiPart D' = β * (starRingEnd ℂ) α * antiPart D := by
    rw [antiPart, h, h, decomposition D (α * 1), decomposition D (α * Complex.I)]
    simp only [map_mul, Complex.conj_I, mul_one]
    linear_combination (β * linearPart D * α / 2 - β * antiPart D * (starRingEnd ℂ) α / 2) * Complex.I_sq
  constructor
  · rw [determinant, determinant, e1, e2]
    simp only [Complex.normSq_mul, Complex.normSq_conj]; ring
  · have a := norm_ne_zero_iff.mpr hα; have b := norm_ne_zero_iff.mpr hβ
    rw [e1, e2, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj]
    exact mul_div_mul_left _ _ (mul_ne_zero b a)

/-- A motion that matches the closed regions, as an isometry of the pieces. -/
def pieceMotion {K K' : RightAngledHexagon} (a : SL(2, ℝ)) (h : ∀ z, nativeSL2 a z ∈ Area.region K' ↔ z ∈ Area.region K) : Piece K ≃ᵢ Piece K' where
  toFun z := ⟨nativeSL2 a z.1, (h _).mpr z.2⟩
  invFun z := ⟨(nativeSL2 a).symm z.1, (h _).mp (by rw [IsometryEquiv.apply_symm_apply]; exact z.2)⟩
  left_inv z := Subtype.ext ((nativeSL2 a).symm_apply_apply z.1)
  right_inv z := Subtype.ext ((nativeSL2 a).apply_symm_apply z.1)
  isometry_toFun := Isometry.of_dist_eq fun z w => (nativeSL2 a).dist_eq z.1 w.1

namespace HalfLengths
variable {H H' : HalfLengths}

theorem nativeMap_symm : (H.nativeMap H').symm = H'.nativeMap H := by
  ext1 z
  obtain ⟨x, rfl⟩ := H'.pointOf_surjective z
  rw [nativeMap_apply, Homeomorph.symm_apply_eq, nativeMap_apply]

variable (H) in
/-- Almost each point of the closed hexagon is an inner point. -/
theorem ae_interior : ∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict (Area.region H.native), ∀ᶠ w : ℂ in 𝓝 (z : ℂ), ∃ p : Piece H.native, (p.1 : ℂ) = w := by
  let W : ℂ → ℂ := Function.extend (fun p : Piece H.native => (p.1 : ℂ)) (fun p => ((H.nativeMap H p).1 : ℂ)) 0
  have inj : Function.Injective fun p : Piece H.native => (p.1 : ℂ) := fun _ _ h => Subtype.ext (UpperHalfPlane.ext h)
  have hW (p : Piece H.native) : W (p.1 : ℂ) = ((H.nativeMap H p).1 : ℂ) := inj.extend_apply _ _ p
  obtain ⟨k, -, -, h⟩ := exists_coeff_bound (H := H) (H' := H)
  filter_upwards [h W hW, ae_restrict_mem H.region_measurable] with z hz hm
  have n : W z ≠ 0 := by rw [hW ⟨z, hm⟩]; exact UpperHalfPlane.ne_zero _
  filter_upwards [hz.1.continuousAt.eventually_ne n] with w hw
  by_contra hc
  exact hw (Function.extend_apply' _ _ _ hc)

/-! ## The derivative after the two motions -/

variable {K K' : RightAngledHexagon} {a b : SL(2, ℝ)}

/-- The map `b ∘ nativeMap ∘ a` between the closed hexagons. -/
def orientedMap (H H' : HalfLengths) (ha : ∀ z, nativeSL2 a z ∈ Area.region H.native ↔ z ∈ Area.region K) (hb : ∀ z, nativeSL2 b z ∈ Area.region K' ↔ z ∈ Area.region H'.native) :
    Piece K ≃ₜ Piece K' := ((pieceMotion a ha).toHomeomorph.trans (H.nativeMap H')).trans (pieceMotion b hb).toHomeomorph

theorem orientedMap_apply (ha : ∀ z, nativeSL2 a z ∈ Area.region H.native ↔ z ∈ Area.region K) (hb : ∀ z, nativeSL2 b z ∈ Area.region K' ↔ z ∈ Area.region H'.native) (z : Piece K) :
    (orientedMap H H' ha hb z).1 = nativeSL2 b (H.nativeMap H' ⟨nativeSL2 a z.1, (ha _).mpr z.2⟩).1 := rfl

section Laws
variable (ha : ∀ z, nativeSL2 a z ∈ Area.region H.native ↔ z ∈ Area.region K) (hb : ∀ z, nativeSL2 b z ∈ Area.region K' ↔ z ∈ Area.region H'.native)

theorem orientedMap_comm (z : Piece K) : orientedMap H H' ha hb z = pieceMotion b hb (H.nativeMap H' (pieceMotion a ha z)) := rfl

theorem orientedMap_dist (z w : Piece K) : dist (orientedMap H H' ha hb z) (orientedMap H H' ha hb w) =
    dist (H.nativeMap H' (pieceMotion a ha z)) (H.nativeMap H' (pieceMotion a ha w)) := by
  rw [orientedMap_comm, orientedMap_comm]; exact (pieceMotion b hb).dist_eq _ _

theorem orientedMap_lipschitz {C : ℝ≥0} (h : LipschitzWith C (H.nativeMap H')) : LipschitzWith C (orientedMap H H' ha hb) :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [orientedMap_dist, ← (pieceMotion a ha).dist_eq z w]; exact h.dist_le_mul _ _

theorem orientedMap_symm_lipschitz {C : ℝ≥0} (h : LipschitzWith C (H'.nativeMap H)) : LipschitzWith C (orientedMap H H' ha hb).symm :=
  LipschitzWith.of_dist_le_mul fun z w => by
    obtain ⟨z, rfl⟩ := (orientedMap H H' ha hb).surjective z
    obtain ⟨w, rfl⟩ := (orientedMap H H' ha hb).surjective w
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, orientedMap_dist, ← (pieceMotion a ha).dist_eq z w]
    have e (x) : H'.nativeMap H (H.nativeMap H' x) = x := by rw [← nativeMap_symm]; exact Homeomorph.symm_apply_apply _ x
    have := h.dist_le_mul (H.nativeMap H' (pieceMotion a ha z)) (H.nativeMap H' (pieceMotion a ha w))
    rwa [e, e] at this

theorem orientedMap_side (sa : ∀ m z, nativeSL2 a z ∈ H.native.side m ↔ z ∈ K.side m) (sb : ∀ m z, nativeSL2 b z ∈ K'.side m ↔ z ∈ H'.native.side m)
    (m : Fin 6) (z : Piece K) : (orientedMap H H' ha hb z).1 ∈ K'.side m ↔ z.1 ∈ K.side m := by
  rw [orientedMap_apply]
  exact (sb m _).trans ((H.nativeMap_side H' m _).trans (sa m z.1))

theorem orientedMap_cuff (sa : ∀ m z, nativeSL2 a z ∈ H.native.side m ↔ z ∈ K.side m) (i : Fin 3) {z w : Piece K} (hz : z.1 ∈ K.side (cuffIndex i))
    (hw : w.1 ∈ K.side (cuffIndex i)) : dist (orientedMap H H' ha hb z) (orientedMap H H' ha hb w) = H'.a i / H.a i * dist z w := by
  rw [orientedMap_dist, H.nativeMap_dist H' i ((sa _ _).mpr hz) ((sa _ _).mpr hw), (pieceMotion a ha).dist_eq]

end Laws

/-- Almost everywhere the derivative of the map is the derivative of `nativeMap` with a complex factor on each side. -/
theorem transport (ha : ∀ z, nativeSL2 a z ∈ Area.region H.native ↔ z ∈ Area.region K) (hb : ∀ z, nativeSL2 b z ∈ Area.region K' ↔ z ∈ Area.region H'.native) {W W₀ : ℂ → ℂ}
    (hW : ∀ z : Piece K, W (z.1 : ℂ) = ((orientedMap H H' ha hb z).1 : ℂ)) (h₀ : ∀ z : Piece H.native, W₀ (z.1 : ℂ) = ((H.nativeMap H' z).1 : ℂ))
    {z : ℍ} (hz : z ∈ Area.region K) (hi : ∀ᶠ w : ℂ in 𝓝 ((nativeSL2 a z : ℍ) : ℂ), ∃ p : Piece H.native, (p.1 : ℂ) = w)
    (hd : DifferentiableAt ℝ W₀ (nativeSL2 a z : ℍ)) :
    DifferentiableAt ℝ W z ∧ (0 < realDet (fderiv ℝ W₀ (nativeSL2 a z : ℍ)) → 0 < realDet (fderiv ℝ W z)) ∧
      ‖antiPart (fderiv ℝ W z) / linearPart (fderiv ℝ W z)‖ =
        ‖antiPart (fderiv ℝ W₀ (nativeSL2 a z : ℍ)) / linearPart (fderiv ℝ W₀ (nativeSL2 a z : ℍ))‖ := by
  obtain ⟨α, hα, A⟩ := motion_deriv a z
  obtain ⟨β, hβ, B⟩ := motion_deriv b (H.nativeMap H' ⟨nativeSL2 a z, (ha _).mpr hz⟩).1
  have ea : upperExpression (nativeSL2 a) (z : ℂ) = (nativeSL2 a z : ℍ) := upperExpression_apply _ z
  have e : W =ᶠ[𝓝 (z : ℂ)] upperExpression (nativeSL2 b) ∘ W₀ ∘ upperExpression (nativeSL2 a) := by
    have h1 := A.continuousAt.eventually (by rw [ea]; exact hi)
    filter_upwards [h1, UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw him
    obtain ⟨p, hp⟩ := hw
    let u : ℍ := ⟨w, him⟩
    have hu : (nativeSL2 a u : ℍ) = p.1 := UpperHalfPlane.ext ((upperExpression_apply (nativeSL2 a) u).symm.trans hp.symm)
    have hm : u ∈ Area.region K := (ha u).mp (by rw [hu]; exact p.2)
    have q : (⟨nativeSL2 a u, (ha _).mpr hm⟩ : Piece H.native) = p := Subtype.ext hu
    refine (hW ⟨u, hm⟩).trans ?_
    rw [orientedMap_apply, q, Function.comp_apply, Function.comp_apply, ← hp, h₀, upperExpression_apply]
  have hB : HasDerivAt (upperExpression (nativeSL2 b)) β (W₀ (nativeSL2 a z : ℍ)) := by rw [h₀ ⟨nativeSL2 a z, (ha _).mpr hz⟩]; exact B
  have hD : HasFDerivAt W₀ (fderiv ℝ W₀ (nativeSL2 a z : ℍ)) (upperExpression (nativeSL2 a) z) := by rw [ea]; exact hd.hasFDerivAt
  have h := HasFDerivAt.comp (z : ℂ) (g := upperExpression (nativeSL2 b)) (f := W₀ ∘ upperExpression (nativeSL2 a))
    (by rw [Function.comp_apply, ea]; exact hB.hasFDerivAt.restrictScalars ℝ) (hD.comp (z : ℂ) (A.hasFDerivAt.restrictScalars ℝ))
  have h' := h.congr_of_eventuallyEq e
  obtain ⟨c1, c2⟩ := conformal_change (D := fderiv ℝ W₀ (nativeSL2 a z : ℍ)) (D' := fderiv ℝ W z) hα hβ fun t => by
    rw [h'.fderiv]
    change (fderiv ℝ W₀ (nativeSL2 a z : ℍ)) (t • α) • β = _
    rw [smul_eq_mul, smul_eq_mul, mul_comm, mul_comm t]
  refine ⟨h'.differentiableAt, fun p => ?_, c2⟩
  rw [c1]
  exact mul_pos (mul_pos (Complex.normSq_pos.mpr hβ) (Complex.normSq_pos.mpr hα)) p

/-- The conclusions for the derivative and the energy after the two motions, with the constant `k` of `nativeMap`. -/
theorem oriented_energy {k : ℝ} (hk : ∀ W : ℂ → ℂ, (∀ z : Piece H.native, W (z.1 : ℂ) = ((H.nativeMap H' z).1 : ℂ)) →
      ∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict (Area.region H.native), DifferentiableAt ℝ W z ∧ 0 < realDet (fderiv ℝ W z) ∧
        ‖antiPart (fderiv ℝ W z) / linearPart (fderiv ℝ W z)‖ ≤ k)
    (ha : ∀ z, nativeSL2 a z ∈ Area.region H.native ↔ z ∈ Area.region K) (hb : ∀ z, nativeSL2 b z ∈ Area.region K' ↔ z ∈ Area.region H'.native) {W : ℂ → ℂ}
    (hW : ∀ z : Piece K, W (z.1 : ℂ) = ((orientedMap H H' ha hb z).1 : ℂ)) :
    (∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict (Area.region K), DifferentiableAt ℝ W z ∧ 0 < realDet (fderiv ℝ W z) ∧
        ‖antiPart (fderiv ℝ W z) / linearPart (fderiv ℝ W z)‖ ≤ k) ∧
      IntegrableOn (fun z : ℍ => distortion (fderiv ℝ W z)) (Area.region K) ∧
      ∫ z : ℍ in Area.region K, distortion (fderiv ℝ W z) = 1 / 4 * ∑ s, ∫ x in openSq, ω s x * (num H H' s x - 2 * H.J s x) := by
  obtain ⟨W₀, h₀⟩ := H.exists_extension H'
  have pre : nativeSL2 a ⁻¹' Area.region H.native = Area.region K := Set.ext ha
  have mp := motion_measurePreserving a
  have me : MeasurableEmbedding (nativeSL2 a) := (nativeSL2 a).toHomeomorph.measurableEmbedding
  have mr : MeasurePreserving (nativeSL2 a) ((volume : Measure ℍ).restrict (Area.region K)) (volume.restrict (Area.region H.native)) := by
    rw [← pre]; exact mp.restrict_preimage H.region_measurable
  have hm : MeasurableSet (Area.region K) := by rw [← pre]; exact H.region_measurable.preimage mp.measurable
  have t : ∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict (Area.region K), (DifferentiableAt ℝ W z ∧ 0 < realDet (fderiv ℝ W z) ∧
      ‖antiPart (fderiv ℝ W z) / linearPart (fderiv ℝ W z)‖ ≤ k) ∧ distortion (fderiv ℝ W₀ (nativeSL2 a z : ℍ)) = distortion (fderiv ℝ W z) := by
    filter_upwards [mr.quasiMeasurePreserving.ae (hk W₀ h₀), mr.quasiMeasurePreserving.ae H.ae_interior, ae_restrict_mem hm] with z h1 h2 h3
    obtain ⟨p1, p2, p3⟩ := transport ha hb hW h₀ h3 h2 h1.1
    exact ⟨⟨p1, p2 h1.2.1, p3.trans_le h1.2.2⟩, by rw [distortion, distortion, p3]⟩
  obtain ⟨i, v⟩ := energy h₀
  have i' : IntegrableOn (fun z : ℍ => distortion (fderiv ℝ W₀ (nativeSL2 a z : ℍ))) (Area.region K) := (mr.integrable_comp_emb me).mpr i
  refine ⟨t.mono fun z h => h.1, Integrable.congr i' (t.mono fun z h => h.2), ?_⟩
  rw [← v, ← mr.integral_comp me]
  exact integral_congr_ae (t.mono fun z h => h.2.symm)

open ThetaChart.ProjectiveDeckCovariance in
/-- `oriented_energy` for a homeomorphism of the upper half-plane, with the coefficient and the distortion of main. -/
theorem oriented_lift {k : ℝ} (hk : ∀ W : ℂ → ℂ, (∀ z : Piece H.native, W (z.1 : ℂ) = ((H.nativeMap H' z).1 : ℂ)) →
      ∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict (Area.region H.native), DifferentiableAt ℝ W z ∧ 0 < realDet (fderiv ℝ W z) ∧
        ‖antiPart (fderiv ℝ W z) / linearPart (fderiv ℝ W z)‖ ≤ k)
    (ha : ∀ z, nativeSL2 a z ∈ Area.region H.native ↔ z ∈ Area.region K) (hb : ∀ z, nativeSL2 b z ∈ Area.region K' ↔ z ∈ Area.region H'.native) (U : ℍ ≃ₜ ℍ)
    (hU : ∀ z : Piece K, U z.1 = (orientedMap H H' ha hb z).1) :
    (∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict (Area.region K), DifferentiableAt ℝ (upperExpression U) z ∧
        0 < realDet (fderiv ℝ (upperExpression U) z) ∧ ‖coeff U z‖ ≤ k) ∧
      IntegrableOn (CalibrationSum.distortion (coeff U)) (Area.region K) ∧
      ∫ z : ℍ in Area.region K, CalibrationSum.distortion (coeff U) z = 1 / 4 * ∑ s, ∫ x in openSq, ω s x * (num H H' s x - 2 * H.J s x) := by
  have c (z : ℍ) : coeff U z = antiPart (fderiv ℝ (upperExpression U) z) / linearPart (fderiv ℝ (upperExpression U) z) := ite_eq_left z.im_pos
  have e : CalibrationSum.distortion (coeff U) = fun z : ℍ => distortion (fderiv ℝ (upperExpression U) z) := by
    funext z; rw [CalibrationSum.distortion, c, distortion]
  have h := oriented_energy hk ha hb (W := upperExpression U) fun z => by rw [upperExpression_apply, hU]
  refine ⟨h.1.mono fun z q => ⟨q.1, q.2.1, by rw [c]; exact q.2.2⟩, ?_⟩
  rw [e]; exact h.2

end HalfLengths

open HalfLengths ThetaChart.ProjectiveDeckCovariance in
/-- **The length map between two positively oriented labelled hexagons.** The constants `k < 1`, `C`, `C'` depend only on the two triples of
half-cuffs. For all positively oriented hexagons `K`, `K'` with these half-cuffs, one homeomorphism `L` has all conclusions: it is `nativeMap` between
two motions of `SL(2, ℝ)` that keep the labels, it keeps the sides and the seams, scales each cuff, is Lipschitz in both directions, and each homeomorphism
`U` of the upper half-plane that is equal to `L` on `K` has positive determinant and coefficient at most `k` almost everywhere, and the stated energy. -/
theorem exists_oriented_length_map (H H' : HalfLengths) : ∃ (k : ℝ) (C C' : ℝ≥0), 0 < k ∧ k < 1 ∧ ∀ K K' : RightAngledHexagon,
    (∀ i, K.length (cuffIndex i) = H.a i) → (∀ i, K'.length (cuffIndex i) = H'.a i) →
    0 < HyperbolicPolygons.FanCoverage.orientation K → 0 < HyperbolicPolygons.FanCoverage.orientation K' →
    ∃ (a b : SL(2, ℝ)) (ha : ∀ z, nativeSL2 a z ∈ Area.region H.native ↔ z ∈ Area.region K) (L : Piece K ≃ₜ Piece K'),
      (∀ m z, nativeSL2 a z ∈ H.native.side m ↔ z ∈ K.side m) ∧ (∀ m z, nativeSL2 b z ∈ K'.side m ↔ z ∈ H'.native.side m) ∧
      (∀ z, (L z).1 = nativeSL2 b (H.nativeMap H' ⟨nativeSL2 a z.1, (ha _).mpr z.2⟩).1) ∧
      (∀ m z, (L z).1 ∈ K'.side m ↔ z.1 ∈ K.side m) ∧ (∀ z, L z ∈ seamSet K' ↔ z ∈ seamSet K) ∧
      (∀ i z w, z.1 ∈ K.side (cuffIndex i) → w.1 ∈ K.side (cuffIndex i) →
        dist (L z) (L w) = K'.length (cuffIndex i) / K.length (cuffIndex i) * dist z w) ∧
      LipschitzWith C L ∧ LipschitzWith C' L.symm ∧
      ∀ U : ℍ ≃ₜ ℍ, (∀ z : Piece K, U z.1 = (L z).1) →
        (∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict (Area.region K), DifferentiableAt ℝ (upperExpression U) z ∧
          0 < realDet (fderiv ℝ (upperExpression U) z) ∧ ‖coeff U z‖ ≤ k) ∧
        IntegrableOn (CalibrationSum.distortion (coeff U)) (Area.region K) ∧
        ∫ z : ℍ in Area.region K, CalibrationSum.distortion (coeff U) z = 1 / 4 * ∑ s, ∫ x in openSq, ω s x * (num H H' s x - 2 * H.J s x) := by
  obtain ⟨k, k0, k1, hk⟩ := exists_coeff_bound (H := H) (H' := H')
  obtain ⟨C, hC⟩ := H.nativeMap_lipschitz H'
  obtain ⟨C', hC'⟩ := H'.nativeMap_lipschitz H
  refine ⟨k, C, C', k0, k1, fun K K' l l' o o' => ?_⟩
  obtain ⟨a, -, ha, sa⟩ := LengthMapOrientation.exists_native_transport K H.native (fun i => (l i).trans (H.native_length i).symm) (mul_pos o H.native_orientation)
  obtain ⟨b, -, hb, sb⟩ := LengthMapOrientation.exists_native_transport H'.native K' (fun i => (H'.native_length i).trans (l' i).symm) (mul_pos H'.native_orientation o')
  refine ⟨a, b, ha, orientedMap H H' ha hb, sa, sb, orientedMap_apply ha hb, orientedMap_side ha hb sa sb, fun z => ?_, fun i z w hz hw => ?_,
    orientedMap_lipschitz ha hb hC, orientedMap_symm_lipschitz ha hb hC', oriented_lift hk ha hb⟩
  · simp only [seamSet, seams, Set.mem_preimage, Set.mem_iUnion]; exact exists_congr fun i => orientedMap_side ha hb sa sb _ z
  · rw [l, l']; exact orientedMap_cuff ha hb sa i hz hw

end Bolza.PaperSkeleton.IntegratedChart.LengthMap

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.motion_deriv
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.conformal_change
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.nativeMap_symm
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.ae_interior
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.transport
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.oriented_energy
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.orientedMap_symm_lipschitz
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.oriented_lift
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.exists_oriented_length_map
