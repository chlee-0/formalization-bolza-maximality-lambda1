/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartConjugatedGeometry

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartConjugatedTests
open Topology Set MeasureTheory Filter Bundle
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartConjugatedAction
open ThinPartUniformizingAction ThinPartConjugatedGeometry
local notation "C" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (p : SL(2,ℝ))
local notation "Γp" => conjugated Γ (nativeSL2 p)
local notation "F" => quotientHomeomorph Γ (nativeSL2 p)
local notation "hp" => localDisjoint Γ (nativeSL2 p)

/-- The actual analytic quotient homeomorphism is manifold differentiable in both directions. -/
theorem differentiable (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    (F).toOpenPartialHomeomorph.MDifferentiable P P := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  exact ⟨fun q _ => ((forward_analytic Γ p h ha).mdifferentiable (by simp) q).mdifferentiableWithinAt,
    fun q _ => ((backward_analytic Γ p h ha).mdifferentiable (by simp) q).mdifferentiableWithinAt⟩

theorem tangent_bijective (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (q : Ambient Γp) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    Function.Bijective (mfderiv P P F q) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  exact (differentiable Γ p h ha).mfderiv_bijective (Set.mem_univ q)

theorem tangent_isInvertible (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (q : Ambient Γp) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    (mfderiv P P F q).IsInvertible := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  let L := mfderiv P P F q
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap (tangent_bijective Γ p h ha q)).toContinuousLinearEquiv,rfl⟩

/-- The literal library tangent pullback under the actual quotient conjugation. -/
def pullback (h : LocalDisjoint Γ) (X : Ambient Γ → Plane) (q : Ambient Γp) : Plane := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  exact VectorField.mpullback P P F X q

theorem pullback_forward (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (X : Ambient Γ → Plane) (q : Ambient Γp) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    mfderiv P P F q (pullback Γ p h X q) = X (F q) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  exact (tangent_isInvertible Γ p h ha q).self_apply_inverse _

theorem pullback_C1 (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
    ContMDiff P (P).tangent 1 (fun q => (⟨q,pullback Γ p h X q⟩ : TangentBundle P (Ambient Γp))) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  intro hX
  exact hX.mpullback_vectorField (forward_analytic Γ p h ha) (tangent_isInvertible Γ p h ha) (by simp)

/-- Pullback has no spurious zero from a noninvertible differential fallback. -/
theorem pullback_zero_iff (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (X : Ambient Γ → Plane) (q : Ambient Γp) : pullback Γ p h X q = 0 ↔ X (F q) = 0 := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  constructor
  · intro hz
    have hh := pullback_forward Γ p h ha X q
    rw [hz,map_zero] at hh
    exact hh.symm
  · intro hz
    change (mfderiv P P F q).inverse (X (F q)) = 0
    rw [hz,map_zero]

/-- Actual compact support is transported through the genuine homeomorphism. -/
theorem pullback_support (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) :
    tsupport (pullback Γ p h X) ⊆ F ⁻¹' tsupport X := by
  apply closure_minimal
  · intro q hq
    apply subset_closure
    exact fun hz => hq ((pullback_zero_iff Γ p h ha X q).mpr hz)
  · exact (isClosed_tsupport X).preimage (F).continuous

theorem pullback_compact (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (X : Ambient Γ → Plane) (hc : HasCompactSupport X) : HasCompactSupport (pullback Γ p h X) := by
  have hK : IsCompact ((F).symm '' tsupport X) := hc.isCompact.image (F).symm.continuous
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  intro q hq
  exact ⟨F q,pullback_support Γ p h ha X hq,(F).symm_apply_apply q⟩

def pullbackTest (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    ThinPartAmbientWeakTests.TestField Γp (hp h) (analyticAction Γ p ha) where
  field := pullback Γ p h X.field
  regular := pullback_C1 Γ p h ha X.field X.regular
  compact := pullback_compact Γ p h ha X.field X.compact

/-- The actual scale-one Fermi expression of the native matrix coordinate change. -/
def coordinateChange (p : SL(2,ℝ)) : Plane ≃ₜ Plane :=
  ((homeomorph 1 one_ne_zero).trans (nativeSL2 p).toHomeomorph).trans (homeomorph 1 one_ne_zero).symm

theorem coordinateChange_analytic (p : SL(2,ℝ)) : ContDiff ℝ ω (coordinateChange p) :=
  contMDiff_iff_contDiff.mp ((ThinPartFermiCovering.inverse_analytic 1).comp
    ((nativeSL2_analytic p).comp (ThinPartFermiCovering.lift_analytic 1)))

theorem coordinateChange_inverse (p : SL(2,ℝ)) : (coordinateChange p).symm = coordinateChange p⁻¹ := by
  apply Homeomorph.ext
  intro u
  change inverse 1 ((nativeSL2 p).symm (lift 1 u)) = inverse 1 (nativeSL2 p⁻¹ (lift 1 u))
  rw [map_inv]
  rfl

/-- The actual planar coordinate change preserves the checked positive Gram-density measure. -/
theorem coordinateChange_measurePreserving (p : SL(2,ℝ)) :
    MeasurePreserving (coordinateChange p)
      (ThinPartWeightedDivergence.weightedArea (fun u => Real.cosh u.1))
      (ThinPartWeightedDivergence.weightedArea (fun u => Real.cosh u.1)) := by
  have hl : MeasurePreserving (lift 1) ThinPartAmbientVolume.coordinateVolume (volume : Measure ℍ) := by
    rw [ThinPartAmbientVolume.coordinateVolume_eq]
    exact ThinPartFermiVolume.lift_measurePreserving 1 zero_lt_one
  have hi : MeasurePreserving (inverse 1) (volume : Measure ℍ) ThinPartAmbientVolume.coordinateVolume := by
    refine ⟨(homeomorph 1 one_ne_zero).symm.continuous.measurable,?_⟩
    have him : Measurable (inverse 1) := (homeomorph 1 one_ne_zero).symm.continuous.measurable
    rw [← hl.map_eq,Measure.map_map him hl.measurable]
    have he : inverse 1 ∘ lift 1 = id := funext (inverse_left 1 one_ne_zero)
    rw [he,Measure.map_id]
  have hh := hi.comp ((native_measurePreserving p).comp hl)
  have hm : ThinPartAmbientVolume.coordinateVolume =
      ThinPartWeightedDivergence.weightedArea (fun u => Real.cosh u.1) := by
    rw [ThinPartAmbientVolume.coordinateVolume_eq,← ThinPartWeightedDivergence.fermi_area 1]
    congr 1
    funext u
    rw [one_mul]
  rw [hm] at hh
  exact hh

/-- The actual global planar and quotient coordinate changes intertwine. -/
theorem projection_coordinate (u : Plane) :
    ThinPartAmbientDivergence.projection Γ (coordinateChange p u) =
      F (ThinPartAmbientDivergence.projection Γp u) := by
  change ambientProjection Γ (lift 1 (inverse 1 (nativeSL2 p (lift 1 u)))) = _
  rw [inverse_right 1 one_ne_zero]
  rfl

theorem projection_coordinate_tangent (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (u v : Plane) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    mfderiv P P (ThinPartAmbientDivergence.projection Γ) (coordinateChange p u)
      (fderiv ℝ (coordinateChange p) u v) =
      mfderiv P P F (ThinPartAmbientDivergence.projection Γp u)
        (mfderiv P P (ThinPartAmbientDivergence.projection Γp) u v) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  have he : ThinPartAmbientDivergence.projection Γ ∘ coordinateChange p =
      F ∘ ThinPartAmbientDivergence.projection Γp := funext (projection_coordinate Γ p)
  have hd := congrArg (fun f : Plane → Ambient Γ => mfderiv P P f u v) he
  rw [mfderiv_comp u ((ThinPartAmbientDivergence.projection_analytic Γ h ha).mdifferentiable (by simp) _)
      ((coordinateChange_analytic p).contMDiff.mdifferentiable (by simp) u),
    mfderiv_comp u ((forward_analytic Γ p h ha).mdifferentiable (by simp) _)
      ((ThinPartAmbientDivergence.projection_analytic Γp (hp h) (analyticAction Γ p ha)).mdifferentiable (by simp) u),
    mfderiv_eq_fderiv] at hd
  exact hd

/-- The literal pulled-back planar tests satisfy the actual forward tangent law. -/
theorem testField_coordinate (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (X : Ambient Γ → Plane) (u : Plane) :
    fderiv ℝ (coordinateChange p) u
      (ThinPartAmbientDivergence.testField Γp (hp h) (pullback Γ p h X) u) =
      ThinPartAmbientDivergence.testField Γ h X (coordinateChange p u) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  apply (ThinPartAmbientDivergence.projection_tangent_bijective Γ h ha (coordinateChange p u)).injective
  rw [projection_coordinate_tangent Γ p h ha,
    ThinPartAmbientDivergence.testField_forward Γp (hp h) (analyticAction Γ p ha),pullback_forward Γ p h ha,
    ThinPartAmbientDivergence.testField_forward Γ h ha,projection_coordinate Γ p]

/-- Intrinsic ambient divergence covaries pointwise under the actual quotient tangent pullback. -/
theorem divergence_pullback (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
    ∀ q, ThinPartAmbientDivergence.divergence Γp (hp h) (pullback Γ p h X) q =
      ThinPartAmbientDivergence.divergence Γ h X (F q) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  intro hX
  have hY := pullback_C1 Γ p h ha X hX
  have hh (u : Plane) :
      ThinPartAmbientDivergence.divergence Γp (hp h) (pullback Γ p h X)
        (ThinPartAmbientDivergence.projection Γp u) =
      ThinPartAmbientDivergence.divergence Γ h X (F (ThinPartAmbientDivergence.projection Γp u)) := by
    rw [ThinPartAmbientDivergence.divergence_projection Γp (hp h) (analyticAction Γ p ha) _ hY,
      ← projection_coordinate Γ p,ThinPartAmbientDivergence.divergence_projection Γ h ha _ hX]
    apply ThinPartWeightedDivergence.weighted_covariance _ _ (by fun_prop) (by fun_prop)
      (fun u => Real.cosh_pos _) (fun u => Real.cosh_pos _) (coordinateChange p)
      ((coordinateChange_analytic p).of_le (by simp)) ?_ (coordinateChange_measurePreserving p)
      _ _ (ThinPartAmbientDivergence.testField_C1 Γ h ha X hX)
      (ThinPartAmbientDivergence.testField_C1 Γp (hp h) (analyticAction Γ p ha) _ hY)
      (testField_coordinate Γ p h ha X) u
    rw [coordinateChange_inverse]
    exact (coordinateChange_analytic p⁻¹).of_le (by simp)
  intro q
  induction q using Quotient.inductionOn with | h z =>
    change ThinPartAmbientDivergence.divergence Γp (hp h) (pullback Γ p h X) (ambientProjection Γp z) =
      ThinPartAmbientDivergence.divergence Γ h X (F (ambientProjection Γp z))
    have ht := hh (inverse 1 z)
    simpa only [ThinPartAmbientDivergence.projection,inverse_right 1 one_ne_zero] using ht

/-- The inverse actual quotient differential is invertible too. -/
theorem inverse_isInvertible (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (q : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    (mfderiv P P (F).symm q).IsInvertible := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  let L := mfderiv P P (F).symm q
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ((differentiable Γ p h ha).symm.mfderiv_bijective (Set.mem_univ q))).toContinuousLinearEquiv,rfl⟩

/-- The two genuine inverse derivatives compose to the identity on every original tangent. -/
theorem forward_inverse_tangent (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (q : Ambient Γ) (v : Plane) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    mfderiv P P F ((F).symm q) (mfderiv P P (F).symm q v) = v := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  have he : F ∘ (F).symm = id := funext (F).apply_symm_apply
  have ht := mfderiv_comp_apply_of_eq q
    ((forward_analytic Γ p h ha).mdifferentiable (by simp) _)
    ((backward_analytic Γ p h ha).mdifferentiable (by simp) q) rfl v
  rw [he,mfderiv_id] at ht
  exact ht.symm

/-- Actual inverse differential formula for the pullback, valid even for merely measurable fields. -/
theorem pullback_inverse_formula (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (X : Ambient Γ → Plane) (q : Ambient Γp) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    pullback Γ p h X q = mfderiv P P (F).symm (F q) (X (F q)) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  apply (tangent_isInvertible Γ p h ha q).injective
  rw [pullback_forward Γ p h ha]
  have hh := forward_inverse_tangent Γ p h ha (F q) (X (F q))
  have he : (F).symm (F q) = q := (F).symm_apply_apply q
  rw [he] at hh
  exact hh.symm

def pushforward (h : LocalDisjoint Γ) (Y : Ambient Γp → Plane) (q : Ambient Γ) : Plane := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  exact VectorField.mpullback P P (F).symm Y q

theorem pushforward_inverse (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (Y : Ambient Γp → Plane) (q : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    mfderiv P P (F).symm q (pushforward Γ p h Y q) = Y ((F).symm q) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  exact (inverse_isInvertible Γ p h ha q).self_apply_inverse _

theorem pullback_pushforward (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (Y : Ambient Γp → Plane) : pullback Γ p h (pushforward Γ p h Y) = Y := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  funext q
  rw [pullback_inverse_formula Γ p h ha,pushforward_inverse Γ p h ha,Homeomorph.symm_apply_apply]

theorem pushforward_pullback (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (X : Ambient Γ → Plane) : pushforward Γ p h (pullback Γ p h X) = X := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  funext q
  apply (inverse_isInvertible Γ p h ha q).injective
  rw [pushforward_inverse Γ p h ha,pullback_inverse_formula Γ p h ha,Homeomorph.apply_symm_apply]

theorem pushforward_C1 (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (Y : Ambient Γp → Plane) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    ContMDiff P (P).tangent 1 (fun q => (⟨q,Y q⟩ : TangentBundle P (Ambient Γp))) →
    ContMDiff P (P).tangent 1 (fun q => (⟨q,pushforward Γ p h Y q⟩ : TangentBundle P (Ambient Γ))) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  intro hY
  exact hY.mpullback_vectorField (backward_analytic Γ p h ha) (inverse_isInvertible Γ p h ha) (by simp)

theorem pushforward_compact (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (Y : Ambient Γp → Plane) (hc : HasCompactSupport Y) : HasCompactSupport (pushforward Γ p h Y) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  have hs : tsupport (pushforward Γ p h Y) ⊆ (F).symm ⁻¹' tsupport Y := by
    apply closure_minimal
    · intro q hq
      apply subset_closure
      intro hz
      apply hq
      change (mfderiv P P (F).symm q).inverse (Y ((F).symm q)) = 0
      rw [hz,map_zero]
    · exact (isClosed_tsupport Y).preimage (F).symm.continuous
  have hK : IsCompact (F '' tsupport Y) := hc.isCompact.image (F).continuous
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  intro q hq
  exact ⟨(F).symm q,hs hq,(F).apply_symm_apply q⟩

def pushforwardTest (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (Y : ThinPartAmbientWeakTests.TestField Γp (hp h) (analyticAction Γ p ha)) :
    ThinPartAmbientWeakTests.TestField Γ h ha where
  field := pushforward Γ p h Y.field
  regular := pushforward_C1 Γ p h ha Y.field Y.regular
  compact := pushforward_compact Γ p h ha Y.field Y.compact

/-- Both compact-test spaces are genuinely identified at the level of their actual fields. -/
theorem tests_surjective (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (Y : ThinPartAmbientWeakTests.TestField Γp (hp h) (analyticAction Γ p ha)) :
    (pullbackTest Γ p h ha (pushforwardTest Γ p h ha Y)).field = Y.field :=
  pullback_pushforward Γ p h ha Y.field

/-- The reverse intrinsic divergence law follows from the derived actual test identification. -/
theorem divergence_pushforward (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (Y : ThinPartAmbientWeakTests.TestField Γp (hp h) (analyticAction Γ p ha)) (q : Ambient Γp) :
    ThinPartAmbientDivergence.divergence Γ h (pushforwardTest Γ p h ha Y).field (F q) =
      ThinPartAmbientDivergence.divergence Γp (hp h) Y.field q := by
  have hh := divergence_pullback Γ p h ha _ (pushforwardTest Γ p h ha Y).regular q
  rw [show (pushforwardTest Γ p h ha Y).field = pushforward Γ p h Y.field from rfl,
    pullback_pushforward Γ p h ha] at hh
  exact hh.symm

open scoped Bundle in
/-- Full installed inner pairing transport for arbitrary actual tangent fields. -/
theorem pullback_inner (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (X V : Ambient Γ → Plane) (q : Ambient Γp) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
    @inner ℝ (TangentSpace P q) _ (pullback Γ p h X q) (pullback Γ p h V q) =
      @inner ℝ (TangentSpace P (F q)) _ (X (F q)) (V (F q)) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
  have hh := forward_inner Γ p h ha q (pullback Γ p h X q) (pullback Γ p h V q)
  rw [pullback_forward Γ p h ha,pullback_forward Γ p h ha] at hh
  exact hh.symm

/-- Actual tangent-bundle Borel fields pull back measurably through the smooth inverse tangent map. -/
theorem pullback_measurable (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (V : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun q => (⟨q,V q⟩ : TangentBundle P (Ambient Γ))) →
    @Measurable (Ambient Γp) (TangentBundle P (Ambient Γp)) inferInstance (borel _)
      (fun q => (⟨q,pullback Γ p h V q⟩ : TangentBundle P (Ambient Γp))) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : MeasurableSpace (TangentBundle P (Ambient Γ)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γ)) := ⟨rfl⟩
  letI : MeasurableSpace (TangentBundle P (Ambient Γp)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γp)) := ⟨rfl⟩
  intro hV
  have hm := ((backward_analytic Γ p h ha).continuous_tangentMap (by simp)).measurable.comp
    (hV.comp (F).continuous.measurable)
  have he : (fun q => (⟨q,pullback Γ p h V q⟩ : TangentBundle P (Ambient Γp))) =
      fun q => tangentMap P P (F).symm (⟨F q,V (F q)⟩ : TangentBundle P (Ambient Γ)) := by
    funext q
    change (⟨q,pullback Γ p h V q⟩ : TangentBundle P (Ambient Γp)) =
      ⟨(F).symm (F q),mfderiv P P (F).symm (F q) (V (F q))⟩
    rw [Homeomorph.symm_apply_apply,pullback_inverse_formula Γ p h ha]
    rfl
  rw [he]
  exact hm

open scoped Bundle in
/-- Actual installed gradient norms pull back pointwise without continuity assumptions on the field. -/
theorem pullback_norm (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (V : Ambient Γ → Plane) (q : Ambient Γp) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
    @norm (TangentSpace P q) _ (pullback Γ p h V q) = @norm (TangentSpace P (F q)) _ (V (F q)) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
  have hh := forward_norm Γ p h ha q (pullback Γ p h V q)
  rw [pullback_forward Γ p h ha] at hh
  exact hh.symm

open scoped Bundle in
/-- Exact full energy and its integrability transport for every actual square-integrable tangent field. -/
theorem pullback_energy (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (V : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
    Integrable (fun q => @norm (TangentSpace P q) _ (V q)^2) (ThinPartAmbientVolume.metricVolume Γ h) →
    Integrable (fun q => @norm (TangentSpace P q) _ (pullback Γ p h V q)^2) (ThinPartAmbientVolume.metricVolume Γp (hp h)) ∧
    (∫ q, @norm (TangentSpace P q) _ (pullback Γ p h V q)^2 ∂ThinPartAmbientVolume.metricVolume Γp (hp h)) =
      ∫ q, @norm (TangentSpace P q) _ (V q)^2 ∂ThinPartAmbientVolume.metricVolume Γ h := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
  intro hE
  have he : (fun q => @norm (TangentSpace P q) _ (pullback Γ p h V q)^2) =
      fun q => @norm (TangentSpace P (F q)) _ (V (F q))^2 := by
    funext q
    rw [pullback_norm Γ p h ha]
  rw [he]
  exact ⟨(forward_integrable_iff Γ p h ha _ hE.aestronglyMeasurable).mpr hE,
    forward_integral Γ p h ha _ hE.aestronglyMeasurable⟩

/-- The actual scalar L2 pullback, using the checked full-volume law. -/
def scalarPull (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (u : ThinPartAmbientWeakGraph.Scalar Γ h) : ThinPartAmbientWeakGraph.Scalar Γp (hp h) :=
  ((forward_memLp_iff Γ p h ha (u : Ambient Γ → ℝ) 2 (Lp.aestronglyMeasurable u)).mpr (Lp.memLp u)).toLp
    (fun q => u (F q))

theorem scalarPull_ae (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (u : ThinPartAmbientWeakGraph.Scalar Γ h) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γp (hp h), scalarPull Γ p h ha u q = u (F q) :=
  ((forward_memLp_iff Γ p h ha (u : Ambient Γ → ℝ) 2 (Lp.aestronglyMeasurable u)).mpr (Lp.memLp u)).coeFn_toLp

/-- The actual intrinsic scalar weak domain pulls back into the complete weak domain.
All compact tests and both weak integrability terms are derived, not assumed as a transfer predicate. -/
theorem valueDomain_pull (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (A : ThinPartAmbientL2.Cover Γ h) (B : ThinPartAmbientL2.Cover Γp (hp h))
    (u : ThinPartAmbientWeakGraph.Scalar Γ h) (hu : u ∈ ThinPartAmbientWeakGraph.valueDomain A ha) :
    scalarPull Γ p h ha u ∈ ThinPartAmbientWeakGraph.valueDomain B (analyticAction Γ p ha) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
  obtain ⟨V,hV,hE,hw⟩ := (ThinPartAmbientWeakGraph.valueDomain_iff_manifold A ha u).mp hu
  apply (ThinPartAmbientWeakGraph.valueDomain_iff_manifold B (analyticAction Γ p ha) _).mpr
  refine ⟨pullback Γ p h V,pullback_measurable Γ p h ha V hV,(pullback_energy Γ p h ha V hE).1,?_⟩
  intro Y
  let X := pushforwardTest Γ p h ha Y
  have hI := (hw X).1
  have hJ := (hw X).2.1
  have hev : (fun q => scalarPull Γ p h ha u q*ThinPartAmbientDivergence.divergence Γp (hp h) Y.field q) =ᵐ[
      ThinPartAmbientVolume.metricVolume Γp (hp h)]
      (fun q => u (F q)*ThinPartAmbientDivergence.divergence Γ h X.field (F q)) := by
    filter_upwards [scalarPull_ae Γ p h ha u] with q hq
    rw [hq,← divergence_pushforward Γ p h ha Y q]
  have hei : (fun q => @inner ℝ (TangentSpace P q) _ (pullback Γ p h V q) (Y.field q)) =
      (fun q => @inner ℝ (TangentSpace P (F q)) _ (V (F q)) (X.field (F q))) := by
    funext q
    have hYq := congrFun (tests_surjective Γ p h ha Y) q
    change pullback Γ p h X.field q = Y.field q at hYq
    calc
      _ = @inner ℝ (TangentSpace P q) _ (pullback Γ p h V q) (pullback Γ p h X.field q) := by rw [hYq]
      _ = _ := pullback_inner Γ p h ha V X.field q
  refine ⟨((forward_integrable_iff Γ p h ha _ hI.aestronglyMeasurable).mpr hI).congr hev.symm,?_,?_⟩
  · rw [hei]
    exact (forward_integrable_iff Γ p h ha _ hJ.aestronglyMeasurable).mpr hJ
  · calc
      _ = ∫ q, u (F q)*ThinPartAmbientDivergence.divergence Γ h X.field (F q)
          ∂ThinPartAmbientVolume.metricVolume Γp (hp h) := integral_congr_ae hev
      _ = ∫ q, u q*ThinPartAmbientDivergence.divergence Γ h X.field q
          ∂ThinPartAmbientVolume.metricVolume Γ h := forward_integral Γ p h ha _ hI.aestronglyMeasurable
      _ = -(∫ q, @inner ℝ (TangentSpace P q) _ (V q) (X.field q)
          ∂ThinPartAmbientVolume.metricVolume Γ h) := (hw X).2.2
      _ = -(∫ q, @inner ℝ (TangentSpace P (F q)) _ (V (F q)) (X.field (F q))
          ∂ThinPartAmbientVolume.metricVolume Γp (hp h)) :=
        congrArg Neg.neg (forward_integral Γ p h ha _ hJ.aestronglyMeasurable).symm
      _ = _ := by rw [hei]

/-- A genuine compact cyclic test remains a unit test after a literal nondiagonal conjugation. -/
theorem genuine_unit_test :
    let Γ := periodGroup 1
    let p := ThinPartHyperbolicNormalForm.genuineMatrix
    let h := cyclic_localDisjoint 1
    let ha := cyclic_analytic 1
    let Δ := conjugated Γ (nativeSL2 p)
    let X := ThinPartAmbientWeakTests.cyclicTest 1
    let q := (quotientHomeomorph Γ (nativeSL2 p)).symm
      ((cyclicHomeomorph 1) (ThinPartFermiTangent.parameter 1 (0,0)))
    ThinPartAmbientWeakTests.normLoad Δ (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
      (pullbackTest Γ p h ha X) q^2 = 1 := by
  dsimp only
  have hn := pullback_norm (periodGroup 1) ThinPartHyperbolicNormalForm.genuineMatrix
    (cyclic_localDisjoint 1) (cyclic_analytic 1) (ThinPartAmbientWeakTests.cyclicTest 1).field
    ((quotientHomeomorph (periodGroup 1) (nativeSL2 ThinPartHyperbolicNormalForm.genuineMatrix)).symm
      ((cyclicHomeomorph 1) (ThinPartFermiTangent.parameter 1 (0,0))))
  have hF := (quotientHomeomorph (periodGroup 1) (nativeSL2 ThinPartHyperbolicNormalForm.genuineMatrix)).apply_symm_apply
    ((cyclicHomeomorph 1) (ThinPartFermiTangent.parameter 1 (0,0)))
  rw [hF] at hn
  exact (congrArg (fun r : ℝ => r^2) hn).trans (ThinPartAmbientWeakTests.genuine_unit_test 1)

end Bolza.ThinPartConjugatedTests
