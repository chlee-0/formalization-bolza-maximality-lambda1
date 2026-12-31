/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceIsometryAction

/-! Push-forward test fields under a source diffeomorphism (H1 action, step 2).

`LocalMaximalitySourceIsometryAction.weak_transport` assumed `hpush`:
every test field X has a test field Y with `Y (φ p) = dφ_p (X p)`. Here it is a theorem.

* `derivEquiv`, `symm_invertible`: `dφ⁻¹_{φ p}` is a continuous linear equivalence with
  inverse `dφ_p` (from `inv_chain`, `fwd_chain`), so `dφ⁻¹` is invertible everywhere.
* `push φ X q = (dφ⁻¹_q).inverse (X (φ⁻¹ q))`; `push_eq`: it is Mathlib's
  `VectorField.mpullback P P φ.symm X`.
* `push_apply`: `push φ X (φ p) = dφ_p (X p)`.
* `push_regular`: C1 as a section of the tangent bundle (`ContMDiff.mpullback_vectorField`,
  φ⁻¹ smooth, 1 + 1 ≤ ∞). `push_compact`: compact support (image of the support under φ).
* `pushTest`, `push_tests`: the push-forward is a `ThinPartSourceTests.TestField`; so `hpush`
  holds for every smooth φ with smooth inverse.
* `weak_transport_iso`: `weak_transport` without the `hpush` hypothesis.

Not in this file: the Borel and energy parts of `IsWeakGradient` for `dφ⁻¹ V ∘ φ`, the induced linear
map on the source H1 with D0n/M0n invariance and the `Change` covector law, and the actual
generators (smoothness, μ-preservation, metric preservation). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceIsometryPush
open Topology Set MeasureTheory Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [RiemannianBundle (fun p : M => TangentSpace P p)]

section Push
variable (φ : M ≃ₜ M) (hφ : ContMDiff P P ∞ φ) (hφs : ContMDiff P P ∞ φ.symm)
include hφ hφs

/-- The derivative of φ⁻¹ at φ p as a continuous linear equivalence with inverse dφ_p. -/
def derivEquiv (p : M) : TangentSpace P (φ p) ≃L[ℝ] TangentSpace P p :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (mfderiv P P φ.symm (φ p)) (mfderiv P P φ p)
    (ContinuousLinearMap.ext (fun v => LocalMaximalitySourceIsometryAction.inv_chain φ hφ hφs p v))
    (ContinuousLinearMap.ext (fun w => LocalMaximalitySourceIsometryAction.fwd_chain φ hφ hφs p w))

theorem symm_invertible (q : M) : (mfderiv P P φ.symm q).IsInvertible := by
  obtain ⟨p, rfl⟩ := φ.surjective q
  exact ⟨derivEquiv φ hφ hφs p, rfl⟩

omit hφ hφs in
/-- Push-forward of a vector field by φ, as the Mathlib pullback by φ⁻¹. -/
def push (X : M → Plane) : M → Plane :=
  fun q => (mfderiv P P φ.symm q).inverse (X (φ.symm q))

omit hφ hφs in
theorem push_eq (X : M → Plane) :
    push φ X = VectorField.mpullback P P φ.symm (X : (x : M) → TangentSpace P x) := by
  rfl

theorem push_apply (X : M → Plane) (p : M) :
    push φ X (φ p) = mfderiv P P φ p (X p) := by
  unfold push
  exact (symm_invertible φ hφ hφs (φ p)).inverse_apply_eq.mpr
    ((congrArg X (φ.symm_apply_apply p)).trans (LocalMaximalitySourceIsometryAction.inv_chain φ hφ hφs p (X p)).symm)

theorem push_regular (X : M → Plane)
    (hX : ContMDiff P (P).tangent 1 (fun y => (⟨y, X y⟩ : TangentBundle P M))) :
    ContMDiff P (P).tangent 1 (fun y => (⟨y, push φ X y⟩ : TangentBundle P M)) := by
  have : IsManifold P 1 M := IsManifold.of_le (n := ω) (by simp)
  rw [push_eq]
  exact ContMDiff.mpullback_vectorField (m := 1) (n := ∞) hX hφs
    (symm_invertible φ hφ hφs) (by norm_cast)

omit hφ hφs in
theorem push_compact (X : M → Plane) (hX : HasCompactSupport X) :
    HasCompactSupport (push φ X) := by
  refine (hX.comp_homeomorph φ.symm).mono ?_
  intro q hq
  by_contra h0
  apply hq
  simp only [Function.mem_support, Function.comp_apply, not_not] at h0
  change (mfderiv P P φ.symm q).inverse (X (φ.symm q)) = 0
  rw [h0]
  exact ContinuousLinearMap.map_zero _

/-- The push-forward of a source test field is a source test field. -/
def pushTest (X : ThinPartSourceTests.TestField M) : ThinPartSourceTests.TestField M where
  field := push φ X.field
  regular := push_regular φ hφ hφs X.field X.regular
  compact := push_compact φ X.field X.compact

theorem push_tests : ∀ X : ThinPartSourceTests.TestField M,
    ∃ Y : ThinPartSourceTests.TestField M, ∀ p, Y.field (φ p) = mfderiv P P φ p (X.field p) :=
  fun X => ⟨pushTest φ hφ hφs X, push_apply φ hφ hφs X.field⟩

end Push

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M)
  (e : Ambient Γ ≃ₜ M) (ep : ∀ z,e (ambientProjection Γ z)=pr z)
  (sm : IsLocalDiffeomorph C P ω pr)
  (hg : ∀ (z : ℍ) (v w : TangentSpace C z),
    inner ℝ (mfderiv C P pr z v) (mfderiv C P pr z w) =
    upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e

include ep sm hg in
/-- Weak identities transport along a smooth measure-preserving source isometry with smooth
inverse; the push-forward of test fields is now constructed, not assumed. -/
theorem weak_transport_iso (φ : M ≃ₜ M) (hφ : ContMDiff P P ∞ φ) (hφs : ContMDiff P P ∞ φ.symm)
    (hmp : MeasurePreserving (φ : M → M) μ μ)
    (hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (φ p)) _ (mfderiv P P φ p v) (mfderiv P P φ p w) =
        @inner ℝ (TangentSpace P p) _ v w)
    (u u' : Lp ℝ 2 μ) (hu : (u' : M → ℝ) =ᵐ[μ] (u : M → ℝ) ∘ φ) (V : M → Plane)
    (hw : ThinPartSourceH1.WeakIdentity Γ h pr e u V) :
    ThinPartSourceH1.WeakIdentity Γ h pr e u'
      (fun p => mfderiv P P φ.symm (φ p) (V (φ p))) :=
  LocalMaximalitySourceIsometryAction.weak_transport Γ h pr e ep sm hg φ hφ hφs hmp hiso
    (push_tests φ hφ hφs) u u' hu V hw

end Bolza.LocalMaximalitySourceIsometryPush

run_cmd do
  for n in [``Bolza.LocalMaximalitySourceIsometryPush.symm_invertible,
      ``Bolza.LocalMaximalitySourceIsometryPush.push_apply,
      ``Bolza.LocalMaximalitySourceIsometryPush.push_regular,
      ``Bolza.LocalMaximalitySourceIsometryPush.push_compact,
      ``Bolza.LocalMaximalitySourceIsometryPush.push_tests,
      ``Bolza.LocalMaximalitySourceIsometryPush.weak_transport_iso] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.LocalMaximalitySourceIsometryPush.symm_invertible
#print axioms Bolza.LocalMaximalitySourceIsometryPush.push_apply
#print axioms Bolza.LocalMaximalitySourceIsometryPush.push_regular
#print axioms Bolza.LocalMaximalitySourceIsometryPush.push_compact
#print axioms Bolza.LocalMaximalitySourceIsometryPush.push_tests
#print axioms Bolza.LocalMaximalitySourceIsometryPush.weak_transport_iso
