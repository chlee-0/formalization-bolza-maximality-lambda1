/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceIBP
public import Bolza.LocalMaximalitySourceTestSeparation

/-! Weak transport of source tests and weak identities under a source diffeomorphism.

Context of `LocalMaximalitySourceIBP`: the actual source manifold M with metric volume μ,
the actual source divergence `ThinPartSourceTests.divergence` and `WeakIdentity`.
Let φ : M ≃ₜ M be smooth with smooth inverse and measure preserving for μ.

* `inv_chain`, `fwd_chain`: `dφ⁻¹_{φ p} (dφ_p v) = v` and `dφ_p (dφ⁻¹_{φ p} w) = w`.
* `divergence_transport`: if a test field Y satisfies `Y (φ p) = dφ_p (X p)` (Y is the
  push-forward of the test field X), then `div Y (φ p) = div X p` for μ-a.e. p. The proof
  is weak: smooth scalar Stokes (`smooth_ibp`) for f and for f ∘ φ⁻¹, the chain rule,
  the change of variables for φ, and test separation (`smooth_annihilator`). No
  coordinate formula for the divergence is differentiated.
* `weak_transport`: if, in addition, φ preserves the metric and every test X has such a
  push-forward Y, then a weak identity `WeakIdentity u V` gives
  `WeakIdentity (u ∘ φ) W` with `W p = dφ⁻¹_{φ p} (V (φ p))`; here u ∘ φ is the Lp
  composition `Lp.compMeasurePreserving`.

Open (next step): construct the push-forward test field (`VectorField.mpullback` by φ⁻¹,
its C1 regularity and compact support), the Borel and energy parts of `IsWeakGradient`,
the induced linear map on the source H1 with D0n/M0n invariance, and the actual
generators (smoothness, measure preservation for μ, metric preservation).
The Lp composition `Lp.compMeasurePreserving` supplies `u'` with `u' =ᵐ u ∘ φ`. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceIsometryAction
open Topology Set MeasureTheory Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [RiemannianBundle (fun p : M => TangentSpace P p)]


namespace Abstract
variable {N : Type*} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]

/-- Weak transport of a divergence-type function from test identities. -/
theorem divergence_abstract (ν : Measure N) (φ : N ≃ₜ N) (hmp : MeasurePreserving φ ν ν)
    (T : (N → ℝ) → Prop) (hT : ∀ f, T f → T (f ∘ φ.symm)) (hone : T (fun _ => 1))
    (dX dY : N → ℝ) (gX gY : (N → ℝ) → N → ℝ)
    (hX : ∀ f, T f → Integrable (fun p => f p * dX p) ν ∧
      (∫ p, f p * dX p ∂ν) = -∫ p, gX f p ∂ν)
    (hY : ∀ f, T f → Integrable (fun p => f p * dY p) ν ∧
      (∫ p, f p * dY p ∂ν) = -∫ p, gY f p ∂ν)
    (hpair : ∀ f, T f → ∀ p, gY (f ∘ φ.symm) (φ p) = gX f p)
    (hann : ∀ D : N → ℝ, Integrable D ν → (∀ f, T f → (∫ p, f p * D p ∂ν) = 0) →
      ∀ᵐ p ∂ν, D p = 0) :
    ∀ᵐ p ∂ν, dY (φ p) = dX p := by
  have hemb : MeasurableEmbedding φ := φ.measurableEmbedding
  have hYi : Integrable dY ν := by simpa using (hY _ hone).1
  have hXi : Integrable dX ν := by simpa using (hX _ hone).1
  have hYφ : Integrable (dY ∘ φ) ν := (hmp.integrable_comp_emb hemb).mpr hYi
  have hD : Integrable (fun p => dY (φ p) - dX p) ν := hYφ.sub hXi
  have hz : ∀ f, T f → (∫ p, f p * (dY (φ p) - dX p) ∂ν) = 0 := by
    intro f hf
    obtain ⟨iY, eY⟩ := hY (f ∘ φ.symm) (hT f hf)
    obtain ⟨iX, eX⟩ := hX f hf
    have k1 := hmp.integral_comp hemb (fun q => (f ∘ φ.symm) q * dY q)
    have k2 := hmp.integral_comp hemb (fun q => gY (f ∘ φ.symm) q)
    have hm1 : Integrable (fun p => (f ∘ φ.symm) (φ p) * dY (φ p)) ν :=
      (hmp.integrable_comp_emb hemb).mpr iY
    have hf1 : (fun p => f p * dY (φ p)) = (fun p => (f ∘ φ.symm) (φ p) * dY (φ p)) := by
      funext p; simp
    have hg2 : (fun p => gY (f ∘ φ.symm) (φ p)) = gX f := funext (hpair f hf)
    have hsplit : (fun p => f p * (dY (φ p) - dX p)) =
        fun p => f p * dY (φ p) - f p * dX p := by funext p; ring
    rw [hsplit, integral_sub (hf1 ▸ hm1) iX, hf1, k1, eY, ← k2, hg2, eX]
    ring
  filter_upwards [hann _ hD hz] with p hp
  linarith

/-- Weak identity transport from the divergence transport and the pairing identity. -/
theorem weak_abstract (ν : Measure N) (φ : N ≃ₜ N) (hmp : MeasurePreserving φ ν ν)
    (U' U : N → ℝ) (hU : U' =ᵐ[ν] U ∘ φ) (dX dY : N → ℝ)
    (hdiv : ∀ᵐ p ∂ν, dY (φ p) = dX p) (iX iY : N → ℝ) (hpair : ∀ p, iX p = iY (φ p))
    (i1 : Integrable (fun q => U q * dY q) ν) (i2 : Integrable iY ν)
    (hid : (∫ q, U q * dY q ∂ν) = -∫ q, iY q ∂ν) :
    Integrable (fun p => U' p * dX p) ν ∧ Integrable iX ν ∧
      (∫ p, U' p * dX p ∂ν) = -∫ p, iX p ∂ν := by
  have hemb : MeasurableEmbedding φ := φ.measurableEmbedding
  have e1 : (fun p => U' p * dX p) =ᵐ[ν] (fun p => U (φ p) * dY (φ p)) := by
    filter_upwards [hU, hdiv] with p hp hq
    rw [hp, ← hq]
    rfl
  have hiX : iX = fun p => iY (φ p) := funext hpair
  have i1' : Integrable (fun p => U (φ p) * dY (φ p)) ν :=
    (hmp.integrable_comp_emb hemb).mpr i1
  have i2' : Integrable (fun p => iY (φ p)) ν := (hmp.integrable_comp_emb hemb).mpr i2
  refine ⟨i1'.congr e1.symm, hiX ▸ i2', ?_⟩
  rw [integral_congr_ae e1, hiX, hmp.integral_comp hemb (fun q => U q * dY q),
    hmp.integral_comp hemb iY]
  exact hid

end Abstract

section Chain
variable (φ : M ≃ₜ M) (hφ : ContMDiff P P ∞ φ) (hφs : ContMDiff P P ∞ φ.symm)
include hφ hφs

theorem inv_chain (p : M) (v : TangentSpace P p) :
    mfderiv P P φ.symm (φ p) (mfderiv P P φ p v) = v := by
  have hc := mfderiv_comp_apply_of_eq p (hφs.mdifferentiable (by simp) (φ p))
    (hφ.mdifferentiable (by simp) p) rfl v
  have hid : (φ.symm ∘ φ) = id := funext φ.symm_apply_apply
  rw [hid, mfderiv_id] at hc
  exact hc.symm

theorem fwd_chain (p : M) (w : TangentSpace P (φ p)) :
    mfderiv P P φ p (mfderiv P P φ.symm (φ p) w) = w := by
  have hc := mfderiv_comp_apply_of_eq (φ p) (hφ.mdifferentiable (by simp) p)
    (hφs.mdifferentiable (by simp) (φ p)) (φ.symm_apply_apply p) w
  have hid : (φ ∘ φ.symm) = id := funext φ.apply_symm_apply
  rw [hid, mfderiv_id] at hc
  exact hc.symm

end Chain

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M)
  (e : Ambient Γ ≃ₜ M) (ep : ∀ z,e (ambientProjection Γ z)=pr z)
  (sm : IsLocalDiffeomorph C P ω pr)
  (hg : ∀ (z : ℍ) (v w : TangentSpace C z),
    inner ℝ (mfderiv C P pr z v) (mfderiv C P pr z w) =
    upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e

section Transport
variable (φ : M ≃ₜ M) (hφ : ContMDiff P P ∞ φ) (hφs : ContMDiff P P ∞ φ.symm)

include hφ hφs ep sm hg in
/-- Smooth pairing identity for a pushed test field. -/
theorem pairing_push (X Y : ThinPartSourceTests.TestField M)
    (hY : ∀ p, Y.field (φ p) = mfderiv P P φ p (X.field p))
    (f : M → ℝ) (hf : ContMDiff P IR ∞ f) (p : M) :
    @inner ℝ (TangentSpace P (φ p)) _ (ThinPartSourceSmooth.gradient Γ h e (f ∘ φ.symm) (φ p)) (Y.field (φ p)) =
      @inner ℝ (TangentSpace P p) _ (ThinPartSourceSmooth.gradient Γ h e f p) (X.field p) := by
  have hfs : ContMDiff P IR ∞ (f ∘ φ.symm) := hf.comp hφs
  rw [hY, ThinPartSourceSmooth.gradient_pair Γ h pr e ep sm hg (f ∘ φ.symm) hfs,
    ThinPartSourceSmooth.gradient_pair Γ h pr e ep sm hg f hf]
  have hc := mfderiv_comp_apply_of_eq p (hfs.mdifferentiable (by simp) (φ p))
    (hφ.mdifferentiable (by simp) p) rfl (X.field p)
  have hid : (f ∘ φ.symm) ∘ φ = f := funext fun q => by simp
  rw [hid] at hc
  rw [← hc]
  rfl

include hφ hφs ep sm hg in
/-- Weak divergence transport for a measure-preserving source diffeomorphism. -/
theorem divergence_transport (hmp : MeasurePreserving (φ : M → M) μ μ)
    (X Y : ThinPartSourceTests.TestField M)
    (hY : ∀ p, Y.field (φ p) = mfderiv P P φ p (X.field p)) :
    ∀ᵐ p ∂μ, ThinPartSourceTests.divergence Γ pr e Y.field (φ p) = ThinPartSourceTests.divergence Γ pr e X.field p := by
  refine Abstract.divergence_abstract μ φ hmp (fun f => ContMDiff P IR ∞ f) ?_ ?_
    (ThinPartSourceTests.divergence Γ pr e X.field) (ThinPartSourceTests.divergence Γ pr e Y.field)
    (fun f p => @inner ℝ (TangentSpace P p) _ (ThinPartSourceSmooth.gradient Γ h e f p) (X.field p))
    (fun f p => @inner ℝ (TangentSpace P p) _ (ThinPartSourceSmooth.gradient Γ h e f p) (Y.field p)) ?_ ?_ ?_ ?_
  · intro f hf
    exact ContMDiff.comp (I' := P) hf hφs
  · exact contMDiff_const
  · intro f hf
    have hi := LocalMaximalitySourceIBP.smooth_ibp Γ h pr e ep sm hg f hf X
    exact ⟨hi.1, hi.2.2⟩
  · intro f hf
    have hi := LocalMaximalitySourceIBP.smooth_ibp Γ h pr e ep sm hg f hf Y
    exact ⟨hi.1, hi.2.2⟩
  · intro f hf p
    exact pairing_push Γ h pr e ep sm hg φ hφ hφs X Y hY f hf p
  · intro D hD hz
    exact LocalMaximalitySourceTestSeparation.smooth_annihilator Γ h pr e ep sm hg D hD hz

include hφ hφs ep sm hg in
/-- Weak identities transport along a measure-preserving source isometry. -/
theorem weak_transport (hmp : MeasurePreserving (φ : M → M) μ μ)
    (hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (φ p)) _ (mfderiv P P φ p v) (mfderiv P P φ p w) =
        @inner ℝ (TangentSpace P p) _ v w)
    (hpush : ∀ X : ThinPartSourceTests.TestField M, ∃ Y : ThinPartSourceTests.TestField M,
      ∀ p, Y.field (φ p) = mfderiv P P φ p (X.field p))
    (u u' : Lp ℝ 2 μ) (hu : (u' : M → ℝ) =ᵐ[μ] (u : M → ℝ) ∘ φ) (V : M → Plane)
    (hw : ThinPartSourceH1.WeakIdentity Γ h pr e u V) :
    ThinPartSourceH1.WeakIdentity Γ h pr e u'
      (fun p => mfderiv P P φ.symm (φ p) (V (φ p))) := by
  intro X
  obtain ⟨Y, hY⟩ := hpush X
  have hpair : ∀ p, @inner ℝ (TangentSpace P p) _ (mfderiv P P φ.symm (φ p) (V (φ p))) (X.field p) =
      @inner ℝ (TangentSpace P (φ p)) _ (V (φ p)) (Y.field (φ p)) := by
    intro p
    rw [← hiso p, fwd_chain φ hφ hφs p, hY]
  exact Abstract.weak_abstract μ φ hmp
    u' u hu
    (ThinPartSourceTests.divergence Γ pr e X.field) (ThinPartSourceTests.divergence Γ pr e Y.field)
    (divergence_transport Γ h pr e ep sm hg φ hφ hφs hmp X Y hY)
    (fun p => @inner ℝ (TangentSpace P p) _ (mfderiv P P φ.symm (φ p) (V (φ p))) (X.field p))
    (fun q => @inner ℝ (TangentSpace P q) _ (V q) (Y.field q))
    hpair (hw Y).1 (hw Y).2.1 (hw Y).2.2

end Transport

#check @divergence_transport
#check @weak_transport
end Bolza.LocalMaximalitySourceIsometryAction

run_cmd do
  for n in [``Bolza.LocalMaximalitySourceIsometryAction.Abstract.divergence_abstract,
      ``Bolza.LocalMaximalitySourceIsometryAction.Abstract.weak_abstract,
      ``Bolza.LocalMaximalitySourceIsometryAction.inv_chain,
      ``Bolza.LocalMaximalitySourceIsometryAction.fwd_chain,
      ``Bolza.LocalMaximalitySourceIsometryAction.pairing_push,
      ``Bolza.LocalMaximalitySourceIsometryAction.divergence_transport,
      ``Bolza.LocalMaximalitySourceIsometryAction.weak_transport] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.LocalMaximalitySourceIsometryAction.Abstract.divergence_abstract
#print axioms Bolza.LocalMaximalitySourceIsometryAction.Abstract.weak_abstract
#print axioms Bolza.LocalMaximalitySourceIsometryAction.inv_chain
#print axioms Bolza.LocalMaximalitySourceIsometryAction.fwd_chain
#print axioms Bolza.LocalMaximalitySourceIsometryAction.pairing_push
#print axioms Bolza.LocalMaximalitySourceIsometryAction.divergence_transport
#print axioms Bolza.LocalMaximalitySourceIsometryAction.weak_transport
