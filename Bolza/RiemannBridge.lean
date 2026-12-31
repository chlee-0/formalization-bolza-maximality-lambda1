/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import RiemannDynamics.QC.MRMT.Uniqueness
noncomputable section

namespace Bolza.RiemannBridge
open MeasureTheory
open scoped ENNReal

/-- Convert an existing measurable, uniformly small coefficient without changing it. -/
def ofBound (β : ℂ → ℂ) (hm : Measurable β) (k : ℝ) (hk : k < 1)
    (hb : ∀ z, ‖β z‖ ≤ k) : RiemannDynamics.BeltramiCoeff where
  μ := β
  measurable := hm
  bound := (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hb)).trans_lt
    (ENNReal.ofReal_lt_one.mpr hk)

theorem ofBound_apply (β : ℂ → ℂ) (hm : Measurable β) (k : ℝ) (hk : k < 1)
    (hb : ∀ z, ‖β z‖ ≤ k) : (ofBound β hm k hk hb).μ = β := rfl

/-- The existing normalized MRMT, expressed for the original coefficient function. -/
theorem exists_unique_normalized (β : ℂ → ℂ) (hm : Measurable β)
    (k : ℝ) (hk : k < 1) (hb : ∀ z, ‖β z‖ ≤ k) :
    ∃! f : ℂ → ℂ,
      (RiemannDynamics.OrientationPreservingHomeo f ∧
        RiemannDynamics.MemW12loc f ∧
        ∀ᵐ z, RiemannDynamics.dzbar f z = β z * RiemannDynamics.dz f z) ∧
      f 0 = 0 ∧ f 1 = 1 := by
  exact RiemannDynamics.mrmt_unique_normalized (ofBound β hm k hk hb)

/-- Changing only the a.e. representative of a coefficient preserves its normalized solution. -/
theorem normalized_eq_of_ae (β β' : ℂ → ℂ) (hm : Measurable β)
    (k : ℝ) (hk : k < 1) (hb : ∀ z, ‖β z‖ ≤ k)
    (hβ : β =ᵐ[volume] β') (f g : ℂ → ℂ)
    (hf : (RiemannDynamics.OrientationPreservingHomeo f ∧
      RiemannDynamics.MemW12loc f ∧
      ∀ᵐ z, RiemannDynamics.dzbar f z = β z * RiemannDynamics.dz f z) ∧
      f 0 = 0 ∧ f 1 = 1)
    (hg : (RiemannDynamics.OrientationPreservingHomeo g ∧
      RiemannDynamics.MemW12loc g ∧
      ∀ᵐ z, RiemannDynamics.dzbar g z = β' z * RiemannDynamics.dz g z) ∧
      g 0 = 0 ∧ g 1 = 1) : f = g := by
  apply (exists_unique_normalized β hm k hk hb).unique hf
  refine ⟨⟨hg.1.1, hg.1.2.1, ?_⟩, hg.2⟩
  filter_upwards [hβ, hg.1.2.2] with z hz heq
  rw [hz]
  exact heq

end Bolza.RiemannBridge

#print axioms Bolza.RiemannBridge.ofBound
#print axioms Bolza.RiemannBridge.exists_unique_normalized
#print axioms Bolza.RiemannBridge.normalized_eq_of_ae
