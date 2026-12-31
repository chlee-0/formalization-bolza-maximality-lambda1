/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.MassCoefficient
@[expose] public section
noncomputable section
namespace Bolza.LocalMaximalityGraphMass
open MeasureTheory
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u,MemLp (e u) 2 vol)
  (c : X → ℝ) (K : ℝ) (hK : 0≤K) (hc : AEStronglyMeasurable c vol)
  (hb : ∀ᵐ p ∂vol,|c p|≤K)
  (hinc : ∀ u,Real.sqrt (MassWeak.mass vol e he u u)≤‖u‖)
def bounded : V →L[ℝ] V →L[ℝ] ℝ :=
  (MassCoefficient.form vol e he c K hc hb).mkContinuous₂ K (by
    intro u v
    change |MassCoefficient.form vol e he c K hc hb u v|≤K*‖u‖*‖v‖
    exact (MassCoefficient.form_domination vol e he c K hc hb hK u v).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hinc u) hK) (hinc v)
        (Real.sqrt_nonneg _) (mul_nonneg hK (norm_nonneg _))))
theorem bounded_apply (u v : V) :
    bounded vol e he c K hK hc hb hinc u v=∫ p,c p*e u p*e v p ∂vol :=
  MassCoefficient.form_apply vol e he c K hc hb u v
theorem bounded_norm_le : ‖bounded vol e he c K hK hc hb hinc‖≤K :=
  LinearMap.mkContinuous₂_norm_le _ hK _
theorem bounded_lower (a : ℝ) (ha : ∀ᵐ p ∂vol,a≤c p) (u : V) :
    a*MassWeak.mass vol e he u u≤bounded vol e he c K hK hc hb hinc u u := by
  rw [bounded_apply,MassWeak.mass_apply,← integral_const_mul]
  have hi := ((he u).integrable_mul (he u)).const_mul a
  apply integral_mono_ae hi (MassCoefficient.integrable_product vol e he c K hc hb u u)
  filter_upwards [ha] with p hp
  change a*(e u p*e u p)≤c p*e u p*e u p
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hp (mul_self_nonneg (e u p))
end Bolza.LocalMaximalityGraphMass
run_cmd do
  for n in [``Bolza.LocalMaximalityGraphMass.bounded,``Bolza.LocalMaximalityGraphMass.bounded_apply,
      ``Bolza.LocalMaximalityGraphMass.bounded_norm_le,``Bolza.LocalMaximalityGraphMass.bounded_lower] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
