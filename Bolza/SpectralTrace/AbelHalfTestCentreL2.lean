/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelHalfTestUpperL2

/-! Move the native triangular inverse to an arbitrary centre. -/

noncomputable section

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace Bolza.SpectralTrace.AbelHalfTestCentreL2

open AbelDistanceSupport (distanceProfile)
open AbelTriangularHalfTest (triangular)

/-- Move the centre by the actual volume-preserving hyperbolic action. -/
theorem memLp_at {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (z : ℍ) :
    MemLp (fun w : ℍ => distanceProfile (triangular c R) (dist z w)) 2 volume := by
  let g : SL(2,ℝ) := z.toSL2R
  have hg : g • UpperHalfPlane.I = z := UpperHalfPlane.toSL2R_smul_I z
  have hpres : MeasurePreserving (fun w : ℍ => g⁻¹ • w) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) volume
  have h := (AbelHalfTestUpperL2.memLp_at_I hc hR).comp_measurePreserving hpres
  refine MemLp.ae_eq (Filter.Eventually.of_forall fun w => ?_) h
  change distanceProfile (triangular c R) (dist (g⁻¹ • w) UpperHalfPlane.I) =
    distanceProfile (triangular c R) (dist z w)
  rw [← dist_smul g (g⁻¹ • w) UpperHalfPlane.I]
  rw [smul_inv_smul, hg, dist_comm w z]

/-- A measurable radial integrand has the same whole-plane integral at each centre. -/
theorem integral_at {k : ℝ → ℝ} (hk : Measurable k) (z : ℍ) :
    (∫ w : ℍ, k (dist z w)) = ∫ w : ℍ, k (dist w UpperHalfPlane.I) := by
  let g : SL(2,ℝ) := z.toSL2R
  have hg : g • UpperHalfPlane.I = z := UpperHalfPlane.toSL2R_smul_I z
  let e : ℍ → ℍ := fun w => g⁻¹ • w
  have hpres : MeasurePreserving e (volume : Measure ℍ) volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) volume
  let f : ℍ → ℝ := fun w => k (dist w UpperHalfPlane.I)
  have hf : Measurable f := hk.comp (measurable_id.dist measurable_const)
  have hm : AEStronglyMeasurable f (Measure.map e volume) := hf.aestronglyMeasurable
  have hi := integral_map hpres.measurable.aemeasurable hm
  rw [hpres.map_eq] at hi
  calc
    _ = ∫ w : ℍ, f (e w) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun w => by
        change k (dist z w) = k (dist (g⁻¹ • w) UpperHalfPlane.I)
        rw [← dist_smul g (g⁻¹ • w) UpperHalfPlane.I]
        rw [smul_inv_smul, hg, dist_comm w z]
    _ = _ := hi.symm

end Bolza.SpectralTrace.AbelHalfTestCentreL2

#print axioms Bolza.SpectralTrace.AbelHalfTestCentreL2.memLp_at
#print axioms Bolza.SpectralTrace.AbelHalfTestCentreL2.integral_at
