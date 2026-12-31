/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.EigenTransportCoordinates
import Bolza.ThinPartFermiVolume

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenTransportArea

open MeasureTheory Set Topology
open scoped ENNReal UpperHalfPlane
open EigenRegularityCoordinates EigenTransportCoordinates

/-- Ordinary upper-half-plane coordinates with their hyperbolic area density. -/
def planeArea : Measure Plane :=
  (volume.restrict upper).withDensity (fun p => ENNReal.ofReal (1 / height p ^ 2))

private theorem planePoint_flat :
    MeasurePreserving planePoint ((volume : Measure ℂ).comap UpperHalfPlane.coe)
      (volume.restrict upper) := by
  have hc : MeasurePreserving UpperHalfPlane.coe
      ((volume : Measure ℂ).comap UpperHalfPlane.coe)
      ((volume : Measure ℂ).restrict UpperHalfPlane.upperHalfPlaneSet) :=
    ⟨UpperHalfPlane.measurable_coe, by
      rw [UpperHalfPlane.measurableEmbedding_coe.map_comap, UpperHalfPlane.range_coe]⟩
  have hpre : coordinates ⁻¹' upper = UpperHalfPlane.upperHalfPlaneSet := by
    ext w
    simp [upper, height, UpperHalfPlane.upperHalfPlaneSet]
  have h := coordinates.measurePreserving.restrict_preimage upper_open.measurableSet
  rw [hpre] at h
  exact h.comp hc

/-- Push the actual library volume to the exact coordinate area measure. -/
theorem planePoint_measurePreserving :
    MeasurePreserving planePoint (volume : Measure ℍ) planeArea := by
  let D : Plane → ℝ≥0∞ := fun p => ENNReal.ofReal (1 / height p ^ 2)
  have hD : Measurable D :=
    ENNReal.measurable_ofReal.comp (measurable_const.div (height_smooth.continuous.measurable.pow_const 2))
  have hDc : D ∘ planePoint = ThinPartFermi.volumeDensity := by
    funext z
    rw [ThinPartFermiVolume.density_eq_ofReal]
    simp [D, planePoint, height]
  refine ⟨planePoint_flat.measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [planePoint_openEmbedding.measurableEmbedding.lintegral_map, ThinPartFermi.library_volume]
  rw [← hDc]
  have hleft := lintegral_withDensity_eq_lintegral_mul
    ((volume : Measure ℂ).comap UpperHalfPlane.coe) (hD.comp planePoint_flat.measurable)
    (hf.comp planePoint_flat.measurable)
  have hright := lintegral_withDensity_eq_lintegral_mul (volume.restrict upper) hD hf
  exact hleft.trans ((planePoint_flat.lintegral_comp (hD.mul hf)).trans hright.symm)

/-- On a compact subset of the upper half-plane, coordinate height gives a
finite constant comparing restricted Lebesgue measure with hyperbolic area. -/
theorem restrict_volume_le {s K : Set Plane} (hs : MeasurableSet s) (hsK : s ⊆ K)
    (hK : IsCompact K) (hne : K.Nonempty) (hu : K ⊆ upper) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ volume.restrict s ≤ c • planeArea.restrict s := by
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne height_smooth.continuous.continuousOn
  let c := ENNReal.ofReal (1 / height p ^ 2)
  have hpos : 0 < height p := hu hp
  have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hdom : c • volume.restrict s ≤ planeArea.restrict s := by
    rw [planeArea, restrict_withDensity hs, Measure.restrict_restrict hs,
      inter_eq_left.mpr (hsK.trans hu), ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hs] with q hq
    exact ENNReal.ofReal_le_ofReal
      (one_div_le_one_div_of_le (sq_pos_of_pos (show 0 < height q from hu (hsK hq)))
        (pow_le_pow_left₀ (show 0 ≤ height q from (show 0 < height q from hu (hsK hq)).le)
          (hmax (hsK hq)) 2))
  refine ⟨c⁻¹, ENNReal.inv_ne_top.mpr hc, Measure.le_iff.mpr ?_⟩
  intro t ht
  have h := Measure.le_iff.mp hdom t ht
  rw [Measure.smul_apply, smul_eq_mul] at h ⊢
  have hinv : 0 ≤ c⁻¹ := bot_le
  calc
    (volume.restrict s) t = (c⁻¹ * c) * (volume.restrict s) t := by
      rw [ENNReal.inv_mul_cancel hc hct, one_mul]
    _ = c⁻¹ * (c * (volume.restrict s) t) := mul_assoc _ _ _
    _ ≤ c⁻¹ * (planeArea.restrict s) t := mul_le_mul_of_nonneg_left h hinv

end Bolza.SpectralTrace.EigenTransportArea
