/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.EigenTransportArea
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenTransportRestriction

open MeasureTheory Set
open scoped ENNReal UpperHalfPlane
open EigenRegularityCoordinates EigenTransportCoordinates EigenTransportArea

/-- Transfer the actual restricted cover measure through the planar coordinate embedding. -/
theorem planePoint_restrict (S : Set ℍ) :
    MeasurePreserving planePoint ((volume : Measure ℍ).restrict S)
      (planeArea.restrict (planePoint '' S)) :=
  planePoint_measurePreserving.restrict_image_emb planePoint_openEmbedding.measurableEmbedding S

/-- A square-integrable function on the cover remains square integrable in the
planar coordinates equipped with the exact hyperbolic weight. -/
theorem coordinateLift_memLp {S : Set ℍ} {f : ℍ → ℝ}
    (hf : MemLp f 2 ((volume : Measure ℍ).restrict S)) :
    MemLp (coordinateLift f) 2 (planeArea.restrict (planePoint '' S)) := by
  have hcomp : coordinateLift f ∘ planePoint = f :=
    funext fun z => congrArg f (planePoint_leftInverse z)
  have h : MemLp (coordinateLift f ∘ planePoint) 2 ((volume : Measure ℍ).restrict S) := by
    rwa [hcomp]
  rw [← (planePoint_restrict S).map_eq]
  exact planePoint_openEmbedding.measurableEmbedding.memLp_map_measure_iff.mpr h

/-- On a measurable subset of the coordinate half-plane, the area integral
is the Lebesgue integral with the height factor in its integrand. -/
theorem area_setIntegral {s : Set Plane} (hs : MeasurableSet s) (hu : s ⊆ upper)
    (f : Plane → ℝ) :
    (∫ p in s, f p ∂planeArea) = ∫ p in s, (1 / height p ^ 2) * f p := by
  rw [planeArea, restrict_withDensity hs, Measure.restrict_restrict hs, inter_eq_left.mpr hu]
  have hρ : Measurable (fun p => ENNReal.ofReal (1 / height p ^ 2)) :=
    (measurable_const.div (height_smooth.continuous.measurable.pow_const 2)).ennreal_ofReal
  have hd (p : Plane) : 0 ≤ 1 / height p ^ 2 := div_nonneg zero_le_one (sq_nonneg _)
  simpa only [ENNReal.toReal_ofReal (hd _), smul_eq_mul] using
    integral_withDensity_eq_integral_toReal_smul hρ
      (ae_of_all (volume.restrict s) (fun _ => ENNReal.ofReal_lt_top)) f

end Bolza.SpectralTrace.EigenTransportRestriction
