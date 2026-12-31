/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsMeasure
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionHalfFermi

/-! Transfer the half-Fermi measure through each of the three
embedded pants half-bands, then sew the two copies. The local
pushforward identity is stated for the pants measure. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsTwistArea

open MeasureTheory Set
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing (Pants)
open HyperbolicPants.Area (pantsArea)
open ThinPartCollarCylinder (Cylinder area)
open ThetaFamily.Double (Double incl)
open AC0070ThetaDistortionHalfFermi (openHalfStrip measurable_openHalfStrip outwardShear
  outwardShear_measurePreserving openHalfStrip_area)
open AC0070ThetaDistortionPantsMeasure (sewn_twist_measurePreserving)
open ThetaFamily.OrbitSurface.DoubleVolumeData (sewnVolume)
open scoped ENNReal

/-- A local Fermi area identity on one embedded pant half-band.
The same pants chart measures the half-band before and after twisting. -/
theorem halfBand_twist_measurePreserving {H : RightAngledHexagon}
    (P : Pants H ≃ₜ Pants H) {B : Set (Pants H)} {ell w a : ℝ}
    (E : Cylinder → Pants H)
    (hE : MeasurePreserving E ((area ell).restrict (openHalfStrip w)) ((pantsArea H).restrict B))
    (hP : ∀ q ∈ openHalfStrip w, P (E q) = E (outwardShear ell w a q)) :
    MeasurePreserving P ((pantsArea H).restrict B) ((pantsArea H).restrict B) := by
  let μ := (area ell).restrict (openHalfStrip w)
  have hEq : P ∘ E =ᵐ[μ] E ∘ outwardShear ell w a := by
    filter_upwards [ae_restrict_mem (measurable_openHalfStrip w)] with q hq
    exact hP q hq
  have hM : Measurable P := P.continuous.measurable
  refine ⟨hM, ?_⟩
  rw [← hE.map_eq, Measure.map_map hM hE.measurable, Measure.map_congr hEq]
  exact (hE.comp (outwardShear_measurePreserving ell w a)).map_eq.trans hE.map_eq.symm

theorem halfBand_area_of_chart {H : RightAngledHexagon}
    {B : Set (Pants H)} {ell w : ℝ} (E : Cylinder → Pants H)
    (hE : MeasurePreserving E ((area ell).restrict (openHalfStrip w)) ((pantsArea H).restrict B))
    (hell : 0 ≤ ell) (hw : 0 ≤ w) :
    pantsArea H B = ENNReal.ofReal (ell * Real.sinh w) := by
  have h := congrArg (fun μ : Measure (Pants H) => μ univ) hE.map_eq
  rw [Measure.map_apply hE.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, openHalfStrip_area hell hw] at h
  exact h.symm

/-- Sum the three preserved half-bands and the region fixed by the
same pants homeomorphism. The complement includes the excluded
boundary circles with their separate null-set interpretation. -/
theorem pants_twist_measurePreserving_of_parts {H : RightAngledHexagon}
    (P : Pants H ≃ₜ Pants H) {B : Fin 3 → Set (Pants H)}
    (hB : ∀ i, MeasurableSet (B i))
    (hDisj : Pairwise fun i j => Disjoint (B i) (B j))
    (hParts : ∀ i, MeasurePreserving P ((pantsArea H).restrict (B i))
      ((pantsArea H).restrict (B i)))
    (hOff : ∀ᵐ x ∂(pantsArea H).restrict (⋃ i, B i)ᶜ, P x = x) :
    MeasurePreserving P (pantsArea H) (pantsArea H) := by
  let μ := pantsArea H
  let U := ⋃ i, B i
  have hM : Measurable P := P.continuous.measurable
  have hU : MeasurableSet U := MeasurableSet.iUnion hB
  have hCover (E : Set (Pants H)) (hE : MeasurableSet E) :
      μ.restrict U (P ⁻¹' E) = μ.restrict U E := by
    change μ.restrict (⋃ i, B i) (P ⁻¹' E) = μ.restrict (⋃ i, B i) E
    rw [Measure.restrict_iUnion_apply hDisj hB (hM hE),
      Measure.restrict_iUnion_apply hDisj hB hE]
    refine tsum_congr fun i => ?_
    rw [← Measure.map_apply hM hE, (hParts i).map_eq]
  have hCompl : Measure.map P (μ.restrict Uᶜ) = μ.restrict Uᶜ := by
    have hEq : (P : Pants H → Pants H) =ᵐ[μ.restrict Uᶜ] id := hOff
    rw [Measure.map_congr hEq, Measure.map_id]
  refine ⟨hM, Measure.ext fun E hE => ?_⟩
  change Measure.map P μ E = μ E
  rw [← Measure.restrict_add_restrict_compl (μ := μ) hU, Measure.map_add _ _ hM,
    hCompl, Measure.add_apply, Measure.add_apply, Measure.map_apply hM hE, hCover E hE]

/-- The twist on the sewn double preserves its native sewn volume
using one set of three local pants-band area identities. -/
theorem sewn_twist_measurePreserving_of_halfBands {H : RightAngledHexagon}
    (t u : Fin 3 → ℝ) (P : Pants H ≃ₜ Pants H) (F : Double H t ≃ₜ Double H u)
    (hF : ∀ j x, F (incl H t j x) = incl H u j (P x))
    {B : Fin 3 → Set (Pants H)} (hB : ∀ i, MeasurableSet (B i))
    (hDisj : Pairwise fun i j => Disjoint (B i) (B j))
    (E : Fin 3 → Cylinder → Pants H) (ell a : Fin 3 → ℝ)
    (hE : ∀ i, MeasurePreserving (E i) ((area (ell i)).restrict (openHalfStrip (9 / 16)))
      ((pantsArea H).restrict (B i)))
    (hOn : ∀ i, ∀ q ∈ openHalfStrip (9 / 16),
      P (E i q) = E i (outwardShear (ell i) (9 / 16) (a i) q))
    (hOff : ∀ᵐ x ∂(pantsArea H).restrict (⋃ i, B i)ᶜ, P x = x) :
    MeasurePreserving F (sewnVolume H t) (sewnVolume H u) :=
  sewn_twist_measurePreserving H t u P F
    (pants_twist_measurePreserving_of_parts P hB hDisj
      (fun i => halfBand_twist_measurePreserving P (E i) (hE i) (hOn i)) hOff) hF

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsTwistArea
