/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionSewnReflection
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsTwistArea

/-! Apply the sewn pants measure and reflection identities in the
actual native closed-double models at the original and changed twist. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionNativePants

open MeasureTheory Set
open PaperSkeleton.Theta (Lengths Triple)
open HyperbolicPants.Gluing (Pants)
open HyperbolicPants.Area (pantsArea)
open ThetaFamily.Double (Double incl)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open ThetaFamily.OrbitSurface.DoubleArea (closedDouble_volume_transport)
open ThetaFamily.OrbitSurface.DoubleNativeVolume (closedDoubleNativeVolume)
open ThetaFamily.OrbitSurface.DoubleVolumeData (sewnVolume)
open AC0070ThetaDistortionPantsMeasure (closedDouble_twist_measurePreserving)
open AC0070ThetaDistortionSewnReflection (sewnCollar sewnCollar_area exists_sewnCollar_reflection)
open AC0070ThetaDistortionPantsTwistArea (sewn_twist_measurePreserving_of_halfBands)
open AC0070ThetaDistortionHalfFermi (openHalfStrip outwardShear)
open ThinPartCollarCylinder (Cylinder area)

/-- Transfer the one sewn twist, constructed by the same pants map on
both sides, to the actual closed doubles. -/
theorem native_twist_measurePreserving_of_halfBands (l : Lengths) (t u : Triple)
    (P : Pants (thetaHexagon l) ≃ₜ Pants (thetaHexagon l))
    (F : Double (thetaHexagon l) t ≃ₜ Double (thetaHexagon l) u)
    (hF : ∀ j x, F (incl (thetaHexagon l) t j x) = incl (thetaHexagon l) u j (P x))
    {B : Fin 3 → Set (Pants (thetaHexagon l))} (hB : ∀ i, MeasurableSet (B i))
    (hDisj : Pairwise fun i j => Disjoint (B i) (B j))
    (E : Fin 3 → Cylinder → Pants (thetaHexagon l)) (ell a : Fin 3 → ℝ)
    (hE : ∀ i, MeasurePreserving (E i) ((area (ell i)).restrict (openHalfStrip (9 / 16)))
      ((pantsArea (thetaHexagon l)).restrict (B i)))
    (hOn : ∀ i, ∀ q ∈ openHalfStrip (9 / 16),
      P (E i q) = E i (outwardShear (ell i) (9 / 16) (a i) q))
    (hOff : ∀ᵐ x ∂(pantsArea (thetaHexagon l)).restrict (⋃ i, B i)ᶜ, P x = x) :
    MeasurePreserving (((closedDoubleHomeomorph l t).trans F).trans
      (closedDoubleHomeomorph l u).symm)
      (PaperSkeleton.Model.volume (closedDoubleSurface l t))
      (PaperSkeleton.Model.volume (closedDoubleSurface l u)) := by
  apply closedDouble_twist_measurePreserving l t u F
  rw [closedDouble_volume_transport, closedDouble_volume_transport]
  exact sewn_twist_measurePreserving_of_halfBands t u P F hF hB hDisj E ell a hE hOn hOff

/-- Transport a two-half collar reflection and its area to the native
intermediate double. The two halves use the same reference pant. -/
theorem native_reflection_of_halfBand (l : Lengths) (u : Triple)
    {B : Set (Pants (thetaHexagon l))} (hB : MeasurableSet B)
    (hInside : B ⊆ (pantsCuffs (thetaHexagon l))ᶜ)
    (hR : seamReflection (thetaHexagon l) ⁻¹' B = B) :
    let Y := closedDoubleSurface l u
    let e := closedDoubleHomeomorph l u
    let C := e ⁻¹' sewnCollar (thetaHexagon l) u B
    ∃ σ : Y.carrier → Y.carrier,
      MeasurableSet C ∧
      PaperSkeleton.Model.volume Y C = pantsArea (thetaHexagon l) B + pantsArea (thetaHexagon l) B ∧
      MeasurePreserving σ ((PaperSkeleton.Model.volume Y).restrict C)
        ((PaperSkeleton.Model.volume Y).restrict C) ∧
      ∀ j x, x ∈ B → σ (e.symm (incl (thetaHexagon l) u j x)) =
        e.symm (incl (thetaHexagon l) u j (seamReflection (thetaHexagon l) x)) := by
  let Y := closedDoubleSurface l u
  let e := closedDoubleHomeomorph l u
  let D := sewnCollar (thetaHexagon l) u B
  let C := e ⁻¹' D
  have hBank (j : Bool) : MeasurableSet (incl (thetaHexagon l) u j '' B) :=
    (ThetaFamily.DoubleTopology.incl_closedEmbedding (thetaHexagon l) u j).measurableEmbedding.measurableSet_image.mpr hB
  have hD : MeasurableSet D := (hBank false).union (hBank true)
  have he : MeasurePreserving e (PaperSkeleton.Model.volume Y) (sewnVolume (thetaHexagon l) u) :=
    ⟨e.continuous.measurable, closedDouble_volume_transport l u⟩
  have heR := he.restrict_preimage hD
  have hArea : PaperSkeleton.Model.volume Y C = sewnVolume (thetaHexagon l) u D := by
    rw [← he.map_eq, Measure.map_apply he.measurable hD]
  obtain ⟨R, hRμ, hOn⟩ := exists_sewnCollar_reflection (thetaHexagon l) u hB hInside hR
  let σ := e.symm ∘ R ∘ e
  refine ⟨σ, hD.preimage he.measurable, hArea.trans (sewnCollar_area _ _ hB hInside),
    (heR.symm e.toMeasurableEquiv).comp (hRμ.comp heR), ?_⟩
  intro j x hx
  change e.symm (R (e (e.symm (incl (thetaHexagon l) u j x)))) = _
  rw [e.apply_symm_apply, hOn j x hx]

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionNativePants
