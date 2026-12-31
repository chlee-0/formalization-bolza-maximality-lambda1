/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankCylinderArea
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutAreaRestriction
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsBandCoordinates
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReferenceBands

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReferenceBandArea

open Set MeasureTheory Model Theta ClosedGeodesics
open HyperbolicPants.Gluing (Pants)
open HyperbolicPants.Area (pantsArea)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.CutSideHomeomorph (forgetCut)
open MetricPants.SystolicTubeChart (nativeMap nativeMap_apply)
open ThetaFamily.CuffCircle (period period_pos period_eq)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.TransferCuffRescale (rescale rescale_coe)
open ThinPartCollarCylinder (Cylinder area)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionReferenceBands (band band_fermi_readout band_positive_in_cut band_open_measurable)
open AC0070ThetaDistortionHalfFermi (openHalfStrip measurable_openHalfStrip)
open AC0070ThetaDistortionPantsBandCoordinates (bandCoordinates openPantsBand)
open AC0070ThetaDistortionBankCylinderArea (bankCoordinates bankCoordinates_apply fixed_bank_measurePreserving)
open AC0070ThetaDistortionCutArea (projectPant projectPant_measurePreserving)
open AC0070ThetaDistortionCutAreaRestriction
open scoped UpperHalfPlane unitInterval ENNReal

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

private theorem radius_readout {ell : ℝ} (h : 0 < ell) {q : Cylinder}
    (hq : q ∈ openHalfStrip w) :
    (bandCoordinates h w q).2.val = q.1 / w := by
  have hr : q.1 / w ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hq.1.1.le (by norm_num),
      (div_le_iff₀ (by norm_num : 0 < w)).mpr (by simpa only [one_mul] using hq.1.2.le)⟩
  exact congrArg Subtype.val (projIcc_val zero_le_one (⟨q.1 / w, hr⟩ : unitInterval))

private theorem bandCoordinates_image {ell : ℝ} (h : 0 < ell) :
    bandCoordinates h w '' openHalfStrip w =
      {v : AddCircle ell × unitInterval | 0 < v.2.val ∧ v.2.val < 1} := by
  have hw : 0 < w := by norm_num
  ext v
  constructor
  · rintro ⟨q, hq, rfl⟩
    change 0 < (bandCoordinates h w q).2.val ∧ (bandCoordinates h w q).2.val < 1
    rw [radius_readout h hq]
    exact ⟨div_pos hq.1.1 hw, (div_lt_iff₀ hw).mpr (by simpa only [one_mul] using hq.1.2)⟩
  · intro hv
    obtain ⟨s, hs⟩ := (rescale (by norm_num : 0 < (1 : ℝ)) h).surjective v.1
    let q : Cylinder := (w * v.2.val, s)
    have hq : q ∈ openHalfStrip w :=
      ⟨⟨mul_pos hw hv.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hv.2 hw⟩,
        mem_univ _⟩
    refine ⟨q, hq, Prod.ext hs (Subtype.ext ?_)⟩
    rw [radius_readout h hq]
    exact mul_div_cancel_left₀ _ hw.ne'

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The developed cuff translation length is the reference chart period. -/
theorem width_period (hL : ∀ i, l.val i = WPLeaf.bolzaLength) (i : Fin 3) :
    translationLength X.val (cut.A.deck.element (cut.q i).val.1) = period K i := by
  have hPeriod : period K i = BolzaFN.lengths.val i :=
    period_eq BolzaFN.lengths.val BolzaFN.lengths.property i
  rw [cut.A.deck.length, hL, hPeriod, AC0070ThetaDistortionFixedCut.bolza_length]

private theorem fixed_bank_readout (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) {q : Cylinder} (hq : q ∈ openHalfStrip w) :
    projectPant P m hm (band P hL m hm i hw (bandCoordinates (period_pos K i) w q)) =
      (nativeMap (cut.A.axis (cut.q i).val.1) ∘ bankCoordinates (cut.q i).val.2 (P.side₀ i) (cut.s i)) q := by
  obtain ⟨r, t⟩ := q
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hL0 := (period_pos K i).ne'
  have hr := radius_readout (period_pos K i) hq
  have ha : (bandCoordinates (period_pos K i) w (r, (s : UnitAddCircle))).1 =
      ((period K i * s : ℝ) : AddCircle (period K i)) := by
    dsimp only [bandCoordinates]
    rw [rescale_coe, div_one]
  change forgetCut X.val _ (AC0070ThetaDistortionCutCongruence.placement P m hm
    (band P hL m hm i hw (bandCoordinates (period_pos K i) w (r, (s : UnitAddCircle))))) = _
  rw [show bandCoordinates (period_pos K i) w (r, (s : UnitAddCircle)) =
    (((period K i * s : ℝ) : AddCircle (period K i)),
      (bandCoordinates (period_pos K i) w (r, (s : UnitAddCircle))).2) from Prod.ext ha rfl]
  rw [band_fermi_readout, Function.comp_apply, bankCoordinates_apply, nativeMap_apply, hr,
    mul_div_cancel₀ _ (by norm_num : w ≠ 0), mul_div_cancel_left₀ _ hL0]

/-- The physical outward Fermi chart transports half-strip area to the
restriction of model pants area on the open width-`9/16` band. -/
theorem reference_band_measurePreserving (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) :
    MeasurePreserving (band P hL m hm i hw ∘ bandCoordinates (period_pos K i) w)
      ((area (period K i)).restrict (openHalfStrip w))
      ((pantsArea K).restrict (openPantsBand (band P hL m hm i hw))) := by
  let e := band P hL m hm i hw
  let V := bandCoordinates (period_pos K i) w
  let S := openHalfStrip w
  let B := openPantsBand e
  let g := projectPant P m hm
  let f := nativeMap (cut.A.axis (cut.q i).val.1) ∘ bankCoordinates (cut.q i).val.2 (P.side₀ i) (cut.s i)
  let μ := (area (period K i)).restrict S
  have hB : MeasurableSet B := band_open_measurable P hL m hm i hw
  have hIn : B ⊆ openCutPant P m hm := by
    rintro _ ⟨⟨s, r⟩, h, rfl⟩
    exact band_positive_in_cut P hL m hm i hw s r h.1
  have hImage : (e ∘ V) '' S = B := by
    change (e ∘ V) '' S = e '' {v | 0 < v.2.val ∧ v.2.val < 1}
    rw [image_comp, bandCoordinates_image]
  have hEq (q : Cylinder) (hq : q ∈ S) : g ((e ∘ V) q) = f q :=
    fixed_bank_readout P hL m hm i hw hq
  have hFoot : f '' S = g '' B := by
    rw [← hImage, ← image_comp]
    exact image_congr (fun q hq => (hEq q hq).symm)
  have hNative := fixed_bank_measurePreserving (cut.A.axis (cut.q i).val.1)
    (by norm_num : 0 < w) hw (cut.q i).val.2 (P.side₀ i) (cut.s i)
  change MeasurePreserving f _ _ at hNative
  rw [width_period (cut := cut) hL i, hFoot] at hNative
  have hCut := projectPant_restrict P m hm hB hIn
  have hM : Measurable (e ∘ V) :=
    (AC0070ThetaDistortionReferenceBands.band_embedding P hL m hm i hw).continuous.measurable.comp
      (((rescale (by norm_num : 0 < (1 : ℝ)) (period_pos K i)).continuous.measurable.comp
        measurable_snd).prodMk ((continuous_projIcc (a := 0) (b := 1) (h := zero_le_one)).measurable.comp
          (measurable_fst.div_const w)))
  have hS : ∀ᵐ q ∂μ, q ∈ S := ae_restrict_mem (measurable_openHalfStrip w)
  have hEqAE : g ∘ (e ∘ V) =ᵐ[μ] f := hS.mono hEq
  refine ⟨hM, projectPant_map_injective_on_open P m hm ?_ ?_ ?_⟩
  · change ∀ᵐ y ∂Measure.map (e ∘ V) μ, y ∈ openCutPant P m hm
    have hOpen : MeasurableSet (openCutPant P m hm) :=
      (openCutPant_isOpen P m hm).measurableSet
    exact (ae_map_iff hM.aemeasurable hOpen).mpr
      (hS.mono fun q hq => hIn (hImage ▸ mem_image_of_mem (e ∘ V) hq))
  · exact (ae_restrict_mem hB).mono hIn
  · rw [Measure.map_map hCut.measurable hM, Measure.map_congr hEqAE,
      hNative.map_eq, hCut.map_eq]

/-- One physical bank has area `h sinh (9/16)`, in the very chart
used for the sewn twist. -/
theorem reference_band_area (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) :
    pantsArea K (openPantsBand (band P hL m hm i hw)) =
      ENNReal.ofReal (WPLeaf.bolzaLength * Real.sinh w) := by
  have h := AC0070ThetaDistortionPantsTwistArea.halfBand_area_of_chart _
    (reference_band_measurePreserving P hL m hm i hw) (period_pos K i).le (by norm_num)
  have hPeriod : period K i = BolzaFN.lengths.val i :=
    period_eq BolzaFN.lengths.val BolzaFN.lengths.property i
  exact h.trans (congrArg (fun a : ℝ => ENNReal.ofReal (a * Real.sinh w))
    (hPeriod.trans (AC0070ThetaDistortionFixedCut.bolza_length i)))

#print axioms reference_band_measurePreserving
#print axioms reference_band_area

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReferenceBandArea
