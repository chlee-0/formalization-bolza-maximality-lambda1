/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionProjectionNull
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReferenceBandArea
import Bolza.ThetaFamily.DoubleDecomposition.SideArea
import Bolza.ThinPartConjugatedGeometry
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankEdge

open Set MeasureTheory Model Theta ClosedGeodesics
open HyperbolicPants.Gluing (Pants)
open HyperbolicPants.Area (pantsArea)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.CutSideHomeomorph (forgetCut)
open MetricPants.LiftedSides (piece)
open MetricPants.CutCollarLift (signedRadius)
open MetricPants.FermiStrips (chart)
open ThetaFamily.CuffCircle (period period_pos cuffParam)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs)
open ThetaFamily.DoubleDecomposition.SideArea (pantsCuffs_null)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThinPartFermi (Plane)
open AC0070ThetaDistortionCutArea (projectPant)
open AC0070ThetaDistortionCutCongruence (placement)
open AC0070ThetaDistortionCutAreaRestriction (openCutPant projectPant_restrict)
open AC0070ThetaDistortionFixedCut (BankWidth)
open AC0070ThetaDistortionPantsBandCoordinates (openPantsBand)
open AC0070ThetaDistortionProjectionNull (projection_image_null)
open AC0070ThetaDistortionReferenceBands
open scoped UpperHalfPlane unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths
local notation "w" => (9 / 16 : ℝ)

/-- A constant-radius curve in the fixed native collar has zero
surface area, including the edge of its transported pants half-band. -/
theorem projected_radius_null {X : Surface} {g : X.group} (a : AxisData X g) (r : ℝ) :
    PaperSkeleton.Model.volume X (X.projection '' (chart a '' ({r} ×ˢ (univ : Set ℝ)))) = 0 := by
  let s : Set Plane := {r} ×ˢ univ
  have hs : (volume : Measure Plane) s = 0 := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) ({r} ×ˢ (univ : Set ℝ)) = 0
    rw [Measure.prod_prod]
    simp
  let ell := translationLength X g
  have hnull : ThinPartFermiVolume.area ell s = 0 :=
    (withDensity_absolutelyContinuous (volume : Measure Plane) _) hs
  have hmap := (ThinPartConjugatedGeometry.native_measurePreserving a.matrix).comp
    (ThinPartFermiVolume.lift_measurePreserving ell a.positive)
  change MeasurePreserving (chart a) (ThinPartFermiVolume.area ell) (volume : Measure ℍ) at hmap
  have hImg : (volume : Measure ℍ) (chart a '' s) = 0 := by
    have h := hmap.measure_preimage_emb (chart a).measurableEmbedding (chart a '' s)
    rw [preimage_image_eq _ (chart a).injective, hnull] at h
    exact h.symm
  exact projection_image_null X hImg

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The positive outer edge of the transported chart is null for the
physical measure of the model pant. -/
theorem outer_edge_null (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) :
    pantsArea K (range fun s : AddCircle (period K i) => band P hL m hm i hw (s, 1)) = 0 := by
  letI : Fact (0 < period K i) := ⟨period_pos K i⟩
  let E := band P hL m hm i hw
  let A := cut.A.axis (cut.q i).val.1
  let e (s : AddCircle (period K i)) := E (s, 1)
  have he : Continuous e := (band_embedding P hL m hm i hw).continuous.comp
    (continuous_id.prodMk continuous_const)
  have hMeas : MeasurableSet (range e) := (isCompact_range he).isClosed.measurableSet
  have hIn : range e ⊆ openCutPant P m hm := by
    rintro _ ⟨s, rfl⟩
    exact band_positive_in_cut P hL m hm i hw s 1 (by norm_num)
  have hSub : projectPant P m hm '' range e ⊆
      X.val.projection '' (chart A '' ({signedRadius (cut.q i).val.2 w} ×ˢ (univ : Set ℝ))) := by
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective s
    change forgetCut X.val (piece X.val (D.side b) cut.z)
      (placement P m hm (band P hL m hm i hw ((a : AddCircle (period K i)), 1))) ∈ _
    have hRadius : w * ((1 : unitInterval) : ℝ) = w := mul_one w
    rw [band_fermi_readout, hRadius]
    exact mem_image_of_mem _ (mem_image_of_mem _ ⟨rfl, mem_univ _⟩)
  have hNull := measure_mono_null hSub (projected_radius_null A (signedRadius (cut.q i).val.2 w))
  have hPres := projectPant_restrict P m hm hMeas hIn
  have hMap := congrArg (fun μ : Measure X.val.carrier => μ univ) hPres.map_eq
  change Measure.map (projectPant P m hm) ((pantsArea K).restrict (range e)) univ =
    (PaperSkeleton.Model.volume X.val).restrict (projectPant P m hm '' range e) univ at hMap
  rw [Measure.map_apply hPres.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, hNull] at hMap
  exact hMap

/-- Off the open bands, almost every pant point lies outside all the
closed bands. Both endpoint slices have zero physical area. -/
theorem ae_outside_closed_bands (P : CutPants cut) (hL : ∀ j, l.val j = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (hw : ∀ i, BankWidth cut i) :
    ∀ᵐ x ∂pantsArea K, (∀ i, x ∉ openPantsBand (band P hL m hm i (hw i))) →
      ∀ i, x ∉ range (band P hL m hm i (hw i)) := by
  let E (i : Fin 3) := band P hL m hm i (hw i)
  have hCuff : ∀ᵐ x ∂pantsArea K, x ∉ pantsCuffs K := by
    rw [ae_iff]
    have he : {x | ¬ x ∉ pantsCuffs K} = pantsCuffs K := Set.ext fun _ => not_not
    rw [he]
    exact pantsCuffs_null K
  have hEdge : ∀ᵐ x ∂pantsArea K, ∀ i, x ∉ range fun s : AddCircle (period K i) => E i (s, 1) := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    have he : {x | ¬ x ∉ range (fun s : AddCircle (period K i) => E i (s, 1))} =
        range (fun s : AddCircle (period K i) => E i (s, 1)) := Set.ext fun _ => not_not
    rw [he]
    exact outer_edge_null P hL m hm i (hw i)
  filter_upwards [hCuff, hEdge] with x hx he ho i
  rintro ⟨⟨s, r⟩, rfl⟩
  have hr₀ : r ≠ 0 := by
    rintro rfl
    apply hx
    change band P hL m hm i (hw i) (s, 0) ∈ pantsCuffs K
    rw [band_cuff]
    exact mem_iUnion.mpr ⟨i, mem_range_self s⟩
  have hr₁ : r ≠ 1 := by
    rintro rfl
    exact he i (mem_range_self s)
  have hPos : 0 < r.val := lt_of_le_of_ne r.property.1 fun h => hr₀ (Subtype.ext h.symm)
  have hLt : r.val < 1 := lt_of_le_of_ne r.property.2 fun h => hr₁ (Subtype.ext h)
  exact ho i ⟨(s, r), ⟨hPos, hLt⟩, rfl⟩

#print axioms outer_edge_null
#print axioms ae_outside_closed_bands

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankEdge
