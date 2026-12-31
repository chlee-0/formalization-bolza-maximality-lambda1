/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionFixedCut
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReferenceBands

open Set Topology Model Theta
open MeasureTheory
open HyperbolicPants.Gluing (Pants)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.CutSideHomeomorph (forgetCut)
open MetricPants.CutArcLift (cutInterior)
open MetricPants.LiftedSides (piece)
open MetricPants.ReferenceCutCollar (Radius halfBand halfBand_embedding halfBand_zero
  halfBand_forget halfBand_frontier_subset halfBand_positive)
open MetricPants.CutCollarLift (signedRadius)
open ThetaFamily.CuffCircle (period period_pos cuffParam)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open AC0070ThetaDistortionFixedCut (BankWidth closed_bands_disjoint)
open AC0070ThetaDistortionCutCongruence (placement)
open AC0070ThetaDistortionCutAngle (placement_cuffParam)
open scoped UpperHalfPlane unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths

private def radiusCoordinate : unitInterval ≃ₜ Radius :=
  (Homeomorph.mulLeft₀ (9 / 16 : ℝ) (by norm_num)).subtype (fun x => by
    change x ∈ Icc (0 : ℝ) 1 ↔ (9 / 16 : ℝ) * x ∈ Icc (0 : ℝ) (9 / 16)
    simp only [mem_Icc]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩)

private def signedAngle (d : Bool) : UnitAddCircle ≃ₜ UnitAddCircle :=
  if d then Homeomorph.neg UnitAddCircle else Homeomorph.refl UnitAddCircle

private def angleCoordinate (i : Fin 3) (c : ℝ) (d : Bool) :
    AddCircle (period K i) ≃ₜ UnitAddCircle :=
  ((AddCircle.homeomorphAddCircle _ _ (period_pos K i).ne' one_ne_zero).trans
    (signedAngle d)).trans (Homeomorph.addLeft (c : UnitAddCircle))

private theorem angleCoordinate_coe (i : Fin 3) (c : ℝ) (d : Bool) (s : ℝ) :
    angleCoordinate i c d (s : AddCircle (period K i)) =
      ((c + angularSign d * (s / period K i) : ℝ) : UnitAddCircle) := by
  have hs : s * ((period K i)⁻¹ * 1) = s / period K i := by rw [mul_one, div_eq_mul_inv]
  unfold angleCoordinate
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, AddCircle.homeomorphAddCircle_apply_mk, hs,
    AddCircle.coe_add]
  cases d
  · change (c : UnitAddCircle) + ((s / period K i : ℝ) : UnitAddCircle) = _
    simp [angularSign]
  · change (c : UnitAddCircle) + (-((s / period K i : ℝ) : UnitAddCircle)) = _
    simp [angularSign, AddCircle.coe_neg]

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

private def coordinates (P : CutPants cut) (i : Fin 3) :
    (AddCircle (period K i) × unitInterval) ≃ₜ (Radius × UnitAddCircle) :=
  (Homeomorph.prodComm _ _).trans
    (radiusCoordinate.prodCongr (angleCoordinate i (cut.s i) (P.side₀ i)))

/-- Transport the reference half-band with the arclength origin and orientation of the model cuff. -/
def band (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) : AddCircle (period K i) × unitInterval → Pants K :=
  (placement P m hm).symm ∘ halfBand P hL i hw ∘ coordinates P i

theorem band_embedding (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) : IsClosedEmbedding (band P hL m hm i hw) :=
  (placement P m hm).symm.isClosedEmbedding.comp
    ((halfBand_embedding P hL i hw).comp (coordinates P i).isClosedEmbedding)

private theorem range_band (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) :
    range (band P hL m hm i hw) = (placement P m hm) ⁻¹' range (halfBand P hL i hw) := by
  change range ((placement P m hm).symm ∘ (halfBand P hL i hw ∘ coordinates P i)) = _
  rw [range_comp, (coordinates P i).surjective.range_comp,
    (placement P m hm).symm.image_eq_preimage_symm] <;> rfl

theorem band_ranges_disjoint (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (hw : ∀ i, BankWidth cut i) :
    Pairwise fun i j => Disjoint (range (band P hL m hm i (hw i)))
      (range (band P hL m hm j (hw j))) := by
  intro i j hij
  rw [range_band, range_band]
  exact (closed_bands_disjoint P hL hw hij).preimage _

theorem band_frontier (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) (u : AddCircle (period K i) × unitInterval)
    (hu : band P hL m hm i hw u ∈ frontier (range (band P hL m hm i hw))) :
    u.2 = 1 := by
  rw [range_band, ← Homeomorph.preimage_frontier] at hu
  have hf : halfBand P hL i hw (coordinates P i u) ∈ frontier (range (halfBand P hL i hw)) := by
    change placement P m hm ((placement P m hm).symm
      (halfBand P hL i hw (coordinates P i u))) ∈ frontier (range (halfBand P hL i hw)) at hu
    rwa [Homeomorph.apply_symm_apply] at hu
  obtain ⟨v, hv, he⟩ := halfBand_frontier_subset P hL i hw hf
  have h := (halfBand_embedding P hL i hw).isEmbedding.injective he
  rw [h] at hv
  change (9 / 16 : ℝ) * u.2.val = 9 / 16 at hv
  exact Subtype.ext (by change u.2.val = 1; linarith)

theorem band_cuff (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) (s : AddCircle (period K i)) :
    band P hL m hm i hw (s, 0) = cuffParam K i s := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective s
  apply (placement P m hm).injective
  change placement P m hm ((placement P m hm).symm
    (halfBand P hL i hw (radiusCoordinate 0,
      angleCoordinate i (cut.s i) (P.side₀ i) (a : AddCircle (period K i))))) = _
  have hZero : (radiusCoordinate 0).val = 0 := mul_zero _
  rw [Homeomorph.apply_symm_apply, angleCoordinate_coe,
    halfBand_zero P hL i hw _ _ hZero, placement_cuffParam]

/-- The open Fermi band is measurable in the actual model pant. -/
theorem band_open_measurable (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) :
    MeasurableSet (band P hL m hm i hw ''
      {u : AddCircle (period K i) × unitInterval | 0 < u.2.val ∧ u.2.val < 1}) := by
  have h : Continuous (fun u : AddCircle (period K i) × unitInterval => u.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have hOpen : IsOpen {u : AddCircle (period K i) × unitInterval | 0 < u.2.val ∧ u.2.val < 1} := by
    change IsOpen ((fun u : AddCircle (period K i) × unitInterval => u.2.val) ⁻¹' Ioo (0 : ℝ) 1)
    exact isOpen_Ioo.preimage h
  exact (band_embedding P hL m hm i hw).measurableEmbedding.measurableSet_image.mpr
    hOpen.measurableSet

theorem band_positive_in_cut (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) (s : AddCircle (period K i)) (r : unitInterval)
    (hr : 0 < r.val) :
    placement P m hm (band P hL m hm i hw (s, r)) ∈
      cutInterior X.val (piece X.val (D.side b) cut.z) := by
  change placement P m hm ((placement P m hm).symm
    (halfBand P hL i hw (radiusCoordinate r, angleCoordinate i (cut.s i) (P.side₀ i) s))) ∈ _
  rw [Homeomorph.apply_symm_apply]
  exact halfBand_positive P hL i hw _ _ (mul_pos (by norm_num : 0 < (9 / 16 : ℝ)) hr)

/-- The three model bands needed for the pants twist, obtained from the
fixed cut and parametrized by the model cuff arclength. -/
theorem exists_reference_bands :
    ∃ (C : Fin 3 → Set (Pants K)) (E : ∀ i, (AddCircle (period K i) × unitInterval) ≃ₜ C i),
      (∀ i, IsClosed (C i)) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i u, (E i u).val ∈ frontier (C i) → u.2 = 1) ∧
      ∀ i s, (E i (s, 0)).val = cuffParam K i s := by
  obtain ⟨_, _, ⟨P⟩, hw⟩ := AC0070ThetaDistortionFixedCut.exists_fixed_cut
  let hL := AC0070ThetaDistortionFixedCut.bolza_length
  obtain ⟨m, hm⟩ := AC0070ThetaDistortionCutCongruence.exists_labelled_motion P hL
  let F (i : Fin 3) := band P hL m hm i (hw i)
  have hF (i : Fin 3) : IsClosedEmbedding (F i) := band_embedding P hL m hm i (hw i)
  refine ⟨fun i => range (F i), fun i => (hF i).isEmbedding.toHomeomorph,
    fun i => (hF i).isClosed_range, band_ranges_disjoint P hL m hm hw,
    (fun i u => band_frontier P hL m hm i (hw i) u), ?_⟩
  intro i s
  exact band_cuff P hL m hm i (hw i) s

/-- The transported band has the original physical normal coordinate and the parsed bank phase. -/
theorem band_fermi_readout (P : CutPants cut) (hL : ∀ i, l.val i = WPLeaf.bolzaLength)
    (m : ℍ ≃ᵢ ℍ) (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j)
    (i : Fin 3) (hw : BankWidth cut i) (s : ℝ) (r : unitInterval) :
    forgetCut X.val (piece X.val (D.side b) cut.z)
      (placement P m hm (band P hL m hm i hw ((s : AddCircle (period K i)), r))) =
      X.val.projection (MetricPants.FermiStrips.chart (cut.A.axis (cut.q i).val.1)
        (signedRadius (cut.q i).val.2 ((9 / 16 : ℝ) * r.val),
          cut.s i + angularSign (P.side₀ i) * (s / period K i))) := by
  change forgetCut X.val _ (placement P m hm ((placement P m hm).symm
    (halfBand P hL i hw (radiusCoordinate r,
      angleCoordinate i (cut.s i) (P.side₀ i) (s : AddCircle (period K i)))))) = _
  rw [Homeomorph.apply_symm_apply, angleCoordinate_coe, halfBand_forget] <;> rfl

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReferenceBands

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReferenceBands.band_frontier
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReferenceBands.band_open_measurable
