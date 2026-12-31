/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutArea
import Bolza.ThetaFamily.DoubleDecomposition.SideArea

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutAreaRestriction

open Set MeasureTheory Topology Model Theta
open HyperbolicPants.Gluing (Pants left right range_left_union_right)
open HyperbolicPants.Area (pantsArea)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.CutArcLift (cutInterior)
open MetricPants.CutSideHomeomorph (sideHomeomorph sideHomeomorph_apply)
open MetricPants.CutPieceCover (cutProject_covering)
open MetricPants.LiftedSides (piece piece_open)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs piece_mem_pantsOpen)
open ThetaFamily.DoubleDecomposition.SideArea (pantsCuffs_null)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open AC0070ThetaDistortionCutCongruence (placement)
open AC0070ThetaDistortionPlacedPieces (placed_inside_cut)
open AC0070ThetaDistortionCutArea (projectPant projectPant_measurePreserving)
open scoped UpperHalfPlane

local notation "K" => thetaHexagon BolzaFN.lengths

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The part of the model pant mapping to the interior of the signed cut. -/
def openCutPant (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) : Set (Pants K) :=
  placement P m hm ⁻¹' cutInterior X.val (piece X.val (D.side b) cut.z)

theorem openCutPant_isOpen (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) : IsOpen (openCutPant P m hm) :=
  ((cutProject_covering X.val _).isOpenMap _ ((piece_open (D.openSide b)).preimage
    continuous_subtypeVal)).preimage (placement P m hm).continuous

private theorem ae_openCutPant (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) :
    ∀ᵐ x ∂pantsArea K, x ∈ openCutPant P m hm := by
  have hN : ∀ᵐ x ∂pantsArea K, x ∉ pantsCuffs K := by
    rw [ae_iff]
    have he : {x | ¬ x ∉ pantsCuffs K} = pantsCuffs K := Set.ext fun _ => not_not
    rw [he]
    exact pantsCuffs_null K
  filter_upwards [hN] with x hx
  have h : x ∈ range (left K) ∪ range (right K) := by
    rw [range_left_union_right]
    exact mem_univ _
  rcases h with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact placed_inside_cut P m hm false ((piece_mem_pantsOpen K false q).mp hx)
  · exact placed_inside_cut P m hm true ((piece_mem_pantsOpen K true q).mp hx)

private def openCutPant_homeomorph (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) : openCutPant P m hm ≃ₜ D.side b :=
  ((placement P m hm).subtype (fun _ => Iff.rfl)).trans
    (sideHomeomorph X.val cut.hz (D.openSide b) (D.connectedSide b))

private theorem openCutPant_image (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (x : openCutPant P m hm) :
    (openCutPant_homeomorph P m hm x).val = projectPant P m hm x.val := by
  exact sideHomeomorph_apply X.val cut.hz (D.openSide b) (D.connectedSide b) _

theorem projectPant_image_measurable (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) {B : Set (Pants K)}
    (hB : MeasurableSet B) (hIn : B ⊆ openCutPant P m hm) :
    MeasurableSet (projectPant P m hm '' B) := by
  let e := openCutPant_homeomorph P m hm
  let C : Set (openCutPant P m hm) := Subtype.val ⁻¹' B
  have hC : MeasurableSet C := hB.preimage continuous_subtypeVal.measurable
  have h : (Subtype.val : D.side b → X.val.carrier) '' (e '' C) = projectPant P m hm '' B := by
    rw [← image_comp]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.val, hy, (openCutPant_image P m hm y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hIn hy⟩, hy, openCutPant_image P m hm ⟨y, hIn hy⟩⟩
  rw [← h]
  exact (MeasurableEmbedding.subtypeVal (D.openSide b).measurableSet).measurableSet_image.mpr
    (e.measurableEmbedding.measurableSet_image.mpr hC)

private theorem projectPant_injOn (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) :
    InjOn (projectPant P m hm) (openCutPant P m hm) := by
  intro x hx y hy he
  let x' : openCutPant P m hm := ⟨x, hx⟩
  let y' : openCutPant P m hm := ⟨y, hy⟩
  have h : openCutPant_homeomorph P m hm x' = openCutPant_homeomorph P m hm y' := by
    apply Subtype.ext
    rw [openCutPant_image, openCutPant_image]
    exact he
  exact congrArg Subtype.val ((openCutPant_homeomorph P m hm).injective h)

/-- Cut transport preserves area when restricted to any measurable subset of the open pant. -/
theorem projectPant_restrict (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) {B : Set (Pants K)}
    (hB : MeasurableSet B) (hIn : B ⊆ openCutPant P m hm) :
    MeasurePreserving (projectPant P m hm) ((pantsArea K).restrict B)
      ((PaperSkeleton.Model.volume X.val).restrict (projectPant P m hm '' B)) := by
  let g := projectPant P m hm
  have hTarget := projectPant_image_measurable P m hm hB hIn
  have h := (projectPant_measurePreserving P m hm).restrict_preimage hTarget
  have hSide : g '' B ⊆ D.side b := by
    rintro _ ⟨x, hx, rfl⟩
    change projectPant P m hm x ∈ D.side b
    rw [← openCutPant_image P m hm ⟨x, hIn hx⟩]
    exact (openCutPant_homeomorph P m hm ⟨x, hIn hx⟩).property
  have he : g ⁻¹' (g '' B) =ᵐ[pantsArea K] B := by
    filter_upwards [ae_openCutPant P m hm] with x hx
    change g x ∈ g '' B ↔ x ∈ B
    constructor
    · rintro ⟨y, hy, hEq⟩
      exact (projectPant_injOn P m hm (hIn hy) hx hEq) ▸ hy
    · exact fun hx' => mem_image_of_mem _ hx'
  rw [Measure.restrict_restrict_of_subset hSide, Measure.restrict_congr_set he] at h
  exact h

/-- Equality of pushforwards through the fixed Bolza cut determines measures
supported on the interior of the model pant. -/
theorem projectPant_map_injective_on_open (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) {μ ν : Measure (Pants K)}
    (hμ : ∀ᵐ x ∂μ, x ∈ openCutPant P m hm) (hν : ∀ᵐ x ∂ν, x ∈ openCutPant P m hm)
    (hEq : Measure.map (projectPant P m hm) μ = Measure.map (projectPant P m hm) ν) :
    μ = ν := by
  let g := projectPant P m hm
  have hMeas := (projectPant_measurePreserving P m hm).measurable
  apply Measure.ext
  intro S hS
  let B := S ∩ openCutPant P m hm
  have hmB := hS.inter (openCutPant_isOpen P m hm).measurableSet
  have hB := projectPant_image_measurable P m hm hmB (show B ⊆ openCutPant P m hm from inter_subset_right)
  have hPre : g ⁻¹' (g '' B) ∩ openCutPant P m hm = B := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hxy⟩, hx⟩
      exact (projectPant_injOn P m hm hy.2 hx hxy) ▸ hy
    · exact fun hx => ⟨mem_image_of_mem _ hx, hx.2⟩
  have hValue (ξ : Measure (Pants K)) (hξ : ∀ᵐ x ∂ξ, x ∈ openCutPant P m hm) :
      Measure.map g ξ (g '' B) = ξ S := by
    have hRestr := Measure.restrict_eq_self_of_ae_mem hξ
    calc
      _ = ξ (g ⁻¹' (g '' B)) := Measure.map_apply hMeas hB
      _ = ξ B := by
        have hh := congrArg (fun ρ : Measure (Pants K) => ρ (g ⁻¹' (g '' B))) hRestr.symm
        rw [Measure.restrict_apply (hMeas hB), hPre] at hh
        exact hh
      _ = ξ S := by rw [← Measure.restrict_apply hS, hRestr]
  change Measure.map g μ = Measure.map g ν at hEq
  rw [← hValue μ hμ, hEq, hValue ν hν]

#print axioms projectPant_restrict
#print axioms projectPant_map_injective_on_open

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutAreaRestriction
