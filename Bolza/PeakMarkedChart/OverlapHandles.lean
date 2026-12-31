/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakMarkedChart.HandleCircle
public import Bolza.PeakMarkedChart.OverlapBands

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakMarkedChart.OverlapHandles

open Set Topology Function PaperSkeleton.Model
open HyperellipticQuotientG9SeparatorCrossingPair HyperellipticQuotientG9SeparatorCollarBands
open HyperellipticQuotientG9SeparatorMarkedOverlap
open PeakMarkedChart.OverlapBands PeakMarkedChart.HandleCircle
open scoped unitInterval

/-- The actual complement of the open transverse part of the common
rectangle in a band. Both of its attaching intervals remain in the band. -/
structure Handle {Y : Type*} [TopologicalSpace Y] (A : Set Y)
    (q : C(unitInterval × unitInterval, Y)) where
  map : C(unitInterval × unitInterval, Y)
  embedded : IsEmbedding map
  cover : range q ∪ range map = A
  contact : ∀ w, map w ∈ range q ↔ w.2 = 0 ∨ w.2 = 1
  ends :
    (∀ s : unitInterval, map (s, 0) = q (s, 1) ∧ map (s, 1) = q (s, 0)) ∨
    (∀ s : unitInterval, map (s, 0) = q (s, 0) ∧ map (s, 1) = q (s, 1))

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {A : Set Y}
variable {q : C(unitInterval × unitInterval, Y)}

private def angles (D : AlignedBand A q) : C(unitInterval × unitInterval, UnitAddCircle) :=
  ⟨fun w => (D.chart.symm ⟨q w, D.inside w⟩).2,
    continuous_snd.comp (D.chart.symm.continuous.comp (q.continuous.subtype_mk D.inside))⟩

private theorem section_eq (D : AlignedBand A q) (w : unitInterval × unitInterval) :
    D.chart.symm ⟨q w, D.inside w⟩ = (w.1, angles D w) :=
  Prod.ext (D.transverse w) rfl

private theorem chart_angles (D : AlignedBand A q) (w : unitInterval × unitInterval) :
    (D.chart (w.1, angles D w)).val = q w := by
  rw [← section_eq D w, D.chart.apply_symm_apply]

private theorem angles_injective (D : AlignedBand A q) (hq : Injective q)
    (s : unitInterval) : Injective fun t : unitInterval => angles D (s, t) := by
  intro t u he
  have hpair : (s, t) = (s, u) := hq ((chart_angles D (s, t)).symm.trans
    ((congrArg (fun θ => (D.chart (s, θ)).val) he).trans (chart_angles D (s, u))))
  exact congrArg Prod.snd hpair

private def opposite (D : AlignedBand A q) (F : C(unitInterval × unitInterval, ℝ)) :
    C(unitInterval × unitInterval, Y) :=
  ⟨fun w => (D.chart (w.1, complement F w)).val, continuous_subtypeVal.comp
    (D.chart.continuous.comp (continuous_fst.prodMk (complement F).continuous))⟩

/-- A fibrewise strip in a cylinder determines the remaining embedded
rectangle and fixes its attachment maps pointwise. -/
theorem exists_handle (D : AlignedBand A q) (hq : Injective q) : Nonempty (Handle A q) := by
  obtain ⟨F, hF⟩ := HandleCircleLift.exists_lift (angles D)
  let H := opposite D F
  have hf := complement_fibres (angles D) F hF (angles_injective D hq)
  have hH : Injective H := by
    rintro ⟨s, t⟩ ⟨u, v⟩ he
    have he' : (s, complement F (s, t)) = (u, complement F (u, v)) :=
      D.chart.injective (Subtype.ext he)
    have hs : s = u := congrArg Prod.fst he'
    subst u
    exact Prod.ext rfl ((hf s).1 (congrArg Prod.snd he'))
  refine ⟨⟨H, (H.continuous.isClosedEmbedding hH).isEmbedding, ?_, ?_, ?_⟩⟩
  · apply Subset.antisymm
    · rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
      · exact D.inside w
      · exact (D.chart (w.1, complement F w)).property
    · intro y hy
      obtain ⟨⟨s, θ⟩, he⟩ := D.chart.surjective ⟨y, hy⟩
      have hval : (D.chart (s, θ)).val = y := congrArg Subtype.val he
      rcases (hf s).2.1 θ with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact Or.inl ⟨(s, t), (chart_angles D (s, t)).symm.trans
          ((congrArg (fun φ => (D.chart (s, φ)).val) ht).trans hval)⟩
      · exact Or.inr ⟨(s, t), (congrArg (fun φ => (D.chart (s, φ)).val) ht).trans hval⟩
  · rintro ⟨s, t⟩
    rw [← (hf s).2.2 t]
    constructor
    · rintro ⟨⟨u, v⟩, he⟩
      have hh : (D.chart (u, angles D (u, v))).val = (D.chart (s, complement F (s, t))).val :=
        (chart_angles D (u, v)).trans he
      have hp : (u, angles D (u, v)) = (s, complement F (s, t)) :=
        D.chart.injective (Subtype.ext hh)
      have hu : u = s := congrArg Prod.fst hp
      subst u
      exact ⟨v, (congrArg Prod.snd hp).symm⟩
    · rintro ⟨u, hu⟩
      exact ⟨(s, u), (chart_angles D (s, u)).symm.trans
        (congrArg (fun θ => (D.chart (s, θ)).val) hu.symm)⟩
  · have he (s t u : unitInterval) (h : complement F (s, t) = angles D (s, u)) :
        H (s, t) = q (s, u) :=
      (congrArg (fun θ => (D.chart (s, θ)).val) h).trans (chart_angles D (s, u))
    exact (complement_end_order (angles D) F hF (angles_injective D hq)).imp
      (fun h s => ⟨he s 0 1 (h s).1, he s 1 0 (h s).2⟩)
      (fun h s => ⟨he s 0 0 (h s).1, he s 1 1 (h s).2⟩)

/-- The G5 overlap supplies both actual handles, with the perpendicular
attachment intervals read in the two respective collar directions. -/
theorem exists_marked_handles {X : GenusTwo} {P : CrossingPair X} {U : Set X.val.carrier}
    (O : MarkedOverlap P U) :
    Nonempty (Handle (band O.first O.r) (patch O)) ∧
      Nonempty (Handle (band O.second O.s) (swappedPatch O)) := by
  obtain ⟨D₁⟩ := exists_first_aligned_band O
  obtain ⟨D₂⟩ := exists_second_aligned_band O
  exact ⟨exists_handle D₁ (patch_injective O), exists_handle D₂ (swappedPatch_injective O)⟩

end Bolza.PeakMarkedChart.OverlapHandles
