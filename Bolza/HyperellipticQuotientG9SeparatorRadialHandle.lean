/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakMarkedChart.HandleSeams
import all Bolza.PeakMarkedChart.OverlapHandles
import all Bolza.PeakMarkedChart.HandleSeams

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorRadialHandle

open Set Topology Function
open Bolza.PeakMarkedChart.OverlapBands Bolza.PeakMarkedChart.OverlapHandles
open Bolza.PeakMarkedChart.HandleCircle Bolza.PeakMarkedChart.HandleCircleLift
open Bolza.PeakMarkedChart.HandleSeams

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {A : Set Y}
variable {q : C(unitInterval × unitInterval, Y)}

/-- The complementary chart stays on the same collar radius as its
input first coordinate. -/
def PreservesRadius (D : AlignedBand A q) (H : Handle A q) : Prop :=
  ∀ w, ∃ θ : UnitAddCircle, H.map w = (D.chart (w.1, θ)).val

private theorem radial_handle (D : AlignedBand A q) (hq : Injective q) :
    ∃ H : Handle A q, PreservesRadius D H := by
  obtain ⟨F, hF⟩ := exists_lift (angles D)
  let H := opposite D F
  have hf := complement_fibres (angles D) F hF (angles_injective D hq)
  have hH : Injective H := by
    rintro ⟨s, t⟩ ⟨u, v⟩ he
    have he' : (s, complement F (s, t)) = (u, complement F (u, v)) :=
      D.chart.injective (Subtype.ext he)
    have hs : s = u := congrArg Prod.fst he'
    subst u
    exact Prod.ext rfl ((hf s).1 (congrArg Prod.snd he'))
  have hcover : range q ∪ range H = A := by
    apply Subset.antisymm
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
  have hcontact (w : unitInterval × unitInterval) : H w ∈ range q ↔ w.2 = 0 ∨ w.2 = 1 := by
    obtain ⟨s, t⟩ := w
    change H (s, t) ∈ range q ↔ t = 0 ∨ t = 1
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
  have he (s t u : unitInterval) (h : complement F (s, t) = angles D (s, u)) :
      H (s, t) = q (s, u) :=
    (congrArg (fun θ => (D.chart (s, θ)).val) h).trans (chart_angles D (s, u))
  have hends :
      (∀ s : unitInterval, H (s, 0) = q (s, 1) ∧ H (s, 1) = q (s, 0)) ∨
      (∀ s : unitInterval, H (s, 0) = q (s, 0) ∧ H (s, 1) = q (s, 1)) :=
    (complement_end_order (angles D) F hF (angles_injective D hq)).imp
      (fun h s => ⟨he s 0 1 (h s).1, he s 1 0 (h s).2⟩)
      (fun h s => ⟨he s 0 0 (h s).1, he s 1 1 (h s).2⟩)
  exact ⟨⟨H, (H.continuous.isClosedEmbedding hH).isEmbedding, hcover, hcontact, hends⟩,
    fun w => ⟨complement F w, rfl⟩⟩

private theorem label_radial (D : AlignedBand A q) (H : Handle A q) (hH : PreservesRadius D H) :
    ∃ K : Handle A q, PreservesRadius D K ∧
      ∀ s : unitInterval, K.map (s, 0) = q (s, 0) ∧ K.map (s, 1) = q (s, 1) := by
  rcases H.ends with he | he
  · let f := H.map.comp reverse.toContinuousMap
    have hf (s : unitInterval) : f (s, 0) = q (s, 0) ∧ f (s, 1) = q (s, 1) := by
      change H.map (s, unitInterval.symm 0) = q (s, 0) ∧ H.map (s, unitInterval.symm 1) = q (s, 1)
      rw [unitInterval.symm_zero, unitInterval.symm_one]
      exact ⟨(he s).2, (he s).1⟩
    have hc (w : unitInterval × unitInterval) : f w ∈ range q ↔ w.2 = 0 ∨ w.2 = 1 := by
      change H.map (reverse w) ∈ range q ↔ _
      rw [H.contact]
      change unitInterval.symm w.2 = 0 ∨ unitInterval.symm w.2 = 1 ↔ w.2 = 0 ∨ w.2 = 1
      have h0 : unitInterval.symm w.2 = 0 ↔ w.2 = 1 := calc
        _ ↔ unitInterval.symm w.2 = unitInterval.symm 1 := by rw [unitInterval.symm_one]
        _ ↔ _ := unitInterval.symm_bijective.injective.eq_iff
      have h1 : unitInterval.symm w.2 = 1 ↔ w.2 = 0 := calc
        _ ↔ unitInterval.symm w.2 = unitInterval.symm 0 := by rw [unitInterval.symm_zero]
        _ ↔ _ := unitInterval.symm_bijective.injective.eq_iff
      rw [h0, h1]
      exact or_comm
    have hcover : range q ∪ range f = A :=
      (congrArg (fun B => range q ∪ B) (reverse.surjective.range_comp H.map)).trans H.cover
    refine ⟨⟨f, H.embedded.comp reverse.isEmbedding, hcover, hc, Or.inr hf⟩, ?_, hf⟩
    intro w
    exact hH (reverse w)
  · exact ⟨H, hH, he⟩

/-- Retain the radial coordinate in the labelled handle used in the
sewn model. -/
theorem exists_radial_labelled_handle (D : AlignedBand A q) (hq : Injective q) :
    ∃ H : Handle A q, PreservesRadius D H ∧
      ∀ s : unitInterval, H.map (s, 0) = q (s, 0) ∧ H.map (s, 1) = q (s, 1) := by
  obtain ⟨H, hH⟩ := radial_handle D hq
  exact label_radial D H hH

end Bolza.HyperellipticQuotientG9SeparatorRadialHandle
