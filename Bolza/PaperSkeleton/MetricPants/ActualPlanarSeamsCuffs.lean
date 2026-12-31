/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsBase
public import Bolza.PaperSkeleton.MetricPants.CompressedJordanWalks
public import Bolza.PaperSkeleton.MetricPants.PlanarCuffsChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsCuffs

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.CutArcLift
open MetricPants.CutCollarLift MetricPants.CutClosedCollar
open MetricPants.SignedCuffWalkArc MetricPants.SignedCuffPeriodCut
open MetricPants.PlanarCuffsChart MetricPants.CompressedJordanWalks
open MetricPants.ActualPlanarSeamsBase MetricPants.PlanarCrosscutExhaustion.Inputs
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}

theorem cuff_ranges_union (T : InwardLift hz q) {s t : ℝ} (hst : s < t) (hts : t < s + 1) :
    range (cuffWalkArc T s t false) ∪ range (cuffWalkArc T s t true) = signedBoundary hz q := by
  apply Subset.antisymm
  · rintro p (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact cuffWalkArc_mem T s t false u
    · exact cuffWalkArc_mem T s t true u
  · intro p hp
    obtain ⟨u, rfl⟩ := (mem_signedBoundary_iff T p).mp hp
    let v := AddCircle.equivIco (1 : ℝ) s (u : UnitAddCircle)
    have hv : boundaryAt T v.val = boundaryAt T u :=
      (boundaryAt_eq_iff T _ _).mpr AddCircle.coe_equivIco
    rw [← hv]
    rcases v.property.1.eq_or_lt with h | h
    · exact Or.inl ⟨0, (cuffWalkArc_start T s t false).trans (congrArg (boundaryAt T) h)⟩
    · rcases lt_trichotomy v.val t with h' | h' | h'
      · have hm : boundaryAt T v.val ∈ boundaryAt T '' Ioo s t := ⟨v.val, ⟨h, h'⟩, rfl⟩
        rw [← cuffWalkArc_open_positive T hst] at hm
        obtain ⟨u, _, hu⟩ := hm
        exact Or.inl ⟨u, hu⟩
      · exact Or.inl ⟨1, (cuffWalkArc_end T s t false).trans (congrArg (boundaryAt T) h'.symm)⟩
      · have hm : boundaryAt T v.val ∈ boundaryAt T '' Ioo t (s + 1) :=
          ⟨v.val, ⟨h', v.property.2⟩, rfl⟩
        rw [← cuffWalkArc_open_negative T hts] at hm
        obtain ⟨u, _, hu⟩ := hm
        exact Or.inr ⟨u, hu⟩

theorem cuff_ranges_inter (T : InwardLift hz q) {s t : ℝ} (hst : s < t) (hts : t < s + 1) :
    range (cuffWalkArc T s t false) ∩ range (cuffWalkArc T s t true) =
      {boundaryAt T s, boundaryAt T t} := by
  apply Subset.antisymm
  · rintro p ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    rcases parameter_cases u with rfl | rfl | h
    · exact Or.inl (hu.symm.trans (cuffWalkArc_start T s t false))
    · exact Or.inr (hu.symm.trans (cuffWalkArc_end T s t false))
    · rcases parameter_cases v with rfl | rfl | h'
      · exact Or.inl (hv.symm.trans (cuffWalkArc_start T s t true))
      · exact Or.inr (hv.symm.trans (cuffWalkArc_end T s t true))
      · exact (disjoint_left.mp (cuffWalkArc_open_disjoint T hst hts) ⟨u, h, hu⟩ ⟨v, h', hv⟩).elim
  · rintro _ (rfl | rfl)
    · exact ⟨⟨0, cuffWalkArc_start T s t false⟩, ⟨0, cuffWalkArc_start T s t true⟩⟩
    · exact ⟨⟨1, cuffWalkArc_end T s t false⟩, ⟨1, cuffWalkArc_end T s t true⟩⟩

def chartCuff (T : ∀ c : Adjacent A b, InwardLift hz c) (R : Width)
    (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (q : Adjacent A b) {s t : ℝ} (hst : s < t) (hts : t < s + 1)
    {p₀ p₁ : Cut A b z} (hs : boundaryAt (T q) s = p₀) (ht : boundaryAt (T q) t = p₁) :
    CuffArcs (range (cuffParam T R hR e q))
      (cutToComplex T R hR e p₀) (cutToComplex T R hR e p₁) := by
  let F := cutToComplex T R hR e
  have hF : IsEmbedding F := cutChart_embedding T R hR e
  let p (bit : Bool) : Path (F p₀) (F p₁) :=
    ⟨⟨F ∘ cuffWalkArc (T q) s t bit, hF.continuous.comp (cuffWalkArc_continuous (T q) s t bit)⟩,
      congrArg F ((cuffWalkArc_start (T q) s t bit).trans hs),
      congrArg F ((cuffWalkArc_end (T q) s t bit).trans ht)⟩
  have hr (bit : Bool) : range (p bit) = F '' range (cuffWalkArc (T q) s t bit) :=
    range_comp F _
  refine ⟨p, fun bit => hF.injective.comp (cuffWalkArc_injective (T q) hst hts bit), ?_, ?_⟩
  · rw [hr, hr, ← image_union, cuff_ranges_union (T q) hst hts]
    exact (range_cuffParam T R hR e q).symm
  · rw [hr, hr, ← image_inter hF.injective, cuff_ranges_inter (T q) hst hts, hs, ht]
    exact image_pair F p₀ p₁

theorem chartCuff_range (T : ∀ c : Adjacent A b, InwardLift hz c) (R : Width)
    (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (q : Adjacent A b) {s t : ℝ} (hst : s < t) (hts : t < s + 1)
    {p₀ p₁ : Cut A b z} (hs : boundaryAt (T q) s = p₀) (ht : boundaryAt (T q) t = p₁)
    (bit : Bool) :
    range ((chartCuff T R hR e q hst hts hs ht).arc bit) =
      range (cutToComplex T R hR e ∘ cuffWalkArc (T q) s t bit) := rfl

end Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsCuffs
