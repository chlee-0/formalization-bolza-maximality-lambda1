/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.FirstCut
public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.HolePair
public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.HoleLocation
public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Trace

/-!
# Three seams split a planar pant into two chambers

This is the planar separation step of Buser Proposition 3.1.5
and of the seam cut.
First cut the filled outer domain along the five-edge path. Then cut off
each hole on the side that contains it. On its other side the walk retains
its first arc on that cuff. The geometric hypotheses are for the supplied
planar cuffs and seams. The compressed-core chart and metric identification
are separate steps.

The TauCeti dependency supplies the
Jordan arc partition, the inside `filledHull J \ J`, the component of a slit
Jordan domain, and the exact disjoint crosscut split. The adapters below
track which cuff arc is replaced and transport the two splits to the pant
interior.
-/

@[expose] public section

set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion

open Set TauCeti
open Domain Inputs FirstCut HolePair Trace HoleLocation

private theorem closure_inter_eq_frontier_inter {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V) :
    closure U ∩ closure V = frontier U ∩ frontier V := by
  have huc : closure U ⊆ Vᶜ :=
    closure_minimal (fun _ hu hv => Set.disjoint_left.mp hd hu hv) hV.isClosed_compl
  have hvc : closure V ⊆ Uᶜ :=
    closure_minimal (fun _ hv hu => Set.disjoint_left.mp hd hu hv) hU.isClosed_compl
  rw [hU.frontier_eq, hV.frontier_eq]
  exact Subset.antisymm (fun _ h => ⟨⟨h.1, hvc h.2⟩, ⟨h.2, huc h.1⟩⟩)
    (fun _ h => ⟨h.1.1, h.2.1⟩)

private theorem partition_walks (P : PlanarPantSeams) :
    ∃ a b : Bool,
      IsJordanCurve (P.walkTrace false (!a) (!b)) ∧
      IsJordanCurve (P.walkTrace true a b) ∧
      Disjoint (inside (P.walkTrace false (!a) (!b))) (inside (P.walkTrace true a b)) ∧
      inside (P.walkTrace false (!a) (!b)) ∪ inside (P.walkTrace true a b) =
        pantInterior P.C₀ P.C₁ P.C₂ \ P.seamTrace := by
  let J₀ (s : Bool) := P.walkTrace s false false
  obtain ⟨hj₀, hd₀, hu₀⟩ := split_outer P
  rw [firstCut_range] at hu₀
  have hloc₁ : inside P.C₁ ⊆ inside (J₀ false) ∪ inside (J₀ true) := by
    rw [show inside (J₀ false) ∪ inside (J₀ true) = _ from hu₀]
    exact inside_hole₁_subset P
  have hC₁ : range (P.cuff₁.arc true) ∪ range (P.cuff₁.arc false) = P.C₁ :=
    (union_comm _ _).trans P.cuff₁.union_eq
  obtain ⟨a, hj₁, hd₁, hu₁⟩ := excise_from_pair J₀ (P.cuff₁.arc false) (P.cuff₁.arc true)
    hj₀ hd₀ P.cuff₁.isJordanCurve hC₁ hloc₁ (P.cuff₁.injective false) (P.cuff₁.injective true)
    (fun _ _ h => Or.inr (Or.inr (Or.inl h))) (fun s => secondArc₁_disjoint_trace P s false)
  let J₁ (s : Bool) := P.walkTrace s (if s = a then true else false) false
  have htrace₁ (s : Bool) : replace J₀ (P.cuff₁.arc false) (P.cuff₁.arc true) a s = J₁ s := by
    by_cases h : s = a
    · simpa only [replace, J₀, J₁, if_pos h] using replace_arc₁ P s false
    · simp [replace, J₀, J₁, h]
  simp only [htrace₁] at hj₁ hd₁ hu₁
  rw [show inside (J₀ false) ∪ inside (J₀ true) = _ from hu₀] at hu₁
  have hloc₂ : inside P.C₂ ⊆ inside (J₁ false) ∪ inside (J₁ true) := by
    rw [hu₁]
    exact inside_hole₂_subset P
  have hC₂ : range (P.cuff₂.arc true) ∪ range (P.cuff₂.arc false) = P.C₂ :=
    (union_comm _ _).trans P.cuff₂.union_eq
  obtain ⟨b, hj₂, hd₂, hu₂⟩ := excise_from_pair J₁ (P.cuff₂.arc false) (P.cuff₂.arc true)
    hj₁ hd₁ P.cuff₂.isJordanCurve hC₂ hloc₂ (P.cuff₂.injective false) (P.cuff₂.injective true)
    (fun _ _ h => Or.inr (Or.inr (Or.inr h)))
    (fun s => secondArc₂_disjoint_trace P s (if s = a then true else false))
  let J₂ (s : Bool) := P.walkTrace s (if s = a then true else false) (if s = b then true else false)
  have htrace₂ (s : Bool) : replace J₁ (P.cuff₂.arc false) (P.cuff₂.arc true) b s = J₂ s := by
    by_cases h : s = b
    · simpa only [replace, J₁, J₂, if_pos h] using
        replace_arc₂ P s (if s = a then true else false)
    · simp [replace, J₁, J₂, h]
  simp only [htrace₂] at hj₂ hd₂ hu₂
  rw [hu₁, sdiff_cuffs_eq P] at hu₂
  have hfalse : J₂ false = P.walkTrace false (!a) (!b) := by
    cases a <;> cases b <;> rfl
  have htrue : J₂ true = P.walkTrace true a b := by
    cases a <;> cases b <;> rfl
  exact ⟨a, b, hfalse ▸ hj₂ false, htrue ▸ hj₂ true,
    by rwa [← hfalse, ← htrue], by rwa [← hfalse, ← htrue]⟩

/-- The two complementary walks bound the two components of the seam
complement, and the chamber closures meet exactly along the closed seams. -/
theorem two_chambers_exhaust (P : PlanarPantSeams) :
    ∃ a b : Bool,
      let J₀ := P.walkTrace false (!a) (!b)
      let J₁ := P.walkTrace true a b
      let U₀ := inside J₀
      let U₁ := inside J₁
      let W := pantInterior P.C₀ P.C₁ P.C₂ \ P.seamTrace
      IsJordanCurve J₀ ∧ IsJordanCurve J₁ ∧
      frontier U₀ = J₀ ∧ frontier U₁ = J₁ ∧
      Disjoint U₀ U₁ ∧ U₀ ∪ U₁ = W ∧
      (∀ z ∈ U₀, connectedComponentIn W z = U₀) ∧
      (∀ z ∈ U₁, connectedComponentIn W z = U₁) ∧
      closure U₀ ∩ closure U₁ = P.seamTrace := by
  obtain ⟨a, b, hj₀, hj₁, hd, hu⟩ := partition_walks P
  have hf₀ := hj₀.frontier_filledHull_sdiff
  have hf₁ := hj₁.frontier_filledHull_sdiff
  have ho₀ := inside_open hj₀
  have ho₁ := inside_open hj₁
  refine ⟨a, b, hj₀, hj₁, hf₀, hf₁, hd, hu, ?_, ?_, ?_⟩
  · exact fun _ hz => component_of_split ho₀ ho₁ hj₀.isConnected_filledHull_sdiff hd hu hz
  · exact fun _ hz => component_of_split ho₁ ho₀ hj₁.isConnected_filledHull_sdiff
      hd.symm ((union_comm _ _).trans hu) hz
  · rw [closure_inter_eq_frontier_inter ho₀ ho₁ hd]
    change frontier (inside (P.walkTrace false (!a) (!b))) ∩
      frontier (inside (P.walkTrace true a b)) = P.seamTrace
    rw [show frontier (inside (P.walkTrace false (!a) (!b))) = _ from hf₀,
      show frontier (inside (P.walkTrace true a b)) = _ from hf₁]
    exact complementary_trace_inter P a b

end Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion
