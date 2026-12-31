/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.Segments
public import Bolza.PaperSkeleton.MetricPants.DeckSeamLocalFiniteness
import Bolza.ThetaFamily.Dumbbell.DistortionSubdivision

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthSeamLipschitz

open Set PaperSkeleton.Model
open PaperSkeleton.MetricPants.DeckSeamLocalFiniteness
open ThetaFamily.Dumbbell.DistortionSubdivision (endpoints_of_closed_cover)
open scoped UpperHalfPlane unitInterval

/-- A continuous comparison which has the same Lipschitz bound on each
closed tile has that bound on the entire native cover. The compact image
of a joining segment meets only finitely many tiles. -/
theorem lipschitz_of_tile_bounds {ι : Type*} {Y : Type*} [PseudoMetricSpace Y]
    (T : ι → Set ℍ) (hT : ∀ i, IsClosed (T i)) (hfinite : LocallyFinite T)
    (hcover : ∀ z, ∃ i, z ∈ T i)
    {K : NNReal} {f : ℍ → Y} (hf : Continuous f)
    (hl : ∀ i, LipschitzOnWith K f (T i)) : LipschitzWith K f := by
  classical
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨γ, h₀, h₁, _, hd⟩ := HyperbolicPants.Segments.exists_segment x y
  have hγ : Continuous γ := by
    let C : NNReal := ⟨dist x y, dist_nonneg⟩
    apply (LipschitzWith.of_dist_le_mul (K := C) ?_).continuous
    intro s t
    exact (hd s t).le
  let J := {i | (T i ∩ range γ).Nonempty}
  letI : Fintype J := (hfinite.finite_nonempty_inter_compact (isCompact_range hγ)).fintype
  let S (j : J) : Set unitInterval := γ ⁻¹' T j.val
  have hS (j : J) : IsClosed (S j) := (hT j.val).preimage hγ
  have hc (s : unitInterval) : ∃ j, s ∈ S j := by
    obtain ⟨i, hi⟩ := hcover (γ s)
    exact ⟨⟨i, ⟨γ s, hi, mem_range_self s⟩⟩, hi⟩
  have hb (j : J) (s : unitInterval) (hs : s ∈ S j) (t : unitInterval) (ht : t ∈ S j) :
      dist ((f ∘ γ) s) ((f ∘ γ) t) ≤ ((K : ℝ) * dist x y) * |(s : ℝ) - t| := by
    calc
      _ ≤ (K : ℝ) * dist (γ s) (γ t) := (hl j.val).dist_le_mul _ hs _ ht
      _ = _ := by rw [hd, mul_assoc]
  simpa only [Function.comp_apply, h₀, h₁] using
    endpoints_of_closed_cover (f ∘ γ) (hf.comp hγ) ((K : ℝ) * dist x y)
      (mul_nonneg K.coe_nonneg dist_nonneg) S hS hc hb

/-- The finite collection of compact tiles on a fundamental domain gives
a locally finite closed cover after taking its deck translates. -/
theorem lipschitz_of_deck_tiles {ι : Type*} [Finite ι] {Y : Type*} [PseudoMetricSpace Y]
    (X : Surface) (G : Subgroup X.group) (T : ι → Set ℍ) (hT : ∀ i, IsCompact (T i))
    (hcover : ∀ z, ∃ j, z ∈ translateFamily X G T j)
    {K : NNReal} {f : ℍ → Y} (hf : Continuous f)
    (hl : ∀ j, LipschitzOnWith K f (translateFamily X G T j)) : LipschitzWith K f :=
  lipschitz_of_tile_bounds (translateFamily X G T)
    (fun j => ((hT j.1).image (j.2.val : ℍ ≃ᵢ ℍ).continuous).isClosed)
    (deck_seams_locallyFinite X G T hT) hcover hf hl

end Bolza.PaperSkeleton.IntegratedChart.LengthSeamLipschitz

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthSeamLipschitz.lipschitz_of_tile_bounds
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthSeamLipschitz.lipschitz_of_deck_tiles
