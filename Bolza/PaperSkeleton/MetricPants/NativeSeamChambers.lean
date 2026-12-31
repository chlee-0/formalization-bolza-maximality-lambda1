/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.LiftedSupports
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.NativeSeamChambers

open Set Topology HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon HyperbolicPolygons.FanCoordinates
open MetricPants.LiftedSupports ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {ι : Type*}

/-- Remove the complete supporting lines inside the original lifted
piece. An incident seam removes precisely that part of its line. -/
def removedLines (C : Set ℍ) (L : ι → GeodesicLine) : Set ℍ := C \ ⋃ i, (L i).carrier

/-- The intersection of the sides of all seam lines selected by a
point in their complement. -/
def sameSides (C : Set ℍ) (L : ι → GeodesicLine) (z : ℍ) : Set ℍ :=
  {w | w ∈ C ∧ ∀ i, 0 < orientedScore z (L i) (coordinates w)}

private theorem score_continuous (L : GeodesicLine) :
    Continuous (fun w : ℍ => affineScore L (coordinates w)) := by
  have h : Continuous (affineScore L) :=
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).sub continuous_const
  exact h.comp coordinates_continuous

private theorem sign_ne_zero (C : Set ℍ) (L : ι → GeodesicLine) {w : ℍ}
    (hw : w ∈ removedLines C L) (i : ι) :
    affineScore (L i) (coordinates w) ≠ 0 :=
  fun he => hw.2 (mem_iUnion.mpr ⟨i, (carrier_iff_equation (L i) w).mpr he⟩)

theorem sameSides_subset (C : Set ℍ) (L : ι → GeodesicLine) (z : ℍ) :
    sameSides C L z ⊆ removedLines C L := by
  intro w hw
  refine ⟨hw.1, ?_⟩
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  have hp := hw.2 i
  rw [orientedScore, score_eq_zero (L i) hi, mul_zero] at hp
  exact (lt_irrefl (0 : ℝ)) hp

theorem pathPoint_mem_sameSides (C : Set ℍ) (L : ι → GeodesicLine) (z : ℍ)
    (hC : ∀ {u v}, u ∈ C → v ∈ C → ∀ t : unitInterval, pathPoint u v t ∈ C)
    {u v : ℍ} (hu : u ∈ sameSides C L z) (hv : v ∈ sameSides C L z) (t : unitInterval) :
    pathPoint u v t ∈ sameSides C L z := by
  refine ⟨hC hu.1 hv.1 t, fun i => ?_⟩
  have he := orientedScore_affine z (L i) (coordinates u) (coordinates v) t.val
  change orientedScore z (L i) ((1 - t.val) • coordinates u + t.val • coordinates v) = _ at he
  rw [← coordinates_pathPoint u v t] at he
  rw [he]
  rcases t.property.2.lt_or_eq with ht | ht
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) (hu.2 i))
      (mul_nonneg t.property.1 (hv.2 i).le)
  · rw [ht, sub_self, zero_mul, zero_add, one_mul]
    exact hv.2 i

/-- Each lifted seam-complement component is an intersection of strict
half-planes inside the convex lifted piece. -/
theorem component_eq_sameSides (C : Set ℍ) (L : ι → GeodesicLine)
    (hC : ∀ {u v}, u ∈ C → v ∈ C → ∀ t : unitInterval, pathPoint u v t ∈ C)
    {z : ℍ} (hz : z ∈ removedLines C L) :
    connectedComponentIn (removedLines C L) z = sameSides C L z := by
  let E := removedLines C L
  let F := connectedComponentIn E z
  have hF : F ⊆ E := connectedComponentIn_subset E z
  have hzF : z ∈ F := mem_connectedComponentIn hz
  have hzS : z ∈ sameSides C L z :=
    ⟨hz.1, fun i => mul_self_pos.mpr (sign_ne_zero C L hz i)⟩
  refine Subset.antisymm ?_ ?_
  · intro w hw
    refine ⟨(hF hw).1, fun i => ?_⟩
    let f := fun x : ℍ => affineScore (L i) (coordinates x)
    have hf : Continuous f := score_continuous (L i)
    have hne (x : ℍ) (hx : x ∈ F) : f x ≠ 0 := sign_ne_zero C L (hF hx) i
    rcases (isPreconnected_connectedComponentIn : IsPreconnected F).mapsTo_Ioi_or_Iio hf.continuousOn hne with h | h
    · exact mul_pos (h hzF) (h hw)
    · exact mul_pos_of_neg_of_neg (h hzF) (h hw)
  · intro w hw
    let p := pathPoint z w
    have hc : IsPreconnected (range p) := isPreconnected_range (pathPoint_continuous z w)
    have h₀ : p 0 = z := pathPoint_start z w
    have h₁ : p 1 = w := pathPoint_end z w
    refine hc.subset_connectedComponentIn ⟨0, h₀⟩ ?_ ⟨1, h₁⟩
    rintro _ ⟨t, rfl⟩
    exact sameSides_subset C L z (pathPoint_mem_sameSides C L z hC hzS hw t)

theorem removedSegments_eq_removedLines (C : Set ℍ) (L : ι → GeodesicLine)
    (arcs : ι → Set ℍ) (h : ∀ i, C ∩ arcs i = C ∩ (L i).carrier) :
    C \ ⋃ i, arcs i = removedLines C L := by
  ext w
  constructor
  · rintro ⟨hw, havoid⟩
    refine ⟨hw, ?_⟩
    intro he
    obtain ⟨i, hi⟩ := mem_iUnion.mp he
    have hm : w ∈ C ∩ (L i).carrier := ⟨hw, hi⟩
    have hm' : w ∈ C ∩ arcs i := (h i).symm ▸ hm
    exact havoid (mem_iUnion.mpr ⟨i, hm'.2⟩)
  · rintro ⟨hw, havoid⟩
    refine ⟨hw, ?_⟩
    intro he
    obtain ⟨i, hi⟩ := mem_iUnion.mp he
    have hm : w ∈ C ∩ arcs i := ⟨hw, hi⟩
    have hm' : w ∈ C ∩ (L i).carrier := (h i) ▸ hm
    exact havoid (mem_iUnion.mpr ⟨i, hm'.2⟩)

end Bolza.PaperSkeleton.MetricPants.NativeSeamChambers
