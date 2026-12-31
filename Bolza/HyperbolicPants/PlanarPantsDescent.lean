/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.PantsDescent
public import Bolza.HyperbolicPants.PlanarHalfDisk

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.PlanarPantsDescent
open Set HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing HyperbolicPants.PantsDescent HyperbolicPants.PlanarPants
open PaperSkeleton.Theta (pantsRegion)

/-- A homeomorphism to the upper planar piece with the specified seam labels
supplies both maps needed for the closed pants gluing. -/
def from_labelled_half (H : RightAngledHexagon) (e : Piece H ≃ₜ upper)
    (he : ∀ (i : Fin 3) (p : Piece H), (e p).val ∈ axisSeam i ↔
      p.val ∈ H.side (seamIndex i)) : Pants H ≃ₜ pantsRegion := by
  have axis (p : Piece H) : (e p).val.2 = 0 ↔ p ∈ seamSet H := by
    rw [mem_axis_iff]
    simp only [seamSet, mem_preimage, seams, mem_iUnion, he]
  apply homeomorph_of_pieces H (upperIn ∘ e) (lowerIn ∘ e)
    (upperIn_continuous.comp e.continuous) (lowerIn_continuous.comp e.continuous)
    (upperIn_injective.comp e.injective) (lowerIn_injective.comp e.injective)
  · intro p q
    change upperIn (e p) = lowerIn (e q) ↔ p = q ∧ p ∈ seamSet H
    rw [upper_eq_lower_iff, e.injective.eq_iff, axis]
  · simpa only [range_comp, e.surjective.range_eq, image_univ] using upper_lower_cover

/-- The labelled rectangle chart is sufficient for the planar gluing.
Straightening the two notches preserves all three seam intervals. -/
def from_labelled_rectangle (H : RightAngledHexagon)
    (e : Piece H ≃ₜ PlanarHalfDisk.rectangle)
    (he : ∀ (i : Fin 3) (p : Piece H), (e p).val ∈ axisSeam i ↔
      p.val ∈ H.side (seamIndex i)) : Pants H ≃ₜ pantsRegion := by
  apply from_labelled_half H (e.trans PlanarHalfDisk.half_rectangle.symm)
  intro i p
  have hs := PlanarHalfDisk.half_rectangle_seam_iff (PlanarHalfDisk.half_rectangle.symm (e p)) i
  rw [PlanarHalfDisk.half_rectangle.apply_symm_apply] at hs
  exact hs.symm.trans (he i p)

end Bolza.HyperbolicPants.PlanarPantsDescent
