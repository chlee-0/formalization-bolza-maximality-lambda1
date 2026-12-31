/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.PantsDescent

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.PantsIsometry
open Set Function HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing HyperbolicPants.PantsDescent

private theorem cross_le (H : RightAngledHexagon) (p q : Piece H) (z : seamSet H) :
    dist (left H p) (right H q) ≤ dist p z.val + dist q z.val := by
  calc
    _ ≤ dist (left H p) (left H z.val) + dist (left H z.val) (right H q) :=
      dist_triangle _ _ _
    _ = _ := by
      rw [(left_isometry H).dist_eq, seam_identified H z.val z.property,
        (right_isometry H).dist_eq, dist_comm z.val q]

private theorem cross_eq (H K : RightAngledHexagon) (e : Piece H ≃ᵢ Piece K)
    (he : ∀ p, e p ∈ seamSet K ↔ p ∈ seamSet H) (p q : Piece H) :
    dist (left K (e p)) (right K (e q)) = dist (left H p) (right H q) := by
  apply le_antisymm
  · obtain ⟨z, hz⟩ := dist_across H p q
    let w : seamSet K := ⟨e z.val, (he z.val).mpr z.property⟩
    calc
      _ ≤ dist (e p) w.val + dist (e q) w.val := cross_le K (e p) (e q) w
      _ = _ := by
        change dist (e p) (e z.val) + dist (e q) (e z.val) = _
        rw [e.dist_eq, e.dist_eq, hz]
  · obtain ⟨w, hw⟩ := dist_across K (e p) (e q)
    obtain ⟨z, hz⟩ := e.surjective w.val
    let z' : seamSet H := ⟨z, (he z).mp (hz.symm ▸ w.property)⟩
    calc
      _ ≤ dist p z'.val + dist q z'.val := cross_le H p q z'
      _ = _ := by
        change dist p z + dist q z = _
        rw [← e.dist_eq p z, ← e.dist_eq q z, hz, hw]

private theorem seams_agree (H K : RightAngledHexagon) (e : Piece H ≃ᵢ Piece K)
    (he : ∀ p, e p ∈ seamSet K ↔ p ∈ seamSet H) :
    ∀ p ∈ seamSet H, left K (e p) = right K (e p) :=
  fun p hp => seam_identified K (e p) ((he p).mpr hp)

private def inducedMap (H K : RightAngledHexagon) (e : Piece H ≃ᵢ Piece K)
    (he : ∀ p, e p ∈ seamSet K ↔ p ∈ seamSet H) : Pants H → Pants K :=
  descend H (left K ∘ e) (right K ∘ e) (seams_agree H K e he)

private theorem inducedMap_isometry (H K : RightAngledHexagon) (e : Piece H ≃ᵢ Piece K)
    (he : ∀ p, e p ∈ seamSet K ↔ p ∈ seamSet H) :
    Isometry (inducedMap H K e he) := by
  apply Isometry.of_dist_eq
  have cover (J : RightAngledHexagon) (x : Pants J) :
      x ∈ range (left J) ∨ x ∈ range (right J) := by
    change x ∈ range (left J) ∪ range (right J)
    rw [range_left_union_right]
    exact mem_univ x
  intro x y
  rcases cover H x with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases cover H y with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
    simp only [inducedMap, descend_left, descend_right, comp_apply]
  · rw [(left_isometry K).dist_eq, (left_isometry H).dist_eq, e.dist_eq]
  · exact cross_eq H K e he p q
  · simpa only [dist_comm] using cross_eq H K e he q p
  · rw [(right_isometry K).dist_eq, (right_isometry H).dist_eq, e.dist_eq]

private theorem inducedMap_surjective (H K : RightAngledHexagon) (e : Piece H ≃ᵢ Piece K)
    (he : ∀ p, e p ∈ seamSet K ↔ p ∈ seamSet H) :
    Surjective (inducedMap H K e he) := by
  intro x
  have hx : x ∈ range (left K) ∪ range (right K) := by
    rw [range_left_union_right]
    exact mem_univ x
  rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · obtain ⟨q, rfl⟩ := e.surjective p
    exact ⟨left H q, rfl⟩
  · obtain ⟨q, rfl⟩ := e.surjective p
    exact ⟨right H q, rfl⟩

/-- A piece isometry preserving the seam set gives an isometry of the doubles. -/
@[no_expose] def isometry_of_pieces (H K : RightAngledHexagon) (e : Piece H ≃ᵢ Piece K)
    (he : ∀ p, e p ∈ seamSet K ↔ p ∈ seamSet H) : Pants H ≃ᵢ Pants K :=
  let hi := inducedMap_isometry H K e he
  ⟨Equiv.ofBijective _ ⟨hi.injective, inducedMap_surjective H K e he⟩, hi⟩

end Bolza.HyperbolicPants.PantsIsometry
