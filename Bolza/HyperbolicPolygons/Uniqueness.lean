/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Hexagon
public import Bolza.HyperbolicPolygons.Frames

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.Uniqueness
open scoped UpperHalfPlane
open Coordinates Lines Hexagon Frames Real

def rotate (H : RightAngledHexagon) (k : Fin 6) : RightAngledHexagon where
  vertex := fun i => H.vertex (k + i)
  line := fun i => H.line (k + i)
  start_mem := fun i => H.start_mem (k + i)
  end_mem := fun i => by simpa only [add_assoc] using H.end_mem (k + i)
  right_angle := fun i => by simpa only [add_assoc] using H.right_angle (k + i)
  strict_side := fun i j hij hij' => by
    apply H.strict_side (k + i) (k + j) (fun h => hij (add_left_cancel h))
    exact fun h => hij' (add_left_cancel (h.trans (add_assoc _ _ _)))

theorem rotate_length (H : RightAngledHexagon) (k i : Fin 6) :
    (rotate H k).length i = H.length (k + i) := by
  simp only [RightAngledHexagon.length, rotate, add_assoc]

theorem odd_length_eq (H K : RightAngledHexagon) (i : Fin 6)
    (ha : H.length i = K.length i) (hb : H.length (i + 2) = K.length (i + 2))
    (hc : H.length (i + 4) = K.length (i + 4)) :
    H.length (i + 1) = K.length (i + 1) := by
  have hH := hexagon_cosine (rotate H i)
  have hK := hexagon_cosine (rotate K i)
  simp only [rotate_length, add_zero] at hH hK
  rw [ha, hb, hc] at hH
  have hs : 0 < sinh (K.length i) * sinh (K.length (i + 2)) :=
    mul_pos (sinh_pos_iff.mpr (K.length_pos i)) (sinh_pos_iff.mpr (K.length_pos (i + 2)))
  apply cosh_strictMonoOn.injOn (H.length_pos _).le (K.length_pos _).le
  apply mul_left_cancel₀ (ne_of_gt hs)
  nlinarith only [hH, hK]

theorem lengths_eq (H K : RightAngledHexagon)
    (ha : H.length 0 = K.length 0) (hb : H.length 2 = K.length 2)
    (hc : H.length 4 = K.length 4) (i : Fin 6) : H.length i = K.length i := by
  fin_cases i
  · exact ha
  · exact odd_length_eq H K 0 ha hb hc
  · exact hb
  · exact odd_length_eq H K 2 hb hc ha
  · exact hc
  · exact odd_length_eq H K 4 hc ha hb

def cornerFrame (H : RightAngledHexagon) (i : Fin 6) : Frame where
  origin := H.vertex (i + 1)
  first := (H.line i).outward
  second := (H.line (i + 1)).outward
  first_unit := (H.line i).unit
  second_unit := (H.line (i + 1)).unit
  origin_first := H.end_mem i
  origin_second := H.start_mem (i + 1)
  first_second := H.right_angle i

theorem corner_step (H : RightAngledHexagon) (i : Fin 6) :
    coord (H.vertex (i + 1 + 1)) =
      cosh (H.length (i + 1)) • coord (H.vertex (i + 1)) -
        sinh (H.length (i + 1)) • (H.line i).outward ∧
    (H.line (i + 1 + 1)).outward =
      sinh (H.length (i + 1)) • coord (H.vertex (i + 1)) -
        cosh (H.length (i + 1)) • (H.line i).outward := by
  have h₂ : i + 1 + 1 = i + 2 := add_assoc i 1 1
  have h₂₀ : (2 : Fin 6) ≠ 0 := by decide +kernel
  have h₂₁ : (2 : Fin 6) ≠ 1 := by decide +kernel
  have hs := H.strict_side i (i + 2)
    (fun h => h₂₀ (add_left_cancel (h.trans (add_zero i).symm)))
    (fun h => h₂₁ (add_left_cancel h))
  rw [← h₂] at hs
  have hright : (H.line (i + 1)).Perpendicular (H.line i) :=
    (form_comm _ _).trans (H.right_angle i)
  have h := endpoint_expansion (H.line (i + 1)) (H.line i)
    (H.start_mem (i + 1)) (H.end_mem i) (H.end_mem (i + 1)) hright
  have ht := transverse_sinh (H.line (i + 1)) (H.line i)
    (H.start_mem (i + 1)) (H.end_mem i) (H.end_mem (i + 1)) hright hs
  rw [← form_comm (coord (H.vertex (i + 1 + 1))) (H.line i).outward, ht, neg_smul] at h
  refine ⟨?_, ?_⟩
  · simpa only [RightAngledHexagon.length, sub_eq_add_neg] using h
  · rw [h₂]
    exact (H.side_boost i).2.2

private def Matches (H K : RightAngledHexagon) (F G : Frame) (i : Fin 6) : Prop :=
  F.transport G (coord (H.vertex (i + 1))) = coord (K.vertex (i + 1)) ∧
    F.transport G (H.line i).outward = (K.line i).outward ∧
    F.transport G (H.line (i + 1)).outward = (K.line (i + 1)).outward

private theorem matches_step (H K : RightAngledHexagon) (F G : Frame) (i : Fin 6)
    (hl : H.length (i + 1) = K.length (i + 1)) (h : Matches H K F G i) :
    Matches H K F G (i + 1) := by
  obtain ⟨hp, hM, hL⟩ := h
  obtain ⟨h₁,h₂⟩ := corner_step H i
  obtain ⟨k₁,k₂⟩ := corner_step K i
  refine ⟨?_, hL, ?_⟩
  · rw [h₁, k₁, F.transport_sub_smul, hp, hM, hl]
  · rw [h₂, k₂, F.transport_sub_smul, hp, hM, hl]

/-- Buser 2.4.2 uniqueness. The cosine formula fixes the remaining three
lengths. The successive corner frames then extend to a single isometry of ℍ. -/
theorem hexagon_unique (H K : RightAngledHexagon)
    (ha : H.length 0 = K.length 0) (hb : H.length 2 = K.length 2)
    (hc : H.length 4 = K.length 4) :
    ∃ f : ℍ ≃ᵢ ℍ, ∀ i, f (H.vertex i) = K.vertex i := by
  let F := cornerFrame H 0
  let G := cornerFrame K 0
  have h₀ : Matches H K F G 0 :=
    ⟨F.transport_origin G, F.transport_first G, F.transport_second G⟩
  have advance (i : Fin 6) (h : Matches H K F G i) : Matches H K F G (i + 1) :=
    matches_step H K F G i (lengths_eq H K ha hb hc _) h
  have h₁ : Matches H K F G 1 := advance 0 h₀
  have h₂ : Matches H K F G 2 := advance 1 h₁
  have h₃ : Matches H K F G 3 := advance 2 h₂
  have h₄ : Matches H K F G 4 := advance 3 h₃
  have h₅ : Matches H K F G 5 := advance 4 h₄
  refine ⟨F.isometry G, fun i => coord_injective ?_⟩
  rw [F.coord_isometry]
  fin_cases i
  · exact h₅.1
  · exact h₀.1
  · exact h₁.1
  · exact h₂.1
  · exact h₃.1
  · exact h₄.1

end Bolza.HyperbolicPolygons.Uniqueness
