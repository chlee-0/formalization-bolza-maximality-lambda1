/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.Cuffs
public import Bolza.ThetaFamily.Symmetry.HexagonCongruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticHexagon

open scoped UpperHalfPlane
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Coordinates
open HyperbolicPolygons.Area (region)
open HyperbolicPolygons.Uniqueness (cornerFrame corner_step)
open HyperbolicPolygons.Frames
open HyperbolicPants.Gluing (cuffIndex)
open PaperSkeleton.Theta (Lengths permute)
open ThetaFamily.Dumbbell.Cuffs
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Symmetry.HexagonRelabel
open ThetaFamily.Symmetry.HexagonCongruence (exists_permuted_hexagon)

/-- The local cuff permutation fixes the separator and exchanges the loop ends. -/
def cuffFlip : Equiv.Perm (Fin 3) := Equiv.swap 1 2

theorem cuffFlip_label (i : Fin 3) : cuffLabel 0 true i = cuffFlip i := by
  fin_cases i <;> decide +kernel

private theorem reversal_of_labels : ∀ (a : Fin 3) (backwards : Bool),
    cuffLabel a backwards 0 = cuffFlip 0 → cuffLabel a backwards 1 = cuffFlip 1 →
    a = 0 ∧ backwards = true := by decide +kernel

theorem pantsLengthIndex_flip (b : Bool) (i : Fin 3) :
    pantsLengthIndex b (cuffFlip i) = pantsLengthIndex b i := by
  cases b <;> fin_cases i <;> decide +kernel

private theorem permute_pantsLengths (l : Lengths) (b : Bool) :
    permute (pantsLengths l b) cuffFlip = pantsLengths l b := by
  apply Subtype.ext
  funext i
  exact congrArg l.val (pantsLengthIndex_flip b i)

private theorem normal_pairing_eq_of_vertex_pairing_eq (H : RightAngledHexagon)
    {p q : ℍ} (h : ∀ i, form (coord p) (coord (H.vertex i)) =
      form (coord q) (coord (H.vertex i))) (i : Fin 6) :
    form (coord p) (H.line i).outward = form (coord q) (H.line i).outward := by
  have hp := congrArg (form (coord p)) (corner_step H i).1
  have hq := congrArg (form (coord q)) (corner_step H i).1
  simp only [form_sub_right, form_smul_right] at hp hq
  rw [h, h] at hp
  apply mul_left_cancel₀ (Real.sinh_pos_iff.mpr (H.length_pos (i + 1))).ne'
  linarith only [hp, hq]

private theorem eq_of_vertex_dist (H : RightAngledHexagon) {p q : ℍ}
    (h : ∀ i, dist p (H.vertex i) = dist q (H.vertex i)) : p = q := by
  have hv (i : Fin 6) : form (coord p) (coord (H.vertex i)) =
      form (coord q) (coord (H.vertex i)) := by rw [form_coord, form_coord, h]
  have hn := normal_pairing_eq_of_vertex_pairing_eq H hv
  let F := cornerFrame H 0
  have h₀ : form (coord F.origin) (coord p) = form (coord F.origin) (coord q) := by
    rw [form_comm _ (coord p), form_comm _ (coord q)]
    exact hv (0 + 1)
  have h₁ : form F.first (coord p) = form F.first (coord q) := by
    rw [form_comm _ (coord p), form_comm _ (coord q)]
    exact hn 0
  have h₂ : form F.second (coord p) = form F.second (coord q) := by
    rw [form_comm _ (coord p), form_comm _ (coord q)]
    exact hn (0 + 1)
  apply coord_injective
  rw [F.expand (coord p), F.expand (coord q), h₀, h₁, h₂]

/-- The ambient congruence retains the relabelled vertices and faces. -/
structure HexagonReflection (H : RightAngledHexagon) where
  ambient : ℍ ≃ᵢ ℍ
  vertex : ∀ i, ambient (H.vertex i) = H.vertex (vertexIndex 0 true i)
  region_iff : ∀ z, ambient z ∈ region H ↔ z ∈ region H
  side_iff : ∀ j z, ambient z ∈ H.side j ↔ z ∈ H.side (sideIndex 0 true j)

private theorem vertexIndex_involutive : Function.Involutive (vertexIndex 0 true) := by
  intro i
  fin_cases i <;> decide +kernel

theorem HexagonReflection.involutive {H : RightAngledHexagon} (S : HexagonReflection H) :
    Function.Involutive S.ambient := by
  intro p
  have hfix (i : Fin 6) : S.ambient (S.ambient (H.vertex i)) = H.vertex i := by
    rw [S.vertex i, S.vertex, vertexIndex_involutive]
  apply eq_of_vertex_dist H
  intro i
  calc
    dist (S.ambient (S.ambient p)) (H.vertex i) =
        dist (S.ambient (S.ambient p)) (S.ambient (S.ambient (H.vertex i))) := by rw [hfix]
    _ = dist p (H.vertex i) := (S.ambient.dist_eq _ _).trans (S.ambient.dist_eq _ _)

/-- The marked hexagon congruence for the transposition is a self-map
because the two alternate sides have equal lengths. -/
theorem exists_hexagon_reflection (l : Lengths) (b : Bool) :
    Nonempty (HexagonReflection (hexagon l b)) := by
  let L := pantsLengths l b
  obtain ⟨a, backwards, f, hlabel, hvertex, hregion, hfaces⟩ :=
    exists_permuted_hexagon L cuffFlip
  obtain ⟨rfl, rfl⟩ := reversal_of_labels a backwards (hlabel 0) (hlabel 1)
  have hL : permute L cuffFlip = L := permute_pantsLengths l b
  rw [hL] at hvertex hregion hfaces
  refine ⟨⟨f, fun i => ?_, hregion, hfaces⟩⟩
  have h := hvertex (vertexIndex 0 true i)
  rw [vertexIndex_involutive] at h
  exact h

end Bolza.PaperSkeleton.BersDraft.HyperellipticHexagon
