/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.HexagonRelabel
public import Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.HexagonCongruence

open scoped UpperHalfPlane
open Set
open HyperbolicPolygons.Area (region)
open HyperbolicPolygons.Coordinates HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Uniqueness (corner_step hexagon_unique)
open HyperbolicPants.Gluing (cuffIndex)
open HyperbolicPants.HexagonFaces (mem_side_iff)
open PaperSkeleton.Theta (Lengths permute)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Symmetry.HexagonRelabel

private theorem normal_pairing (H : RightAngledHexagon) (i : Fin 6) (z : ℍ) :
    Real.sinh (H.length (i + 1)) * form (coord z) (H.line i).outward =
      Real.cosh (H.length (i + 1)) * form (coord z) (coord (H.vertex (i + 1))) -
        form (coord z) (coord (H.vertex (i + 1 + 1))) := by
  have h := congrArg (form (coord z)) (corner_step H i).1
  simp only [form_sub_right, form_smul_right] at h
  linarith only [h]

/-- Keep the chosen ambient congruence when transporting the supporting
half-planes. This uses the same corner identity as the piece transport. -/
private theorem normal_pairing_transport {H K : RightAngledHexagon} (f : ℍ ≃ᵢ ℍ)
    (hf : ∀ i, f (H.vertex i) = K.vertex i) (i : Fin 6) (z : ℍ) :
    form (coord (f z)) (K.line i).outward = form (coord z) (H.line i).outward := by
  have hl (j : Fin 6) : K.length j = H.length j := by
    simp only [RightAngledHexagon.length, ← hf, f.dist_eq]
  have h := normal_pairing K i (f z)
  rw [hl] at h
  simp only [form_coord, ← hf, f.dist_eq] at h
  have h' := normal_pairing H i z
  simp only [form_coord] at h'
  apply mul_left_cancel₀ (Real.sinh_pos_iff.mpr (H.length_pos (i + 1))).ne'
  exact h.trans h'.symm

private theorem region_transport {H K : RightAngledHexagon} (f : ℍ ≃ᵢ ℍ)
    (hf : ∀ i, f (H.vertex i) = K.vertex i) (z : ℍ) :
    f z ∈ region K ↔ z ∈ region H := by
  simp only [region, mem_iInter]
  change (∀ i, form (coord (f z)) (K.line i).outward ≤ 0) ↔
    (∀ i, form (coord z) (H.line i).outward ≤ 0)
  simp only [normal_pairing_transport f hf]

private theorem side_transport {H K : RightAngledHexagon} (f : ℍ ≃ᵢ ℍ)
    (hf : ∀ i, f (H.vertex i) = K.vertex i) (i : Fin 6) (z : ℍ) :
    f z ∈ K.side i ↔ z ∈ H.side i := by
  rw [mem_side_iff K i (f z), mem_side_iff H i z, region_transport f hf]
  change (_ ∧ form (coord (f z)) (K.line i).outward = 0) ↔
    (_ ∧ form (coord z) (H.line i).outward = 0)
  rw [normal_pairing_transport f hf]

private theorem permuted_lengths (l : Lengths) (σ : Equiv.Perm (Fin 3))
    (a : Fin 3) (backwards : Bool) (ha : ∀ i, cuffLabel a backwards i = σ i) (i : Fin 3) :
    (relabel (thetaHexagon l) a backwards).length (cuffIndex i) =
      (thetaHexagon (permute l σ)).length (cuffIndex i) := by
  rw [relabel_length, sideIndex_cuff, ha]
  exact (HyperbolicPants.Lengths.hexagon_length l.val l.property (σ i)).trans
    (HyperbolicPants.Lengths.hexagon_length (permute l σ).val (permute l σ).property i).symm

/-- The ambient isometry maps the cuff-permuted hexagon to the chosen
target hexagon, retaining the marked vertices and all six labelled sides. -/
theorem exists_permuted_hexagon (l : Lengths) (σ : Equiv.Perm (Fin 3)) :
    ∃ (a : Fin 3) (backwards : Bool) (f : ℍ ≃ᵢ ℍ),
      (∀ i, cuffLabel a backwards i = σ i) ∧
      (∀ j, f ((thetaHexagon l).vertex (vertexIndex a backwards j)) =
        (thetaHexagon (permute l σ)).vertex j) ∧
      (∀ z, f z ∈ region (thetaHexagon (permute l σ)) ↔ z ∈ region (thetaHexagon l)) ∧
      (∀ j z, f z ∈ (thetaHexagon (permute l σ)).side j ↔
        z ∈ (thetaHexagon l).side (sideIndex a backwards j)) := by
  obtain ⟨a, backwards, ha⟩ := exists_cuffLabel σ
  have hl := permuted_lengths l σ a backwards ha
  obtain ⟨f, hf⟩ := hexagon_unique (relabel (thetaHexagon l) a backwards)
    (thetaHexagon (permute l σ)) (hl 0) (hl 1) (hl 2)
  refine ⟨a, backwards, f, ha, ?_, ?_, ?_⟩
  · intro j
    rw [← relabel_vertex]
    exact hf j
  · exact fun z => (region_transport f hf z).trans (mem_relabel_region _ _ _ z)
  · exact fun j z => (side_transport f hf j z).trans (mem_relabel_side _ _ _ j z)

end Bolza.ThetaFamily.Symmetry.HexagonCongruence
