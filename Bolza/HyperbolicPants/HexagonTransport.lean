/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.HexagonFaces
import Bolza.HyperbolicPolygons.Uniqueness

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.HexagonTransport
open scoped UpperHalfPlane
open Set HyperbolicPolygons.Coordinates HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Area HyperbolicPolygons.Uniqueness
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces

private theorem line_pairing (H : RightAngledHexagon) (i : Fin 6) (z : ℍ) :
    Real.sinh (H.length (i + 1)) * form (coord z) (H.line i).outward =
      Real.cosh (H.length (i + 1)) * form (coord z) (coord (H.vertex (i + 1))) -
        form (coord z) (coord (H.vertex (i + 1 + 1))) := by
  have h := congrArg (form (coord z)) (corner_step H i).1
  simp only [form_sub_right, form_smul_right] at h
  linarith only [h]

private theorem pairing_eq (H K : RightAngledHexagon) (f : ℍ ≃ᵢ ℍ)
    (hf : ∀ i, f (H.vertex i) = K.vertex i) (i : Fin 6) (z : ℍ) :
    form (coord (f z)) (K.line i).outward = form (coord z) (H.line i).outward := by
  have hl (j : Fin 6) : K.length j = H.length j := by
    simp only [RightAngledHexagon.length, ← hf, f.dist_eq]
  have h := line_pairing K i (f z)
  rw [hl] at h
  simp only [form_coord, ← hf, f.dist_eq] at h
  have h' := line_pairing H i z
  simp only [form_coord] at h'
  apply mul_left_cancel₀ (Real.sinh_pos_iff.mpr (H.length_pos (i + 1))).ne'
  exact h.trans h'.symm

private theorem mem_region_iff (H K : RightAngledHexagon) (f : ℍ ≃ᵢ ℍ)
    (hf : ∀ i, f (H.vertex i) = K.vertex i) (z : ℍ) :
    f z ∈ region K ↔ z ∈ region H := by
  simp only [region, mem_iInter]
  change (∀ i, form (coord (f z)) (K.line i).outward ≤ 0) ↔
    (∀ i, form (coord z) (H.line i).outward ≤ 0)
  simp only [pairing_eq H K f hf]

private theorem mem_side_transport_iff (H K : RightAngledHexagon) (f : ℍ ≃ᵢ ℍ)
    (hf : ∀ i, f (H.vertex i) = K.vertex i) (i : Fin 6) (z : ℍ) :
    f z ∈ K.side i ↔ z ∈ H.side i := by
  rw [mem_side_iff K i (f z), mem_side_iff H i z, mem_region_iff H K f hf]
  change (_ ∧ form (coord (f z)) (K.line i).outward = 0) ↔
    (_ ∧ form (coord z) (H.line i).outward = 0)
  rw [pairing_eq H K f hf]

/-- The vertex-matching isometry from hexagon uniqueness restricts to the
closed regions and preserves each labelled side. -/
theorem exists_piece_isometry (H K : RightAngledHexagon)
    (h : ∀ i : Fin 3, H.length (cuffIndex i) = K.length (cuffIndex i)) :
    ∃ e : Piece H ≃ᵢ Piece K, ∀ (i : Fin 6) (p : Piece H),
      (e p).val ∈ K.side i ↔ p.val ∈ H.side i := by
  obtain ⟨f, hf⟩ := hexagon_unique H K (h 0) (h 1) (h 2)
  let e : Piece H ≃ Piece K :=
    { toFun := fun p => ⟨f p.val, (mem_region_iff H K f hf p.val).mpr p.property⟩
      invFun := fun q => ⟨f.symm q.val, (mem_region_iff H K f hf (f.symm q.val)).mp (by
        simpa only [IsometryEquiv.apply_symm_apply] using q.property)⟩
      left_inv := fun p => Subtype.ext (f.symm_apply_apply p.val)
      right_inv := fun q => Subtype.ext (f.apply_symm_apply q.val) }
  exact ⟨⟨e, Isometry.of_dist_eq (fun p q => f.dist_eq p.val q.val)⟩,
    fun i p => mem_side_transport_iff H K f hf i p.val⟩

end Bolza.HyperbolicPants.HexagonTransport
