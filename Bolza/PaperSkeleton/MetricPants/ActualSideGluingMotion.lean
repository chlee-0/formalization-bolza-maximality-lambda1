/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.HexagonTransport
public import Bolza.HyperbolicPolygons.Uniqueness
public import Bolza.ThetaFamily.DoubleAtlasBall
public import Bolza.ThetaFamily.ReflectionNormal
import Bolza.ThinPartNativeClassification
import Bolza.ThetaFamily.DoubleAtlasTransition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualSideGluingMotion

open Set HyperbolicPolygons.Coordinates HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Area HyperbolicPolygons.Lines HyperbolicPolygons.Uniqueness
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open ThetaFamily.DoubleAtlasBall ThetaFamily.Reflection ThetaFamily.ReflectionNormal
open ThinPartUniformizingAction (nativeSL2)
open scoped UpperHalfPlane MatrixGroups

/-- Transport an ambient line score by the vertex-labelled motion. -/
theorem score_transport (H K : RightAngledHexagon) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m (H.vertex j) = K.vertex j) (i : Fin 6) (w : ℍ) :
    form (coord (m w)) (K.line i).outward = form (coord w) (H.line i).outward := by
  have hlen (j : Fin 6) : K.length j = H.length j := by
    simp only [RightAngledHexagon.length, ← hm, m.dist_eq]
  have hH := congrArg (form (coord w)) (corner_step H i).1
  have hK := congrArg (form (coord (m w))) (corner_step K i).1
  simp only [form_sub_right, form_smul_right, form_coord] at hH hK
  simp only [hlen, ← hm (i + 1 + 1), ← hm (i + 1), m.dist_eq] at hK
  apply mul_left_cancel₀ (Real.sinh_pos_iff.mpr (H.length_pos (i + 1))).ne'
  linarith only [hH, hK]

theorem mem_region_transport (H K : RightAngledHexagon) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m (H.vertex j) = K.vertex j) (w : ℍ) :
    m w ∈ region K ↔ w ∈ region H := by
  simp only [region, mem_iInter]
  change (∀ i, form (coord (m w)) (K.line i).outward ≤ 0) ↔
    (∀ i, form (coord w) (H.line i).outward ≤ 0)
  simp only [score_transport H K m hm]

theorem mem_side_transport (H K : RightAngledHexagon) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m (H.vertex j) = K.vertex j) (i : Fin 6) (w : ℍ) :
    m w ∈ K.side i ↔ w ∈ H.side i := by
  rw [mem_side_iff K i, mem_side_iff H i, mem_region_transport H K m hm]
  change (_ ∧ form (coord (m w)) (K.line i).outward = 0) ↔
    (_ ∧ form (coord w) (H.line i).outward = 0)
  rw [score_transport H K m hm]

def pieceMotion (H K : RightAngledHexagon) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m (H.vertex j) = K.vertex j) : Piece H ≃ᵢ Piece K where
  toEquiv :=
    { toFun := fun p => ⟨m p.val, (mem_region_transport H K m hm _).mpr p.property⟩
      invFun := fun p => ⟨m.symm p.val, (mem_region_transport H K m hm _).mp
        (by rw [m.apply_symm_apply]; exact p.property)⟩
      left_inv := fun p => Subtype.ext (m.symm_apply_apply p.val)
      right_inv := fun p => Subtype.ext (m.apply_symm_apply p.val) }
  isometry_toFun := Isometry.of_dist_eq fun p q => m.dist_eq p.val q.val

theorem pieceMotion_apply (H K : RightAngledHexagon) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m (H.vertex j) = K.vertex j) (p : Piece H) :
    (pieceMotion H K m hm p).val = m p.val := rfl

/-- Reuse the native classification with the exact flag in the model atlas. -/
theorem exists_signed_motion (m : ℍ ≃ᵢ ℍ) :
    ∃ (a : SL(2, ℝ)) (r : Bool), m = nativeSL2 a * pieceOrientation r := by
  obtain ⟨a, h | h⟩ := ThinPartNativeClassification.classification m
  · exact ⟨a, false, IsometryEquiv.ext fun w => by simpa [pieceOrientation] using h w⟩
  · refine ⟨a, true, IsometryEquiv.ext fun w => ?_⟩
    exact h w

/-- Fixing two distinct points of a seam leaves identity or reflection
in its supporting line. -/
theorem fixing_two_on_line (L : GeodesicLine) (g : ℍ ≃ᵢ ℍ) {p q : ℍ}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) (hne : p ≠ q)
    (hgp : g p = p) (hgq : g q = q) : g = 1 ∨ g = reflect L := by
  obtain ⟨a, r, hg⟩ := exists_signed_motion g
  cases r
  · left
    have he : g = nativeSL2 a := by simpa [pieceOrientation] using hg
    have h := ThetaFamily.DoubleAtlasTransition.positive_agree_two a 1 hne
      (by rw [← he, hgp, nativeSL2.map_one]; rfl)
      (by rw [← he, hgq, nativeSL2.map_one]; rfl)
    rw [he, h, nativeSL2.map_one]
  · right
    have hP : nativeSL2 a (conjugation p) = nativeSL2 (reflectionMatrix L) (conjugation p) := by
      have h : g p = reflect L p := hgp.trans (reflect_fixed L hp).symm
      simpa only [hg, pieceOrientation, reflect, IsometryEquiv.mul_apply] using h
    have hQ : nativeSL2 a (conjugation q) = nativeSL2 (reflectionMatrix L) (conjugation q) := by
      have h : g q = reflect L q := hgq.trans (reflect_fixed L hq).symm
      simpa only [hg, pieceOrientation, reflect, IsometryEquiv.mul_apply] using h
    rw [hg, pieceOrientation, reflect,
      ThetaFamily.DoubleAtlasTransition.positive_agree_two _ _ (conjugation.injective.ne hne) hP hQ]

end Bolza.PaperSkeleton.MetricPants.ActualSideGluingMotion
