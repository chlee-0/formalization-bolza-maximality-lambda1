/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasCuffAxis
public import Bolza.ThetaFamily.DoubleAtlasCuffPiece
import Bolza.ThetaFamily.CuffInjectivity

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasCuffRawPiece

open scoped UpperHalfPlane MatrixGroups
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle ThetaFamily.CuffInjectivity ThetaFamily.Reflection ThetaFamily.ReflectionNormal
open ThetaFamily.DoubleAtlasCuffArclength ThetaFamily.DoubleAtlasCuffFoot
open ThetaFamily.DoubleAtlasBall ThetaFamily.DoubleAtlasGeometry ThetaFamily.DoubleAtlasCuffCases
open ThetaFamily.DoubleAtlasCuffPiece ThetaFamily.DoubleAtlasCuffDistance
open ThetaFamily.DoubleAtlasCuffAxis ThetaFamily.DoubleAtlasRawHalf ThetaFamily.DoubleAtlasPieceCoordinates
open ThinPartUniformizingAction (nativeSL2)

variable {H : RightAngledHexagon} {j : Fin 3}

private theorem strict_half (H : RightAngledHexagon) (j : Fin 3) (u : unitInterval) (x : ℝ)
    (h₀ : 0 < x) (h₁ : x < H.length (cuffIndex j))
    (hu : H.length (cuffIndex j) * (u : ℝ) = x) :
    (half H j u).val ∈ strictOff H {cuffIndex j} := by
  apply cuff_interior_strict H j _ (half_mem_side H j u)
  intro hs
  rcases (half_mem_seam_iff H j u).mp hs with h | h <;> rw [h] at hu
  · change H.length (cuffIndex j) * 0 = x at hu
    linarith
  · change H.length (cuffIndex j) * 1 = x at hu
    linarith

theorem raw_left_half_pieces (A : CuffAxis H j) (s : ℝ)
    (h₀ : 0 < s) (h₁ : s < H.length (cuffIndex j)) : ∃ D : RawHalf H j A.G s, RawPieces D := by
  let d := H.length (cuffIndex j)
  obtain ⟨u, hu⟩ := half_parameter H j s h₀.le h₁.le
  let p := half H j u
  have hp : cuffParam H j s = left H p := by
    simpa only [hu] using cuffParam_left_half H j u
  have hz : A.G s = p.val := by simpa only [hu] using A.half u
  have hc := H.side_subset_line (cuffIndex j) (half_mem_side H j u)
  obtain ⟨R, hR, E, hE, hnot⟩ :=
    cuff_piece_half_ball_one_side H j false p hc (strict_half H j u s h₀ h₁ hu)
  have hpieces : PieceCoordinates H (ball (left H p) R) (fun x => (E x).val) := by
    apply single_pieceCoordinates false 1 _ hnot
    intro q hq
    change (E ⟨left H q, hq⟩).val = nativeSL2 1 (pieceOrientation false q.val)
    rw [nativeSL2.map_one]
    exact hE q hq
  refine raw_of_half_pieces A s (left H p) p.val R hp hz hR E ?_ hpieces
  refine ⟨min s (d-s), lt_min h₀ (sub_pos.mpr h₁), ?_⟩
  intro a ha h
  have ha' := abs_lt.mp ha
  have hnear₀ : -(a-s) < s := by
    linarith only [ha'.1, min_le_left s (d-s)]
  have hnear₁ : a-s < d-s := ha'.2.trans_le (min_le_right _ _)
  obtain ⟨w, hw⟩ := half_parameter H j a (by linarith) (by linarith)
  have he : cuffParam H j a = left H (half H j w) := by
    simpa only [hw] using cuffParam_left_half H j w
  have hm : left H (half H j w) ∈ ball (left H p) R := he ▸ h
  have he' : (⟨cuffParam H j a, h⟩ : ball (left H p) R) =
      ⟨left H (half H j w), hm⟩ := Subtype.ext he
  exact (congrArg (fun x => (E x).val) he').trans
    ((hE (half H j w) hm).trans ((congrArg A.G hw.symm).trans (A.half w)).symm)

theorem raw_right_half_pieces (A : CuffAxis H j) (s : ℝ)
    (h₀ : H.length (cuffIndex j) < s) (h₁ : s < period H j) :
    ∃ D : RawHalf H j A.G s, RawPieces D := by
  let d := H.length (cuffIndex j)
  let ℓ := period H j
  have hℓ : ℓ = 2*d := rfl
  change d < s at h₀
  change s < ℓ at h₁
  have hx₀ : 0 < ℓ-s := sub_pos.mpr h₁
  have hx₁ : ℓ-s < d := by linarith only [hℓ, h₀]
  obtain ⟨u, hu⟩ := half_parameter H j (ℓ-s) hx₀.le hx₁.le
  let p := half H j u
  have hp : cuffParam H j s = right H p := by
    have he := cuffParam_right_half H j u
    rw [hu, sub_sub_self] at he
    exact he
  have hc := H.side_subset_line (cuffIndex j) (half_mem_side H j u)
  obtain ⟨R, hR, E, hE, hnot⟩ :=
    cuff_piece_half_ball_one_side H j true p hc (strict_half H j u (ℓ-s) hx₀ hx₁ hu)
  let f := reflect (H.line (seamIndex j))
  let L := H.line (cuffIndex j)
  have hmove (w : unitInterval) :
      f (half H j w).val = A.G (ℓ - d * (w : ℝ)) :=
    reflect_finish_half H j A.G A.iso A.carrier A.half w
  have hz : f p.val = A.G s := by
    have he := hmove u
    rw [show d * (u : ℝ) = ℓ - s from hu, sub_sub_self] at he
    exact he
  have hplane (v : ℍ) : v ∈ L.halfPlane ↔ f v ∈ L.halfPlane := by
    have law {z : ℍ} (hz : z ∈ L.halfPlane) : f z ∈ L.halfPlane :=
      reflect_perp_halfPlane _ _ (H.right_angle (cuffIndex j)) hz
    exact ⟨law, fun h => by
      have he := law h
      change reflect (H.line (seamIndex j)) (reflect (H.line (seamIndex j)) v) ∈ L.halfPlane at he
      rwa [reflect_involutive] at he⟩
  let E' := E.trans (half_transport L p.val (A.G s) R f hz hplane)
  have hpieces : PieceCoordinates H (ball (right H p) R) (fun x => (E' x).val) := by
    apply single_pieceCoordinates true (reflectionMatrix (H.line (seamIndex j))) _ hnot
    intro q hq
    change f (E ⟨pieceInclusion H true q, hq⟩).val =
      nativeSL2 (reflectionMatrix (H.line (seamIndex j))) (pieceOrientation true q.val)
    calc
      _ = f q.val := congrArg (fun z : ℍ => f z) (hE q hq)
      _ = _ := rfl
  refine raw_of_half_pieces A s (right H p) (A.G s) R hp rfl hR E' ?_ hpieces
  refine ⟨min (s-d) (ℓ-s), lt_min (sub_pos.mpr h₀) hx₀, ?_⟩
  intro a ha h
  have ha' := abs_lt.mp ha
  have hnear₀ : -(a-s) < s-d := by
    linarith only [ha'.1, min_le_left (s-d) (ℓ-s)]
  have hnear₁ : a-s < ℓ-s := ha'.2.trans_le (min_le_right _ _)
  obtain ⟨w, hw⟩ := half_parameter H j (ℓ-a) (by linarith) (by linarith)
  have he : cuffParam H j a = right H (half H j w) := by
    have he := cuffParam_right_half H j w
    rw [hw, sub_sub_self] at he
    exact he
  change f (E ⟨cuffParam H j a, h⟩).val = A.G a
  have hm : right H (half H j w) ∈ ball (right H p) R := he ▸ h
  have he' : (⟨cuffParam H j a, h⟩ : ball (right H p) R) =
      ⟨right H (half H j w), hm⟩ := Subtype.ext he
  have hv : (E ⟨cuffParam H j a, h⟩).val = (half H j w).val :=
    (congrArg (fun x => (E x).val) he').trans (hE (half H j w) hm)
  rw [hv, hmove, show d * (w : ℝ) = ℓ - a from hw, sub_sub_self]

theorem raw_left_half (A : CuffAxis H j) (s : ℝ)
    (h₀ : 0 < s) (h₁ : s < H.length (cuffIndex j)) : Nonempty (RawHalf H j A.G s) := by
  obtain ⟨D, _⟩ := raw_left_half_pieces A s h₀ h₁
  exact ⟨D⟩

theorem raw_right_half (A : CuffAxis H j) (s : ℝ)
    (h₀ : H.length (cuffIndex j) < s) (h₁ : s < period H j) :
    Nonempty (RawHalf H j A.G s) := by
  obtain ⟨D, _⟩ := raw_right_half_pieces A s h₀ h₁
  exact ⟨D⟩

end Bolza.ThetaFamily.DoubleAtlasCuffRawPiece
