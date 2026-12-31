/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasCuffAxis
public import Bolza.ThetaFamily.DoubleAtlasCuffSeam

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasCuffRawFoot

open scoped UpperHalfPlane
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle ThetaFamily.Reflection
open ThetaFamily.DoubleAtlasCuffArclength ThetaFamily.DoubleAtlasCuffFoot
open ThetaFamily.DoubleAtlasCuffCases ThetaFamily.DoubleAtlasCuffAxis
open ThetaFamily.DoubleAtlasCuffSeam ThetaFamily.DoubleAtlasRawHalf ThetaFamily.DoubleAtlasPieceCoordinates

variable {H : RightAngledHexagon} {j : Fin 3}

private theorem trace_of_rep {p : Pants H} {z : ℍ} {R : ℝ} {L : GeodesicLine}
    (E : ball p R ≃ᵢ ↥(ball z R ∩ L.halfPlane)) {q q' : Pants H}
    (h : q ∈ ball p R) (he : q = q') :
    (E ⟨q, h⟩).val = (E ⟨q', he ▸ h⟩).val :=
  congrArg (fun x => (E x).val) (Subtype.ext he)

theorem raw_start_foot_pieces (A : CuffAxis H j) : ∃ D : RawHalf H j A.G 0, RawPieces D := by
  let d := H.length (cuffIndex j)
  let p := start H j
  have hp : cuffParam H j ((0 : ℝ) : AddCircle (period H j)) = left H p := by
    have he := cuffParam_left_half H j 0
    change cuffParam H j ((d * 0 : ℝ) : AddCircle (period H j)) = left H (half H j 0) at he
    rw [mul_zero, (half H j).source] at he
    exact he
  have hs := start_foot_active H j
  obtain ⟨R, hR, E, EL, ER⟩ := seam_cuff_half_ball H (j-1) j p hs.1
    (H.start_mem (cuffIndex j)) hs.2.1 hs.2.2
  refine raw_of_half_pieces A 0 (left H p) p.val R hp (axis_start A) hR E ?_
    (reflected_pieceCoordinates (H.line (seamIndex (j - 1))) EL ER)
  refine ⟨d, H.length_pos _, ?_⟩
  intro a ha h
  have ha' := abs_lt.mp (show |a| < d by simpa only [sub_zero] using ha)
  rcases le_total 0 a with hpos | hneg
  · obtain ⟨u, hu⟩ := half_parameter H j a hpos ha'.2.le
    have he : cuffParam H j a = left H (half H j u) := by
      simpa only [hu] using cuffParam_left_half H j u
    exact (trace_of_rep E h he).trans ((EL (half H j u) (he ▸ h)).trans
      ((congrArg A.G hu.symm).trans (A.half u)).symm)
  · obtain ⟨u, hu⟩ := half_parameter H j (-a) (neg_nonneg.mpr hneg) (by linarith [ha'.1])
    have hneg' : -(H.length (cuffIndex j) * (u : ℝ)) = a :=
      (congrArg (fun x : ℝ => -x) hu).trans (neg_neg a)
    have he : cuffParam H j a = right H (half H j u) :=
      (congrArg (fun x : ℝ => cuffParam H j (x : AddCircle (period H j))) hneg'.symm).trans
        (cuffParam_negative_half H j u)
    have hG := (reflect_start_half H j A.G A.iso A.carrier A.half u).trans (congrArg A.G hneg')
    exact (trace_of_rep E h he).trans ((ER (half H j u) (he ▸ h)).trans hG)

theorem raw_finish_foot_pieces (A : CuffAxis H j) :
    ∃ D : RawHalf H j A.G (H.length (cuffIndex j)), RawPieces D := by
  let d := H.length (cuffIndex j)
  let ℓ := period H j
  have hℓ : ℓ = 2*d := rfl
  let p := finish H j
  have hp : cuffParam H j d = left H p := by
    have he := cuffParam_left_half H j 1
    change cuffParam H j ((d * 1 : ℝ) : AddCircle (period H j)) = left H (half H j 1) at he
    rw [mul_one, (half H j).target] at he
    exact he
  have hs := finish_foot_active H j
  obtain ⟨R, hR, E, EL, ER⟩ := seam_cuff_half_ball H j j p hs.1
    (H.end_mem (cuffIndex j)) hs.2.1 hs.2.2
  refine raw_of_half_pieces A d (left H p) p.val R hp (axis_finish A) hR E ?_
    (reflected_pieceCoordinates (H.line (seamIndex j)) EL ER)
  refine ⟨d, H.length_pos _, ?_⟩
  intro a ha h
  have ha' := abs_lt.mp ha
  rcases le_total a d with hleft | hright
  · obtain ⟨u, hu⟩ := half_parameter H j a (by linarith [ha'.1]) hleft
    have he : cuffParam H j a = left H (half H j u) := by
      simpa only [hu] using cuffParam_left_half H j u
    exact (trace_of_rep E h he).trans ((EL (half H j u) (he ▸ h)).trans
      ((congrArg A.G hu.symm).trans (A.half u)).symm)
  · obtain ⟨u, hu⟩ := half_parameter H j (ℓ-a) (by linarith [ha'.2]) (by linarith)
    have he : cuffParam H j a = right H (half H j u) := by
      have he := cuffParam_right_half H j u
      rw [hu, sub_sub_self] at he
      exact he
    have hG := reflect_finish_half H j A.G A.iso A.carrier A.half u
    rw [hu, sub_sub_self] at hG
    exact (trace_of_rep E h he).trans ((ER (half H j u) (he ▸ h)).trans hG)

theorem raw_start_foot (A : CuffAxis H j) : Nonempty (RawHalf H j A.G 0) := by
  obtain ⟨D, _⟩ := raw_start_foot_pieces A
  exact ⟨D⟩

theorem raw_finish_foot (A : CuffAxis H j) :
    Nonempty (RawHalf H j A.G (H.length (cuffIndex j))) := by
  obtain ⟨D, _⟩ := raw_finish_foot_pieces A
  exact ⟨D⟩

end Bolza.ThetaFamily.DoubleAtlasCuffRawFoot
