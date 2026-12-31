/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasCuffRawPiece
public import Bolza.ThetaFamily.DoubleAtlasCuffRawFoot

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasCuffNormalize

open scoped UpperHalfPlane MatrixGroups
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasCuffAxis ThetaFamily.DoubleAtlasRawHalf
open ThetaFamily.DoubleAtlasCuffRawPiece ThetaFamily.DoubleAtlasCuffRawFoot
open ThetaFamily.DoubleAtlasCuffMotion ThetaFamily.DoubleAtlasMarkedHalf ThetaFamily.DoubleAtlasPieceCoordinates
open ThinPartUniformizingAction (nativeSL2)

variable {H : RightAngledHexagon} {j : Fin 3}

private theorem raw_fundamental (A : CuffAxis H j) (s : ℝ) (h₀ : 0 ≤ s) (hP : s < period H j) :
    ∃ D : RawHalf H j A.G s, RawPieces D := by
  rcases eq_or_lt_of_le h₀ with h | h
  · rw [← h]
    exact raw_start_foot_pieces A
  · rcases lt_trichotomy s (H.length (cuffIndex j)) with hlt | heq | hgt
    · exact raw_left_half_pieces A s h hlt
    · rw [heq]
      exact raw_finish_foot_pieces A
    · exact raw_right_half_pieces A s hgt hP

private theorem coe_sub_period (ℓ a : ℝ) (n : ℤ) :
    ((a - (n : ℝ) * ℓ : ℝ) : AddCircle ℓ) = (a : AddCircle ℓ) := by
  have hz : (((n : ℝ) * ℓ : ℝ) : AddCircle ℓ) = 0 :=
    (AddCircle.coe_eq_zero_iff ℓ).mpr ⟨n, by rw [zsmul_eq_mul]⟩
  rw [AddCircle.coe_sub, hz, sub_zero]

private theorem raw_translate (A : CuffAxis H j) (s : ℝ) (n : ℤ)
    (D : RawHalf H j A.G (s - (n : ℝ) * period H j)) (hD : RawPieces D) :
    ∃ B : RawHalf H j A.G s, RawPieces B := by
  let ℓ := period H j
  let d := (n : ℝ) * ℓ
  let v := s - d
  let L := H.line (cuffIndex j)
  have hperiod (x : ℝ) : cuffParam H j ((x-d : ℝ) : AddCircle ℓ) = cuffParam H j x :=
    congrArg (cuffParam H j) (coe_sub_period ℓ x n)
  obtain ⟨a, hab, has⟩ := line_shift L A.G A.iso A.carrier d
  have hc : nativeSL2 a (A.G v) = A.G s := by
    rw [hab]
    congr 1
    dsimp [v]
    ring
  have hplane (w : ℍ) : w ∈ L.halfPlane ↔ nativeSL2 a w ∈ L.halfPlane := by
    change form (coord w) L.outward ≤ 0 ↔ form (coord (nativeSL2 a w)) L.outward ≤ 0
    rw [has]
  let E := D.chart.trans (half_transport L (A.G v) (A.G s) D.radius (nativeSL2 a) hc hplane)
  have hpieces : PieceCoordinates H (ball (cuffParam H j v) D.radius) (fun x => (E x).val) := by
    change PieceCoordinates H (ball (cuffParam H j v) D.radius)
      (fun x => nativeSL2 a (D.chart x).val)
    exact postcompose_pieceCoordinates hD a
  refine raw_of_half_pieces A s (cuffParam H j v) (A.G s) D.radius (hperiod s).symm
    rfl D.radius_pos E ?_ hpieces
  obtain ⟨η, hη, ht⟩ := D.local_trace
  refine ⟨η, hη, fun x hx h => ?_⟩
  have hx' : |(x-d)-v| < η := by
    rw [show (x-d)-v = x-s by dsimp [v]; ring]
    exact hx
  have hmem : cuffParam H j ((x-d : ℝ) : AddCircle ℓ) ∈ ball (cuffParam H j v) D.radius :=
    (hperiod x).symm ▸ h
  have he : (⟨cuffParam H j x, h⟩ : ball (cuffParam H j v) D.radius) =
      ⟨cuffParam H j ((x-d : ℝ) : AddCircle ℓ), hmem⟩ := Subtype.ext (hperiod x).symm
  change nativeSL2 a (D.chart ⟨cuffParam H j x, h⟩).val = A.G x
  rw [he, ht (x-d) hx' hmem, hab]
  congr 1
  ring

/-- Every real representative of the marked cuff has a chart normalized
to the same complete oriented supporting line. -/
theorem cuff_raw_half_pieces (A : CuffAxis H j) (s : ℝ) :
    ∃ D : RawHalf H j A.G s, RawPieces D := by
  let ℓ := period H j
  have hℓ : 0 < ℓ := period_pos H j
  let n : ℤ := ⌊s/ℓ⌋
  let v := s - (n : ℝ)*ℓ
  have hv : v = ℓ * Int.fract (s/ℓ) := by
    change s - (⌊s/ℓ⌋ : ℝ)*ℓ = ℓ * (s/ℓ - (⌊s/ℓ⌋ : ℝ))
    field_simp [hℓ.ne'] <;> ring
  have h₀ : 0 ≤ v := by rw [hv]; exact mul_nonneg hℓ.le (Int.fract_nonneg _)
  have h₁ : v < ℓ := by
    rw [hv]
    exact mul_lt_of_lt_one_right hℓ (Int.fract_lt_one _)
  obtain ⟨D, hD⟩ := raw_fundamental A v h₀ h₁
  exact raw_translate A s n D hD

theorem cuff_raw_half (A : CuffAxis H j) (s : ℝ) : Nonempty (RawHalf H j A.G s) := by
  obtain ⟨D, _⟩ := cuff_raw_half_pieces A s
  exact ⟨D⟩

/-- The oriented piece formulas persist on all sufficiently small marked
cuff half-disks. -/
theorem cuff_marked_half_pieces (A : CuffAxis H j) (s : ℝ) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ → ∃ D : MarkedHalf H j A.G s r, MarkedPieces D := by
  obtain ⟨D, hD⟩ := cuff_raw_half_pieces A s
  obtain ⟨δ, hδ, h⟩ := rawHalf_marked_pieces D A.carrier
  refine ⟨δ, hδ, fun r hr hle => ?_⟩
  obtain ⟨E, hE⟩ := h r hr hle
  exact ⟨E, hE hD⟩

theorem cuff_marked_half (A : CuffAxis H j) (s : ℝ) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ → Nonempty (MarkedHalf H j A.G s r) := by
  obtain ⟨D⟩ := cuff_raw_half A s
  exact rawHalf_marked D A.carrier

end Bolza.ThetaFamily.DoubleAtlasCuffNormalize
