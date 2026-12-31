/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.CuffCircle

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasCuffArclength

open scoped UpperHalfPlane
open Set
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines
open HyperbolicPants.Gluing HyperbolicPants.CuffPath HyperbolicPants.CuffGeodesic
open ThetaFamily.CuffCircle

private theorem orient_axis (L : GeodesicLine) (p q : ℍ)
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    ∃ G : ℝ → ℍ, Isometry G ∧ range G = L.carrier ∧ G 0 = p ∧ G (dist p q) = q := by
  obtain ⟨F, hF, _, hRange, _⟩ := geodesicLine_parametrization L
  have hp' : p ∈ range F := hRange.symm ▸ hp
  have hq' : q ∈ range F := hRange.symm ▸ hq
  obtain ⟨a, rfl⟩ := hp'
  obtain ⟨b, rfl⟩ := hq'
  by_cases hab : a ≤ b
  · refine ⟨fun s => F (a + s), Isometry.of_dist_eq (fun x y => ?_), ?_, by simp, ?_⟩
    · rw [hF.dist_eq, Real.dist_eq, Real.dist_eq]
      congr 1
      ring
    · rw [← hRange]
      apply Subset.antisymm
      · rintro _ ⟨s, rfl⟩
        exact mem_range_self (a + s)
      · rintro _ ⟨s, rfl⟩
        exact ⟨s - a, congrArg F (by ring)⟩
    · rw [hF.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)]
      congr 1
      ring
  · refine ⟨fun s => F (a - s), Isometry.of_dist_eq (fun x y => ?_), ?_, by simp, ?_⟩
    · rw [hF.dist_eq, Real.dist_eq, Real.dist_eq,
        show a - x - (a - y) = -(x - y) by ring, abs_neg]
    · rw [← hRange]
      apply Subset.antisymm
      · rintro _ ⟨s, rfl⟩
        exact mem_range_self (a - s)
      · rintro _ ⟨s, rfl⟩
        exact ⟨a - s, congrArg F (by ring)⟩
    · rw [hF.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hab))]
      congr 1
      ring

/-- Oriented arclength on the first half of the cuff extends to a
unit-speed parametrization of its whole supporting geodesic. -/
theorem half_cuff_axis (H : RightAngledHexagon) (i : Fin 3) :
    ∃ G : ℝ → ℍ, Isometry G ∧ range G = (H.line (cuffIndex i)).carrier ∧
      ∀ u : unitInterval, G (H.length (cuffIndex i) * (u : ℝ)) = (half H i u).val := by
  let L := H.line (cuffIndex i)
  let d := H.length (cuffIndex i)
  obtain ⟨G, hG, hL, h₀, h₁⟩ := orient_axis L (start H i).val (finish H i).val
    (H.start_mem (cuffIndex i)) (H.end_mem (cuffIndex i))
  change G d = (finish H i).val at h₁
  have hstart₀ : G 0 = (half H i 0).val :=
    h₀.trans (congrArg (fun p : Piece H => p.val) (half H i).source).symm
  have hfinish₁ : G d = (half H i 1).val :=
    h₁.trans (congrArg (fun p : Piece H => p.val) (half H i).target).symm
  refine ⟨G, hG, hL, fun u => ?_⟩
  have hu : (half H i u).val ∈ range G := by
    rw [hL]
    exact H.side_subset_line (cuffIndex i) (half_mem_side H i u)
  obtain ⟨x, hx⟩ := hu
  have hstart : dist (G x) (G 0) = d * (u : ℝ) := by
    rw [hx, hstart₀]
    change dist (half H i u) (half H i 0) = d * (u : ℝ)
    rw [half_dist]
    change d * |(u : ℝ) - 0| = _
    rw [sub_zero, abs_of_nonneg u.property.1]
  have hfinish : dist (G x) (G d) = d * (1 - (u : ℝ)) := by
    rw [hx, hfinish₁]
    change dist (half H i u) (half H i 1) = d * (1 - (u : ℝ))
    rw [half_dist]
    change d * |(u : ℝ) - 1| = _
    rw [abs_of_nonpos (sub_nonpos.mpr u.property.2), neg_sub]
  rw [hG.dist_eq, Real.dist_eq, sub_zero] at hstart
  rw [hG.dist_eq, Real.dist_eq] at hfinish
  have he : x = d * (u : ℝ) := by
    have hle := le_abs_self x
    have hge := neg_le_abs (x - d)
    nlinarith only [hstart, hfinish, hle, hge]
  exact (congrArg G he.symm).trans hx

/-- The first piece uses the same origin and increasing arclength as
the marked boundary circle. -/
theorem cuffParam_left_half (H : RightAngledHexagon) (i : Fin 3) (u : unitInterval) :
    cuffParam H i ((H.length (cuffIndex i) * (u : ℝ) : ℝ) : AddCircle (period H i)) =
      left H (half H i u) := by
  let w : unitInterval := ⟨(u : ℝ) / 2, by constructor <;> linarith [u.property.1, u.property.2]⟩
  have hw : (w : ℝ) ≤ 1 / 2 := by
    change (u : ℝ) / 2 ≤ 1 / 2
    linarith [u.property.2]
  have hq : H.length (cuffIndex i) * (u : ℝ) / period H i = (w : ℝ) := by
    change H.length (cuffIndex i) * (u : ℝ) / (2 * H.length (cuffIndex i)) = (u : ℝ) / 2
    field_simp [(H.length_pos (cuffIndex i)).ne'] <;> ring
  have he : leftParameter w hw = u := by
    apply Subtype.ext
    change 2 * ((u : ℝ) / 2) = (u : ℝ)
    ring
  rw [cuffParam_coe, hq, periodicCuff_eq, cuff_apply_left H i w hw, he] <;> rfl

/-- On the second piece the marked cuff traverses the same side in reverse,
starting at the far seam foot. -/
theorem cuffParam_right_half (H : RightAngledHexagon) (i : Fin 3) (u : unitInterval) :
    cuffParam H i ((period H i - H.length (cuffIndex i) * (u : ℝ) : ℝ) :
      AddCircle (period H i)) = right H (half H i u) := by
  let w : unitInterval :=
    ⟨1 - (u : ℝ) / 2, by constructor <;> linarith [u.property.1, u.property.2]⟩
  have hw : 1 / 2 ≤ (w : ℝ) := by
    change 1 / 2 ≤ 1 - (u : ℝ) / 2
    linarith [u.property.2]
  have hq : (period H i - H.length (cuffIndex i) * (u : ℝ)) / period H i = (w : ℝ) := by
    change (2 * H.length (cuffIndex i) - H.length (cuffIndex i) * (u : ℝ)) /
      (2 * H.length (cuffIndex i)) = 1 - (u : ℝ) / 2
    field_simp [(H.length_pos (cuffIndex i)).ne'] <;> ring
  have he : unitInterval.symm (rightParameter w hw) = u := by
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq]
    change 1 - (2 * (1 - (u : ℝ) / 2) - 1) = (u : ℝ)
    ring
  rw [cuffParam_coe, hq, periodicCuff_eq, cuff_apply_right H i w hw]
  change right H (half H i (unitInterval.symm (rightParameter w hw))) = _
  rw [he]

end Bolza.ThetaFamily.DoubleAtlasCuffArclength
