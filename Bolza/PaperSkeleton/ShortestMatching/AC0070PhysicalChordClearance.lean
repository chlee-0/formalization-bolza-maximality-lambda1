/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSegments
import Bolza.ThetaFamily.DoubleDecomposition.PantsInterior
import Bolza.ThetaFamily.DoubleCuffs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordClearance

open Set
open scoped UpperHalfPlane
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open ThetaFamily.Reflection (reflect)
open ThetaFamily.ReflectionNormal (coord_reflect reflect_fixed reflect_involutive)
open ThetaFamily.CuffCircle ThetaFamily.DoubleCuffCoverage ThetaFamily.DoubleCuffs
open ThetaFamily.DoubleAtlasGeometry (not_mem_side_of_strict)
open ThinPartFanMeasure (spoke)
open ThinPartNativeHalfspaces (coordinates)
open AC0070PhysicalChordSegments (mem_spoke_iff_mem_interval)

/-- The upstream strict-side theorem on a developed open spoke. -/
def StrictSpokeScore : Prop :=
  ∀ (M : GeodesicLine) {p q z : ℍ},
    affineScore M (coordinates p) ≤ 0 → affineScore M (coordinates q) ≤ 0 →
    (affineScore M (coordinates p) < 0 ∨ affineScore M (coordinates q) < 0) →
    z ∈ spoke p q → z ≠ p → z ≠ q → affineScore M (coordinates z) < 0

private theorem strict_form (S : StrictSpokeScore) (M : GeodesicLine) {p q z : ℍ}
    (hp : form (coord p) M.outward ≤ 0) (hq : form (coord q) M.outward ≤ 0)
    (hs : form (coord p) M.outward < 0 ∨ form (coord q) M.outward < 0)
    (hz : z ∈ spoke p q) (hzp : z ≠ p) (hzq : z ≠ q) :
    form (coord z) M.outward < 0 := by
  have hn (x : ℍ) (hx : form (coord x) M.outward ≤ 0) :
      affineScore M (coordinates x) ≤ 0 := by
    rw [score_eq]
    exact mul_nonpos_of_nonpos_of_nonneg hx (by positivity)
  have ht (x : ℍ) (hx : form (coord x) M.outward < 0) :
      affineScore M (coordinates x) < 0 := by
    rw [score_eq]
    exact mul_neg_of_neg_of_pos hx (by positivity)
  have h := S M (hn p hp) (hn q hq) (hs.imp (ht p) (ht q)) hz hzp hzq
  rw [score_eq] at h
  exact neg_of_mul_neg_left h (by positivity)

private theorem strict_on_other_cuff (H : RightAngledHexagon) {j k : Fin 3}
    (hjk : j ≠ k) (p : Piece H) (hp : p.val ∈ H.side (cuffIndex j)) :
    form (coord p.val) (H.line (cuffIndex k)).outward < 0 := by
  have hm (i : Fin 3) (hi : p.val ∈ H.side (cuffIndex i)) :
      left H p ∈ range (cuffParam H i) := by
    rw [cuffParam_range, cuff_range_pieces]
    exact Or.inl ⟨p, hi, rfl⟩
  refine lt_of_le_of_ne (mem_iInter.mp p.property _) (fun h => ?_)
  exact disjoint_left.mp (cuffParam_disjoint H hjk) (hm j hp)
    (hm k ((mem_side_iff H _ _).mpr ⟨p.property, h⟩))

private theorem strict_from_side_vertices (S : StrictSpokeScore) (H : RightAngledHexagon)
    {j k : Fin 6} {w : ℍ} (hw : w ∈ H.side j)
    (h₀ : j ≠ k) (h₁ : j ≠ k + 1) (h₂ : j + 1 ≠ k) (h₃ : j + 1 ≠ k + 1) :
    form (coord w) (H.line k).outward < 0 := by
  have ha := H.strict_side k j h₀ h₁
  have hb := H.strict_side k (j + 1) h₂ h₃
  by_cases hwp : w = H.vertex j
  · rwa [hwp]
  by_cases hwq : w = H.vertex (j + 1)
  · rwa [hwq]
  exact strict_form S _ ha.le hb.le (Or.inl ha) hw hwp hwq

private theorem reflect_form_of_perpendicular (M N : GeodesicLine) (h : N.Perpendicular M)
    (z : ℍ) : form (coord (reflect M z)) N.outward = form (coord z) N.outward := by
  have hz : form M.outward N.outward = 0 := (form_comm _ _).trans h
  rw [coord_reflect, form_sub_left, form_smul_left, hz, mul_zero, sub_zero]

private theorem next_cuff (i : Fin 3) : cuffIndex (i + 1) = seamIndex i + 1 := by
  fin_cases i <;> decide +kernel

private theorem adjacent_clear (S : StrictSpokeScore) (H : RightAngledHexagon) (i : Fin 3)
    (p q : Piece H) (hp : p.val ∈ H.side (cuffIndex i))
    (hq : q.val ∈ H.side (cuffIndex (i + 1)))
    {z : ℍ} (hz : z ∈ spoke p.val (reflect (H.line (seamIndex i)) q.val))
    (hz₀ : z ≠ p.val) (hz₁ : z ≠ reflect (H.line (seamIndex i)) q.val)
    (k : Fin 3) (hk : k = i ∨ k = i + 1) :
    form (coord z) (H.line (cuffIndex k)).outward < 0 ∧
      form (coord (reflect (H.line (seamIndex i)) z)) (H.line (cuffIndex k)).outward < 0 := by
  let M := H.line (seamIndex i)
  let N := H.line (cuffIndex k)
  have hperp : N.Perpendicular M := by
    rcases hk with hk | hk
    · subst k
      exact H.right_angle (cuffIndex i)
    · subst k
      change (H.line (cuffIndex (i + 1))).Perpendicular M
      rw [next_cuff]
      exact (form_comm _ _).trans (H.right_angle (seamIndex i))
  have hqR := reflect_form_of_perpendicular M N hperp q.val
  have hqR' : form (coord (reflect M q.val)) N.outward ≤ 0 := by
    rw [hqR]
    exact mem_iInter.mp q.property _
  have hs : form (coord p.val) N.outward < 0 ∨ form (coord (reflect M q.val)) N.outward < 0 := by
    by_cases h : k = i
    · right
      rw [hqR]
      exact strict_on_other_cuff H (by subst k; fin_cases i <;> decide +kernel) q hq
    · exact Or.inl (strict_on_other_cuff H (Ne.symm h) p hp)
  have h := strict_form S N (mem_iInter.mp p.property (cuffIndex k)) hqR' hs hz hz₀ hz₁
  exact ⟨h, (reflect_form_of_perpendicular M N hperp z).trans_lt h⟩

private theorem seam_off_third (S : StrictSpokeScore) (H : RightAngledHexagon)
    {i k : Fin 3} (hk : k ≠ i) (hk' : k ≠ i + 1)
    {w : ℍ} (hw : w ∈ H.side (seamIndex i)) :
    form (coord w) (H.line (cuffIndex k)).outward < 0 := by
  apply strict_from_side_vertices S H hw
  all_goals
    fin_cases i <;> fin_cases k <;>
      first | decide +kernel | exact (hk (by decide +kernel)).elim |
        exact (hk' (by decide +kernel)).elim

/-- Strict cuff avoidance in both original hexagons. The proof uses the
same two adjacent cuff supports on either side of the seam reflection. -/
theorem strict_cuffs_of_upstream (S : StrictSpokeScore)
    (H : RightAngledHexagon) (i : Fin 3) (p q : Piece H)
    (hp : p.val ∈ H.side (cuffIndex i)) (hq : q.val ∈ H.side (cuffIndex (i + 1)))
    (F : ℝ → ℍ) (hF : Isometry F) {L s : ℝ} (hs : s ∈ Icc (0 : ℝ) L)
    (h₀ : F 0 = p.val) (h₁ : F L = reflect (H.line (seamIndex i)) q.val)
    (hw : F s ∈ H.side (seamIndex i))
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) L) (k : Fin 3) :
    (v ≤ s → form (coord (F v)) (H.line (cuffIndex k)).outward < 0) ∧
      (s ≤ v → form (coord (reflect (H.line (seamIndex i)) (F v)))
        (H.line (cuffIndex k)).outward < 0) := by
  let R := reflect (H.line (seamIndex i))
  have hwR : R (F s) = F s := reflect_fixed _ (H.side_subset_line _ hw)
  have hfull := (mem_spoke_iff_mem_interval F hF (hs.1.trans hs.2)).mpr ⟨hv.1.le, hv.2.le⟩
  rw [h₀, h₁] at hfull
  by_cases hk : k = i ∨ k = i + 1
  · obtain ⟨hl, hr⟩ := adjacent_clear S H i p q hp hq hfull
      (fun he => hv.1.ne (hF.injective (he.trans h₀.symm)).symm)
      (fun he => hv.2.ne (hF.injective (he.trans h₁.symm))) k hk
    exact ⟨fun _ => hl, fun _ => hr⟩
  have hwk := seam_off_third S H (fun h => hk (Or.inl h)) (fun h => hk (Or.inr h)) hw
  by_cases he : v = s
  · subst v
    refine ⟨fun _ => hwk, fun _ => ?_⟩
    change form (coord (R (F s))) (H.line (cuffIndex k)).outward < 0
    rwa [hwR]
  have hpk := strict_on_other_cuff H (fun h => hk (Or.inl h.symm)) p hp
  have hqk := strict_on_other_cuff H (fun h => hk (Or.inr h.symm)) q hq
  constructor
  · intro hvs
    have hleg := (mem_spoke_iff_mem_interval F hF hs.1).mpr ⟨hv.1.le, hvs⟩
    rw [h₀] at hleg
    exact strict_form S _ hpk.le hwk.le (Or.inl hpk) hleg
      (fun h => hv.1.ne (hF.injective (h.trans h₀.symm)).symm) (fun h => he (hF.injective h))
  · intro hsv
    have hleg := (mem_spoke_iff_mem_interval (R ∘ F) (R.isometry.comp hF) hs.2).mpr
      ⟨hsv, hv.2.le⟩
    change R (F v) ∈ spoke (R (F s)) (R (F L)) at hleg
    have hRL : R (F L) = q.val := by
      rw [h₁]
      exact reflect_involutive _ q.val
    rw [hwR, hRL] at hleg
    exact strict_form S _ hwk.le hqk.le (Or.inr hqk) hleg
      (fun h => he (hF.injective (R.injective (h.trans hwR.symm))))
      (fun h => hv.2.ne (hF.injective (R.injective (h.trans hRL.symm))))

/-- After the initial point, the first leg can meet only its selected
seam. This distinguishes the two legs in the sewn pants. -/
theorem first_leg_off_other_seams_of_upstream (S : StrictSpokeScore)
    (H : RightAngledHexagon) {i k : Fin 3} (hik : i ≠ k)
    (F : ℝ → ℍ) (hF : Isometry F) (h₀ : F 0 ∈ region H)
    {s v : ℝ} (hv : 0 < v) (hvs : v ≤ s) (hw : F s ∈ H.side (seamIndex i)) :
    F v ∉ H.side (seamIndex k) := by
  have hwk : form (coord (F s)) (H.line (seamIndex k)).outward < 0 := by
    apply strict_from_side_vertices S H hw
    all_goals
      fin_cases i <;> fin_cases k <;>
        first | decide +kernel | exact (hik (by decide +kernel)).elim
  by_cases he : v = s
  · subst v
    exact not_mem_side_of_strict H hwk
  have hl := (mem_spoke_iff_mem_interval F hF (hv.le.trans hvs)).mpr ⟨hv.le, hvs⟩
  exact not_mem_side_of_strict H (strict_form S _ (mem_iInter.mp h₀ _) hwk.le (Or.inr hwk) hl
    (fun h => hv.ne (hF.injective h).symm) (fun h => he (hF.injective h)))

end Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordClearance
