/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalCapFormula
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitAffineDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalCapChart

open Complex Set Metric Topology
open SphereMarking (Sphere lineHomeomorph)
open SlitLocalRadicand (offset offset_pos offset_lt_one denominator denominator_ne_zero localX)
open SlitLocalCapFormula (height_line radiusSq radiusSq_bounds local_mem_cap)
open SlitSphericalCaps (cap caps_disjoint edge_subset_interior_cap)

def disk (d : ℝ) : Set ℂ := {q | normSq q ≤ radiusSq d}

theorem disk_subset_unit {d : ℝ} (h₀ : 0 < d) (h₁ : d < 1) :
    disk d ⊆ ball (0 : ℂ) 1 := by
  intro q hq
  have hq' : normSq q ≤ radiusSq d := hq
  have h : normSq q < 1 := hq'.trans_lt (radiusSq_bounds h₀ h₁).2
  rw [normSq_eq_norm_sq] at h
  apply mem_ball_zero_iff.mpr
  exact (sq_lt_sq₀ (norm_nonneg q) zero_le_one).mp (by simpa only [one_pow] using h)

private def includeLine (z : ℂ) : Sphere := lineHomeomorph (z : OnePoint ℂ)

private def inputDenominator (z : ℂ) : ℂ := 1 + (offset : ℂ) * (I * z)

/-- The coordinate of the disk centered at the midpoint of the first slit. -/
def coordinate (z : ℂ) : ℂ := (I * z - (offset : ℂ)) / inputDenominator z

private theorem offset_factor_ne : (1 + (offset : ℂ) ^ 2) ≠ 0 := by
  have h : (0 : ℝ) < 1 + offset ^ 2 := by positivity
  exact_mod_cast h.ne'

private theorem inputDenominator_ne {d : ℝ} (hd : 0 < d) {z : ℂ}
    (hz : includeLine z ∈ cap d 0) : inputDenominator z ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have hzIm : 1 ≤ z.im := by
    simp [inputDenominator, add_re, mul_re, mul_im] at hre
    by_contra! hlt
    have hmul := mul_lt_mul_of_pos_left hlt offset_pos
    nlinarith only [hre, hmul, offset_lt_one]
  have hzNorm : 1 ≤ normSq z := by
    rw [normSq_apply]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzIm) (by linarith only [hzIm] : 0 ≤ z.im + 1),
      mul_self_nonneg z.re]
  have hy : 0 ≤ BranchTrial.sphereY z := by
    unfold BranchTrial.sphereY
    exact div_nonneg (by linarith only [hzIm]) (by linarith only [hzNorm])
  have hZ : BranchTrial.sphereZ z ≤ 0 := by
    unfold BranchTrial.sphereZ
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hzNorm) (by linarith only [hzNorm])
  have hcap : d ≤ SlitSphericalCaps.height 0 (lineHomeomorph (z : OnePoint ℂ)) := hz
  rw [height_line] at hcap
  linarith only [hd, hcap, hy, hZ]

private theorem denominator_coordinate {z : ℂ} (hz : inputDenominator z ≠ 0) :
    denominator (coordinate z) = (1 + (offset : ℂ) ^ 2) / inputDenominator z := by
  unfold denominator coordinate
  field_simp [hz] <;> unfold inputDenominator <;> ring

private theorem localX_coordinate {z : ℂ} (hz : inputDenominator z ≠ 0) :
    localX (coordinate z) = z := by
  calc
    _ = (-I) * (I * z) := by
      rw [localX, denominator_coordinate hz]
      unfold coordinate
      congr 1
      field_simp [hz, offset_factor_ne] <;> unfold inputDenominator <;> ring
    _ = _ := by rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]

private theorem coordinate_localX {q : ℂ} (hq : denominator q ≠ 0) :
    coordinate (localX q) = q := by
  have hi : I * localX q = (q + (offset : ℂ)) / denominator q := by
    rw [localX, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have hd :
      (1 : ℂ) + (offset : ℂ) * ((q + (offset : ℂ)) / denominator q) =
        (1 + (offset : ℂ) ^ 2) / denominator q := by
    field_simp [hq] <;> unfold denominator <;> ring
  unfold coordinate inputDenominator
  rw [hi, hd]
  field_simp [hq, offset_factor_ne] <;> unfold denominator <;> ring

private theorem cap_finite {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) :
    cap d 0 ⊆ range includeLine := by
  intro p hp
  obtain ⟨z, rfl⟩ := lineHomeomorph.surjective p
  induction z using OnePoint.rec with
  | infty =>
      have hi : lineHomeomorph (OnePoint.infty : OnePoint ℂ) ∈ cap d 1 :=
        interior_subset (edge_subset_interior_cap h₁ 1 SlitAffineDomain.infinity_on_edge)
      exact False.elim (disjoint_left.mp (caps_disjoint hd (by norm_num : (0 : Fin 3) ≠ 1)) hp hi)
  | coe z => exact ⟨z, rfl⟩

private theorem includeLine_embedding : IsEmbedding includeLine :=
  lineHomeomorph.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding

theorem localX_continuous : ContinuousOn localX (ball (0 : ℂ) 1) := by
  have hd : Continuous denominator :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hn : Continuous (fun q : ℂ => q + (offset : ℂ)) :=
    continuous_id.add continuous_const
  have hu : ContinuousOn (fun q : ℂ => (q + (offset : ℂ)) / denominator q) (ball (0 : ℂ) 1) :=
    hn.continuousOn.div hd.continuousOn (fun _ hq => denominator_ne_zero hq)
  exact (continuous_const : Continuous (fun _ : ℂ => -I)).continuousOn.mul hu

private theorem coordinate_continuous {d : ℝ} (hd : 0 < d) :
    ContinuousOn coordinate (includeLine ⁻¹' cap d 0) := by
  have hI : Continuous (fun z : ℂ => I * z) := continuous_const.mul continuous_id
  have hden : Continuous inputDenominator := continuous_const.add (continuous_const.mul hI)
  unfold coordinate
  exact (hI.sub continuous_const).continuousOn.div hden.continuousOn
    (fun _ hz => inputDenominator_ne hd hz)

private def affineChart {d : ℝ} (hd : 0 < d) (h₁ : d < 1) :
    disk d ≃ₜ (includeLine ⁻¹' cap d 0) where
  toFun q :=
    ⟨localX q.val,
      (local_mem_cap _ (denominator_ne_zero (disk_subset_unit hd h₁ q.property)) hd.le).mpr
        q.property⟩
  invFun z :=
    ⟨coordinate z.val, by
      have hden := inputDenominator_ne hd z.property
      have hqden : denominator (coordinate z.val) ≠ 0 :=
        fun h => div_ne_zero offset_factor_ne hden ((denominator_coordinate hden).symm.trans h)
      apply (local_mem_cap _ hqden hd.le).mp
      rw [localX_coordinate hden]
      exact z.property⟩
  left_inv q := Subtype.ext (coordinate_localX (denominator_ne_zero (disk_subset_unit hd h₁ q.property)))
  right_inv z := Subtype.ext (localX_coordinate (inputDenominator_ne hd z.property))
  continuous_toFun :=
    (continuousOn_iff_continuous_restrict.mp (localX_continuous.mono (disk_subset_unit hd h₁))).subtype_mk _
  continuous_invFun :=
    (continuousOn_iff_continuous_restrict.mp (coordinate_continuous hd)).subtype_mk _

def capChart {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) : disk d ≃ₜ cap d 0 :=
  (affineChart (by linarith only [hd]) h₁).trans
    (includeLine_embedding.homeomorphOfSubsetRange (cap_finite hd h₁))

theorem capChart_val {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (q : disk d) :
    (capChart hd h₁ q).val = lineHomeomorph (localX q.val : OnePoint ℂ) := rfl

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalCapChart
