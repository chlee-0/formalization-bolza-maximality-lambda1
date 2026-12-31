/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalCapChart
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalRoot
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitQuadraticCover
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalDoubleChart

open Set Metric
open GluedCurve (Affine)
open SphereMarking (lineHomeomorph)
open SlitSphericalCaps (cap)
open SlitLocalCapChart (disk disk_subset_unit capChart capChart_val localX_continuous)
open SlitLocalRadicand (offset localX)
open SlitLocalRoot (unitRoot unitRoot_ne_zero unitRoot_continuous radicand_eq_square_factor)

def affineCap (d : ℝ) : Set Affine :=
  {p | lineHomeomorph (p.val.1 : OnePoint ℂ) ∈ cap d 0}

def quadraticDisk (d : ℝ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ disk d ∧ p ∈ SlitQuadraticCover.quadratic (offset : ℂ)}

private theorem threshold_positive {d : ℝ} (hd : 3 / 4 ≤ d) : 0 < d :=
  (by norm_num : (0 : ℝ) < 3 / 4).trans_le hd

private def toAffine {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (p : quadraticDisk d) :
    affineCap d := by
  let q : disk d := ⟨p.val.1, p.property.1⟩
  have hq := disk_subset_unit (threshold_positive hd) h₁ q.property
  have hv : p.val.2 ^ 2 = q.val ^ 2 - (offset : ℂ) ^ 2 := p.property.2
  refine ⟨⟨(localX q.val, p.val.2 * unitRoot q.val), ?_⟩, ?_⟩
  · change (p.val.2 * unitRoot q.val) ^ 2 = localX q.val ^ 5 - localX q.val
    rw [mul_pow, hv, radicand_eq_square_factor hq]
  · change lineHomeomorph (localX q.val : OnePoint ℂ) ∈ cap d 0
    exact (congrArg (fun x : SphereMarking.Sphere => x ∈ cap d 0) (capChart_val hd h₁ q)).mp
      (capChart hd h₁ q).property

private def baseCoordinate {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (p : affineCap d) :
    disk d :=
  (capChart hd h₁).symm ⟨lineHomeomorph (p.val.val.1 : OnePoint ℂ), p.property⟩

private theorem localX_baseCoordinate {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1)
    (p : affineCap d) : localX (baseCoordinate hd h₁ p).val = p.val.val.1 := by
  have he : (capChart hd h₁ (baseCoordinate hd h₁ p)).val =
      lineHomeomorph (p.val.val.1 : OnePoint ℂ) :=
    congrArg Subtype.val ((capChart hd h₁).apply_symm_apply _)
  exact OnePoint.coe_injective (lineHomeomorph.injective
    ((capChart_val hd h₁ (baseCoordinate hd h₁ p)).symm.trans he))

private def fromAffine {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (p : affineCap d) :
    quadraticDisk d := by
  let q := baseCoordinate hd h₁ p
  refine ⟨(q.val, p.val.val.2 / unitRoot q.val), q.property, ?_⟩
  change (p.val.val.2 / unitRoot q.val) ^ 2 = q.val ^ 2 - (offset : ℂ) ^ 2
  have hq := disk_subset_unit (threshold_positive hd) h₁ q.property
  have hp : p.val.val.2 ^ 2 = p.val.val.1 ^ 5 - p.val.val.1 := p.val.property
  have hrad :
      p.val.val.1 ^ 5 - p.val.val.1 = (q.val ^ 2 - (offset : ℂ) ^ 2) * unitRoot q.val ^ 2 :=
    (congrArg (fun z : ℂ => z ^ 5 - z) (localX_baseCoordinate hd h₁ p).symm).trans
      (radicand_eq_square_factor hq)
  rw [div_pow, hp, hrad, mul_div_cancel_right₀ _ (pow_ne_zero 2 (unitRoot_ne_zero hq))]

private theorem baseCoordinate_toAffine {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1)
    (p : quadraticDisk d) : baseCoordinate hd h₁ (toAffine hd h₁ p) = ⟨p.val.1, p.property.1⟩ := by
  let q : disk d := ⟨p.val.1, p.property.1⟩
  let B := capChart hd h₁
  have he : (⟨lineHomeomorph (localX q.val : OnePoint ℂ), (toAffine hd h₁ p).property⟩ :
      cap d 0) = B q :=
    Subtype.ext (capChart_val hd h₁ q).symm
  exact (congrArg B.symm he).trans (B.symm_apply_apply q)

private theorem fromAffine_toAffine {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1)
    (p : quadraticDisk d) : fromAffine hd h₁ (toAffine hd h₁ p) = p := by
  have he : (baseCoordinate hd h₁ (toAffine hd h₁ p)).val = p.val.1 :=
    congrArg Subtype.val (baseCoordinate_toAffine hd h₁ p)
  have hq := disk_subset_unit (threshold_positive hd) h₁ p.property.1
  apply Subtype.ext
  apply Prod.ext
  · exact he
  · change p.val.2 * unitRoot p.val.1 /
      unitRoot (baseCoordinate hd h₁ (toAffine hd h₁ p)).val = p.val.2
    rw [he, mul_div_cancel_right₀ _ (unitRoot_ne_zero hq)]

private theorem toAffine_fromAffine {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1)
    (p : affineCap d) : toAffine hd h₁ (fromAffine hd h₁ p) = p := by
  let q := baseCoordinate hd h₁ p
  have hq := disk_subset_unit (threshold_positive hd) h₁ q.property
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact localX_baseCoordinate hd h₁ p
  · change (p.val.val.2 / unitRoot q.val) * unitRoot q.val = p.val.val.2
    exact div_mul_cancel₀ _ (unitRoot_ne_zero hq)

private theorem toAffine_continuous {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) :
    Continuous (toAffine hd h₁) := by
  have hq (p : quadraticDisk d) : p.val.1 ∈ ball (0 : ℂ) 1 :=
    disk_subset_unit (threshold_positive hd) h₁ p.property.1
  have hx : Continuous (fun p : quadraticDisk d => p.val.1) :=
    continuous_fst.comp continuous_subtypeVal
  have hy : Continuous (fun p : quadraticDisk d => p.val.2) :=
    continuous_snd.comp continuous_subtypeVal
  have hX := localX_continuous.comp_continuous hx hq
  have hU := unitRoot_continuous.comp_continuous hx hq
  exact ((hX.prodMk (hy.mul hU)).subtype_mk _).subtype_mk _

private theorem fromAffine_continuous {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) :
    Continuous (fromAffine hd h₁) := by
  let q := baseCoordinate hd h₁
  have hp : Continuous (fun p : affineCap d => p.val.val) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have hbase : Continuous (fun p : affineCap d => lineHomeomorph (p.val.val.1 : OnePoint ℂ)) :=
    lineHomeomorph.continuous.comp (OnePoint.continuous_coe.comp hp.fst)
  have hq : Continuous q :=
    (capChart hd h₁).symm.continuous.comp (hbase.subtype_mk _)
  have hx : Continuous (fun p => (q p).val) := continuous_subtypeVal.comp hq
  have hb (p : affineCap d) : (q p).val ∈ ball (0 : ℂ) 1 :=
    disk_subset_unit (threshold_positive hd) h₁ (q p).property
  have hU := unitRoot_continuous.comp_continuous hx hb
  exact (hx.prodMk (hp.snd.div hU (fun p => unitRoot_ne_zero (hb p)))).subtype_mk _

/-- Lift the symmetric base chart and divide the ordinate by the
nonvanishing square factor in the local radicand. -/
def doubleChart {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) : quadraticDisk d ≃ₜ affineCap d where
  toFun := toAffine hd h₁
  invFun := fromAffine hd h₁
  left_inv := fromAffine_toAffine hd h₁
  right_inv := toAffine_fromAffine hd h₁
  continuous_toFun := toAffine_continuous hd h₁
  continuous_invFun := fromAffine_continuous hd h₁

theorem doubleChart_val {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (p : quadraticDisk d) :
    (doubleChart hd h₁ p).val.val = (localX p.val.1, p.val.2 * unitRoot p.val.1) := rfl

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalDoubleChart
