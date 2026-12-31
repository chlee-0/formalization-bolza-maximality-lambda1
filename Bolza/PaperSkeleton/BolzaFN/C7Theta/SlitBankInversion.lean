/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitIndexedCap
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapPolar

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitBankInversion

open Set Topology
open GluedCurve (Space)
open BranchMarks (quotientMap)
open SlitLocalCoverChart (parameterDisk parameterChart_quotient)
open SlitIndexedCap (chart)
open SlitCapPolar (outerBank)
open SlitLocalRadicand (offset)
open SlitQuadraticCover (point point_inv)

def inverse {d : ℝ} (w : parameterDisk d) : parameterDisk d :=
  ⟨⟨w.val.val⁻¹, inv_ne_zero w.val.property⟩, by
    change (point (offset : ℂ) w.val.val⁻¹).1 ∈ SlitLocalCapChart.disk d
    rw [point_inv]
    exact w.property⟩

theorem inverse_involutive (d : ℝ) : Function.Involutive (@inverse d) := by
  intro w
  exact Subtype.ext (Subtype.ext (inv_inv w.val.val))

private theorem inverse_continuous (d : ℝ) : Continuous (@inverse d) := by
  have hw : Continuous (fun w : parameterDisk d => w.val.val) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  exact ((hw.inv₀ (fun w => w.val.property)).subtype_mk _).subtype_mk _

def switch (d : ℝ) (k : Bool) : parameterDisk d ≃ₜ parameterDisk d :=
  if k then
    { toFun := inverse
      invFun := inverse
      left_inv := inverse_involutive d
      right_inv := inverse_involutive d
      continuous_toFun := inverse_continuous d
      continuous_invFun := inverse_continuous d }
  else Homeomorph.refl _

theorem inverse_quotient {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (i : Fin 3)
    (w : parameterDisk d) :
    quotientMap (chart hd h₁ i (inverse w)).val = quotientMap (chart hd h₁ i w).val := by
  have hbase :
      quotientMap (SlitLocalCoverChart.parameterChart hd h₁ (inverse w)).val =
        quotientMap (SlitLocalCoverChart.parameterChart hd h₁ w).val := by
    rw [parameterChart_quotient, parameterChart_quotient]
    change SphereMarking.lineHomeomorph (SlitLocalRadicand.localX
      (point (offset : ℂ) w.val.val⁻¹).1 : OnePoint ℂ) = _
    rw [point_inv]
  exact SlitIndexedCap.chart_same_quotient hd h₁ i hbase

theorem inverse_norm {d : ℝ} (w : parameterDisk d) :
    ‖(inverse w).val.val‖ = ‖w.val.val‖⁻¹ := norm_inv _

theorem inverse_ne_of_lt {d : ℝ} {w : parameterDisk d} (hw : 1 < ‖w.val.val‖) :
    inverse w ≠ w := by
  intro h
  have hnorm : ‖(inverse w).val.val‖ = ‖w.val.val‖ :=
    congrArg (fun p : parameterDisk d => ‖p.val.val‖) h
  rw [inverse_norm] at hnorm
  have hle : ‖w.val.val‖⁻¹ ≤ 1 := by
    simpa only [inv_one] using inv_anti₀ zero_lt_one hw.le
  exact hw.not_ge (hnorm ▸ hle)

theorem inverse_strict_outer {d : ℝ} {w : parameterDisk d} (hw : ‖w.val.val‖ < 1) :
    1 < ‖(inverse w).val.val‖ := by
  rw [inverse_norm]
  have hp : 0 < ‖w.val.val‖ := norm_pos_iff.mpr w.val.property
  simpa only [inv_one] using (inv_lt_inv₀ zero_lt_one hp).mpr hw

theorem inverse_on_cuff {d : ℝ} {w : parameterDisk d} (hw : ‖w.val.val‖ = 1) :
    ‖(inverse w).val.val‖ = 1 := by rw [inverse_norm, hw, inv_one]

/-- Both banks use exterior polar parameters. The second bank inverts them
before applying the Joukowski chart. -/
def bankMap {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (i : Fin 3) (k : Bool)
    (w : outerBank d) : Space :=
  (chart hd h₁ i (switch d k w.val)).val

theorem bankMap_embedding {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (i : Fin 3) (k : Bool) :
    IsEmbedding (bankMap hd h₁ i k) :=
  IsEmbedding.subtypeVal.comp
    ((chart hd h₁ i).isEmbedding.comp ((switch d k).isEmbedding.comp IsEmbedding.subtypeVal))

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitBankInversion
