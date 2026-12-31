/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapPolar
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitStrictBank

open Set Topology Metric Complex
open SlitPolarOutside (UnitDirection)
open SlitCapPolar (outerBank outerBankChart bound)
open SlitQuadraticSegment (angle)
open SlitRadialGap (gap gap_strictMono)
open SlitRadialBand (bandChart)
open SlitCapRadial (capGap_continuous capGap_pos)
open SlitLocalRadicand (offset offset_pos)
open SlitLocalCapFormula (radiusSq radiusSq_bounds)

def strictBank (d : ℝ) : Set (outerBank d) := {w | 1 < ‖w.val.val.val‖}

theorem bound_continuous (d : ℝ) : Continuous (bound d) :=
  (capGap_continuous offset (radiusSq d)).comp continuous_subtypeVal

theorem bound_pos {d : ℝ} (hd : 0 < d) (h₁ : d < 1) (u : UnitDirection) :
    0 < bound d u :=
  capGap_pos offset_pos (radiusSq_bounds hd h₁).1
    (by rw [normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.property, one_pow])

theorem outerBankChart_val {d : ℝ} (hd : 0 < d) (h₁ : d < 1) (w : outerBank d) :
    (outerBankChart hd h₁ w).val.1.val = angle w.val.val.val ∧
    (outerBankChart hd h₁ w).val.2 = gap ‖w.val.val.val‖ :=
  ⟨rfl, rfl⟩

def normalized {d : ℝ} (hd : 0 < d) (h₁ : d < 1) :
    (UnitDirection × unitInterval) ≃ₜ outerBank d :=
  (bandChart (fun _ => 0) (bound d) continuous_const (bound_continuous d)
    (bound_pos hd h₁)).trans (outerBankChart hd h₁).symm

private theorem normalized_readout {d : ℝ} (hd : 0 < d) (h₁ : d < 1)
    (t : UnitDirection × unitInterval) :
    gap ‖(normalized hd h₁ t).val.val.val‖ = bound d t.1 * t.2.val := by
  let G := bandChart (fun _ => 0) (bound d) continuous_const (bound_continuous d)
    (bound_pos hd h₁)
  have h : outerBankChart hd h₁ (normalized hd h₁ t) = G t :=
    (outerBankChart hd h₁).apply_symm_apply (G t)
  rw [← (outerBankChart_val hd h₁ _).2, h]
  change 0 + (bound d t.1 - 0) * t.2.val = _
  rw [zero_add, sub_zero]

theorem normalized_strict_iff {d : ℝ} (hd : 0 < d) (h₁ : d < 1)
    (t : UnitDirection × unitInterval) :
    normalized hd h₁ t ∈ strictBank d ↔ 0 < t.2.val := by
  let r := ‖(normalized hd h₁ t).val.val.val‖
  have hr : 1 ≤ r := (normalized hd h₁ t).property
  have hgap : 0 < gap r ↔ 1 < r := by
    have h0 : gap 1 = 0 := by simp [gap]
    rw [← h0]
    have hOne : (1 : ℝ) ∈ Ioi 0 := Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)
    have hRadius : r ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr (zero_lt_one.trans_le hr)
    exact gap_strictMono.lt_iff_lt hOne hRadius
  change 1 < r ↔ _
  rw [← hgap, normalized_readout]
  constructor
  · intro ht
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (bound_pos hd h₁ _).le h)) ht
  · exact mul_pos (bound_pos hd h₁ _)

theorem strictBank_preconnected {d : ℝ} (hd : 0 < d) (h₁ : d < 1) :
    IsPreconnected (strictBank d) := by
  let J : Set unitInterval := {t | 0 < t.val}
  have hJ : IsPreconnected J := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    have he : Subtype.val '' J = Ioc (0 : ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨ht, t.property.2⟩
      · intro hx
        exact ⟨⟨x, hx.1.le, hx.2⟩, hx.1, rfl⟩
    rw [he]
    exact isPreconnected_Ioc
  letI circleConnected : PreconnectedSpace UnitDirection := by
    change PreconnectedSpace Circle
    infer_instance
  apply (normalized hd h₁).isPreconnected_preimage.mp
  have he : normalized hd h₁ ⁻¹' strictBank d = (univ : Set UnitDirection) ×ˢ J := by
    ext t
    exact (normalized_strict_iff hd h₁ t).trans
      ⟨fun ht => ⟨mem_univ _, ht⟩, fun ht => ht.2⟩
  rw [he]
  exact isPreconnected_univ.prod hJ

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitStrictBank
