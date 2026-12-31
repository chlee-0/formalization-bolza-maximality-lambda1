/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.CuffInjectivity
public import Bolza.ThetaFamily.Fold
public import Bolza.HyperbolicPants.CuffGeodesic
public import Bolza.HyperbolicPants.Lengths
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.CuffCircle
open Set
open HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing HyperbolicPants.CuffPath HyperbolicPants.CuffGeodesic

/-- The oriented arclength period of a cuff, twice its hexagon side length. -/
def period (H : RightAngledHexagon) (i : Fin 3) : ℝ := 2 * H.length (cuffIndex i)

theorem period_pos (H : RightAngledHexagon) (i : Fin 3) : 0 < period H i :=
  mul_pos (by norm_num) (H.length_pos _)

theorem period_eq (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i) (i : Fin 3) :
    period (HyperbolicPants.Lengths.hexagon l hl) i = l i := by
  rw [period, HyperbolicPants.Lengths.hexagon_length]
  ring

theorem cuffArclength_periodic (H : RightAngledHexagon) (i : Fin 3) :
    Function.Periodic (fun s : ℝ => periodicCuff H i (s / period H i)) (period H i) := by
  intro s
  change periodicCuff H i ((s + period H i) / period H i) = _
  rw [add_div, div_self (ne_of_gt (period_pos H i)),
    periodicCuff_periodic H i (s / period H i)]

/-- Parametrize the actual G3b cuff by its arclength circle. -/
def cuffParam (H : RightAngledHexagon) (i : Fin 3) : AddCircle (period H i) → Pants H :=
  (cuffArclength_periodic H i).lift

theorem cuffParam_coe (H : RightAngledHexagon) (i : Fin 3) (s : ℝ) :
    cuffParam H i (s : AddCircle (period H i)) = periodicCuff H i (s / period H i) :=
  (cuffArclength_periodic H i).lift_coe s

private theorem periodicCuff_continuous (H : RightAngledHexagon) (i : Fin 3) :
    Continuous (periodicCuff H i) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr, hd⟩ := cuff_locally_geodesic H i s
  have hL := period_pos H i
  refine ⟨min r (ε / period H i), lt_min hr (div_pos hε hL), ?_⟩
  intro x hx
  rw [Real.dist_eq] at hx
  rw [hd x s (lt_of_lt_of_le hx (min_le_left _ _)) (by simpa using hr)]
  change period H i * |x - s| < ε
  rw [mul_comm]
  exact (lt_div_iff₀ hL).mp (lt_of_lt_of_le hx (min_le_right _ _))

theorem cuffParam_continuous (H : RightAngledHexagon) (i : Fin 3) :
    Continuous (cuffParam H i) := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (period H i))).continuous_iff.mpr
  have he : cuffParam H i ∘ (QuotientAddGroup.mk : ℝ → AddCircle (period H i)) =
      fun s : ℝ => periodicCuff H i (s / period H i) := by
    funext s
    exact cuffParam_coe H i s
  rw [he]
  exact (periodicCuff_continuous H i).comp (continuous_id.div_const _)

private theorem coe_sub_floor_period (L s : ℝ) :
    ((s - (⌊s / L⌋ : ℝ) * L : ℝ) : AddCircle L) = (s : AddCircle L) := by
  have hz : (((⌊s / L⌋ : ℝ) * L : ℝ) : AddCircle L) = 0 :=
    (AddCircle.coe_eq_zero_iff L).mpr ⟨⌊s / L⌋, by rw [zsmul_eq_mul]⟩
  rw [AddCircle.coe_sub, hz, sub_zero]

theorem cuffParam_injective (H : RightAngledHexagon) (i : Fin 3) :
    Function.Injective (cuffParam H i) := by
  intro x y h
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  let L := period H i
  let u : unitInterval := ⟨Int.fract (a / L), unitInterval.fract_mem _⟩
  let v : unitInterval := ⟨Int.fract (b / L), unitInterval.fract_mem _⟩
  simp only [cuffParam_coe] at h
  change cuff H i u = cuff H i v at h
  have huv : u = v := CuffInjectivity.cuff_injOn H i
    (Int.fract_lt_one (a / L)) (Int.fract_lt_one (b / L)) h
  have he : Int.fract (a / L) = Int.fract (b / L) := congrArg Subtype.val huv
  have hreal := congrArg (fun s : ℝ => s * L) he
  simp only [Int.fract, sub_mul, div_mul_cancel₀ _ (ne_of_gt (period_pos H i) : L ≠ 0)] at hreal
  change (a : AddCircle L) = (b : AddCircle L)
  exact (coe_sub_floor_period L a).symm.trans
    ((congrArg (fun s : ℝ => (s : AddCircle L)) hreal).trans (coe_sub_floor_period L b))

theorem cuffParam_range (H : RightAngledHexagon) (i : Fin 3) :
    range (cuffParam H i) = range (cuff H i) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨⟨Int.fract (s / period H i), unitInterval.fract_mem _⟩, (cuffParam_coe H i s).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨(((u : ℝ) * period H i : ℝ) : AddCircle (period H i)), ?_⟩
    rw [cuffParam_coe, mul_div_cancel_right₀ _ (ne_of_gt (period_pos H i))]
    exact periodicCuff_eq H i u

/-- The arclength circle identifies the range of the actual cuff path. -/
def cuffHomeomorph (H : RightAngledHexagon) (i : Fin 3) :
    AddCircle (period H i) ≃ₜ range (cuff H i) := by
  letI cuffPeriodPositive : Fact (0 < period H i) := ⟨period_pos H i⟩
  let he := (cuffParam_continuous H i).isClosedEmbedding (cuffParam_injective H i)
  exact he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (cuffParam_range H i))

theorem cuffHomeomorph_apply (H : RightAngledHexagon) (i : Fin 3) (s : AddCircle (period H i)) :
    (cuffHomeomorph H i s).val = cuffParam H i s := rfl

/-- Conjugate the arclength reflection to the cuff in the seam double. -/
def cuffFold (H : RightAngledHexagon) (i : Fin 3) (t : ℝ) :
    range (cuff H i) ≃ₜ range (cuff H i) :=
  (cuffHomeomorph H i).symm.trans
    ((Fold.fold (period H i) t).toHomeomorph.trans (cuffHomeomorph H i))

theorem cuffFold_apply (H : RightAngledHexagon) (i : Fin 3) (t s : ℝ) :
    (cuffFold H i t (cuffHomeomorph H i (s : AddCircle (period H i)))).val =
      periodicCuff H i ((t - s) / period H i) := by
  change (cuffHomeomorph H i (Fold.fold (period H i) t
    ((cuffHomeomorph H i).symm (cuffHomeomorph H i (s : AddCircle (period H i)))))).val = _
  rw [Homeomorph.symm_apply_apply, cuffHomeomorph_apply, Fold.fold_coe, cuffParam_coe]

theorem cuffFold_add_period (H : RightAngledHexagon) (i : Fin 3) (t : ℝ) (n : ℤ) :
    cuffFold H i (t + (n : ℝ) * period H i) = cuffFold H i t := by
  simp only [cuffFold, Fold.fold_add_period]

end Bolza.ThetaFamily.CuffCircle
