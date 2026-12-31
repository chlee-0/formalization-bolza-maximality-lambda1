/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.GluedCurve
public import Bolza.R2CCyclicCoverIdentification.Base
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace Bolza.R2CCyclicCoverIdentification.AffineModel

open Bolza.GluedCurve Bolza.R2CCyclicCoverIdentification.Base

abbrev AffineRestriction := {a : Affine // a.val.1 ^ 4 ∈ puncturedPlane}

theorem affine_square (a : Affine) : a.val.2 ^ 2 = a.val.1 * (a.val.1 ^ 4 - 1) :=
  a.property.trans (by ring)

theorem affine_eighth (a : Affine) :
    a.val.2 ^ 8 = a.val.1 ^ 4 * (a.val.1 ^ 4 - 1) ^ 4 := by
  calc
    _ = (a.val.2 ^ 2) ^ 4 := by ring
    _ = _ := by rw [affine_square, mul_pow]

def inverseX (z : Z) : ℂ := z.val.2 ^ 2 / ((z.val.1 : ℂ) - 1)

theorem inverseX_pow (z : Z) : inverseX z ^ 4 = (z.val.1 : ℂ) := by
  rw [inverseX, div_pow, ← pow_mul]
  exact (div_eq_iff (pow_ne_zero 4 (sub_one_ne_zero z.val.1))).2 z.property

theorem inverse_curve (z : Z) : InfinityChart.curve (inverseX z, z.val.2) := by
  change z.val.2 ^ 2 = inverseX z ^ 5 - inverseX z
  calc
    _ = inverseX z * ((z.val.1 : ℂ) - 1) := (div_mul_cancel₀ _ (sub_one_ne_zero z.val.1)).symm
    _ = _ := by rw [← inverseX_pow z]; ring

/-- The cyclic model and the affine chart over the punctured base have the same topology. -/
def affineToCyclic : AffineRestriction ≃ₜ Z where
  toFun a := ⟨(⟨a.val.val.1 ^ 4, a.property⟩, a.val.val.2), affine_eighth a.val⟩
  invFun z := ⟨⟨(inverseX z, z.val.2), inverse_curve z⟩, (inverseX_pow z).symm ▸ z.val.1.property⟩
  left_inv a :=
    Subtype.ext (Subtype.ext (Prod.ext
      ((div_eq_iff (sub_one_ne_zero ⟨_, a.property⟩)).2 (affine_square a.val)) rfl))
  right_inv z := Subtype.ext (Prod.ext (Subtype.ext (inverseX_pow z)) rfl)
  continuous_toFun := by
    have h : Continuous (fun a : AffineRestriction => a.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact (((continuous_fst.comp h).pow 4).subtype_mk _ |>.prodMk
      (continuous_snd.comp h)).subtype_mk _
  continuous_invFun := by
    have hw : Continuous (fun z : Z => z.val.2) := continuous_snd.comp continuous_subtypeVal
    have ht : Continuous (fun z : Z => (z.val.1 : ℂ)) :=
      continuous_subtypeVal.comp projection_continuous
    have hx : Continuous inverseX :=
      (hw.pow 2).div (ht.sub continuous_const) (fun z => sub_one_ne_zero z.val.1)
    exact (((hx.prodMk hw).subtype_mk _).subtype_mk _)

theorem affineToCyclic_val (a : AffineRestriction) :
    (affineToCyclic a).val = (⟨a.val.val.1 ^ 4, a.property⟩, a.val.val.2) := rfl

theorem affineToCyclic_symm_val (z : Z) :
    (affineToCyclic.symm z).val =
      ⟨(z.val.2 ^ 2 / ((z.val.1 : ℂ) - 1), z.val.2), inverse_curve z⟩ := rfl

end Bolza.R2CCyclicCoverIdentification.AffineModel
