/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Double

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.DoublePeriod
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double

/-- Add an oriented displacement on one cuff. -/
def shift (t : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) : Fin 3 → ℝ :=
  fun j => t j + if j = i then s else 0

private theorem paired_add_period (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    (i j : Fin 3) (n : ℤ) (x : AddCircle (period H j)) :
    paired H (shift t i ((n : ℝ) * period H i)) j x = paired H t j x := by
  by_cases h : j = i
  · subst j
    simp [paired, shift, Fold.fold_add_period]
  · simp only [paired, shift, if_neg h, add_zero]

private def periodMap {H : RightAngledHexagon} {t u : Fin 3 → ℝ}
    (h : ∀ i x, paired H t i x = paired H u i x) : Double H t → Double H u :=
  lift (proj H u) (fun i x => (glue_eq H u i x).trans (congrArg (incl H u true) (h i x).symm))

private theorem periodMap_continuous {H : RightAngledHexagon} {t u : Fin 3 → ℝ}
    (h : ∀ i x, paired H t i x = paired H u i x) :
    Continuous (periodMap h) :=
  lift_continuous (proj_quotient H u).continuous _

private theorem periodMap_left_inv {H : RightAngledHexagon} {t u : Fin 3 → ℝ}
    (h : ∀ i x, paired H t i x = paired H u i x) :
    Function.LeftInverse (periodMap (fun i x => (h i x).symm)) (periodMap h) := by
  intro z
  obtain ⟨x, rfl⟩ := (proj_quotient H t).surjective z
  rfl

/-- Whole turns preserve the cuff relation and descend via the identity on
each pants copy. -/
@[no_expose] def integerPeriod (H : RightAngledHexagon) (t : Fin 3 → ℝ) (i : Fin 3) (n : ℤ) :
    Double H t ≃ₜ Double H (shift t i ((n : ℝ) * period H i)) := by
  let h := fun (j : Fin 3) (x : AddCircle (period H j)) => paired_add_period H t i j n x
  exact
    { toEquiv :=
        ⟨periodMap (fun j x => (h j x).symm), periodMap h,
          periodMap_left_inv (fun j x => (h j x).symm), periodMap_left_inv h⟩
      continuous_toFun := periodMap_continuous _
      continuous_invFun := periodMap_continuous _ }

theorem integerPeriod_incl (H : RightAngledHexagon) (t : Fin 3 → ℝ) (i : Fin 3)
    (n : ℤ) (b : Bool) (p : Pants H) :
    integerPeriod H t i n (incl H t b p) =
      incl H (shift t i ((n : ℝ) * period H i)) b p := by
  unfold integerPeriod periodMap
  rfl

end Bolza.ThetaFamily.DoublePeriod
