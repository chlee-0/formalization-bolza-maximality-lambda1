/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Double

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Symmetry.PeriodHomeomorph

open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double

variable {H : RightAngledHexagon} {t u : Fin 3 → ℝ}

/-- Descend the identity on both copies whenever the cuff pairings agree. -/
private def pairingMap (h : ∀ i x, paired H t i x = paired H u i x) :
    Double H t → Double H u :=
  lift (proj H u) (fun i x =>
    (glue_eq H u i x).trans (congrArg (incl H u true) (h i x).symm))

private theorem pairingMap_leftInverse (h : ∀ i x, paired H t i x = paired H u i x) :
    Function.LeftInverse (pairingMap (fun i x => (h i x).symm)) (pairingMap h) := by
  intro z
  obtain ⟨x, rfl⟩ := (proj_quotient H t).surjective z
  rfl

@[no_expose] def pairingHomeomorph (h : ∀ i x, paired H t i x = paired H u i x) :
    Double H t ≃ₜ Double H u where
  toEquiv := ⟨pairingMap h, pairingMap (fun i x => (h i x).symm),
    pairingMap_leftInverse h, pairingMap_leftInverse (fun i x => (h i x).symm)⟩
  continuous_toFun := lift_continuous (proj_quotient H u).continuous _
  continuous_invFun := lift_continuous (proj_quotient H t).continuous _

theorem pairingHomeomorph_incl (h : ∀ i x, paired H t i x = paired H u i x)
    (b : Bool) (p : Pants H) :
    pairingHomeomorph h (incl H t b p) = incl H u b p := by
  unfold pairingHomeomorph pairingMap
  rfl

/-- Integer multiples of the full arclength period leave each fold unchanged. -/
theorem paired_sub_period (H : RightAngledHexagon) (t : Fin 3 → ℝ) (n : Fin 3 → ℤ)
    (i : Fin 3) (x : AddCircle (period H i)) :
    paired H t i x = paired H (fun j => t j - (n j : ℝ) * period H j) i x := by
  have he : t i - (n i : ℝ) * period H i = t i + ((-n i : ℤ) : ℝ) * period H i := by
    simp only [Int.cast_neg, neg_mul, sub_eq_add_neg]
  change cuffParam H i (Fold.fold _ (t i) x) =
    cuffParam H i (Fold.fold _ (t i - (n i : ℝ) * period H i) x)
  rw [he, Fold.fold_add_period]

end Bolza.ThetaFamily.Symmetry.PeriodHomeomorph
