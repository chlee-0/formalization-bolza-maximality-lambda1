/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TwistHalfBand
import Bolza.ThetaFamily.Double
import Mathlib.Topology.Homeomorph.Quotient

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TwistPants

open Set _root_.Topology
open scoped unitInterval
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing (Pants)
open ThetaFamily.CuffCircle (period cuffParam)
open ThetaFamily.Double

variable {H : RightAngledHexagon}

/-- The same pants map on the two copies sews when its cuff rotations
are half of the prescribed changes in twist arclength. -/
theorem exists_sewn_twist (P : Pants H ≃ₜ Pants H) (t a : Fin 3 → ℝ)
    (hCuff : ∀ i (s : AddCircle (period H i)),
      P (cuffParam H i s) = cuffParam H i (s + (a i : AddCircle (period H i)))) :
    let t' := fun i => t i + 2 * a i
    ∃ F : Double H t ≃ₜ Double H t',
      ∀ b p, F (incl H t b p) = incl H t' b (P p) := by
  let t' := fun i => t i + 2 * a i
  have hPaired (i : Fin 3) (s : AddCircle (period H i)) :
      P (paired H t i s) = paired H t' i (s + (a i : AddCircle (period H i))) := by
    unfold paired
    rw [hCuff]
    exact congrArg (cuffParam H i) (TwistHalfBand.fold_halfShift _ _ _ s).symm
  have hCross (p q : Pants H) : Cross H t p q ↔ Cross H t' (P p) (P q) := by
    constructor
    · rintro ⟨i, s, rfl, rfl⟩
      exact ⟨i, s + (a i : AddCircle (period H i)), hCuff i s, hPaired i s⟩
    · rintro ⟨i, u, hp, hq⟩
      let s := u - (a i : AddCircle (period H i))
      have hs : s + (a i : AddCircle (period H i)) = u := sub_add_cancel _ _
      exact ⟨i, s, P.injective (hp.trans ((hCuff i s).trans (congrArg (cuffParam H i) hs)).symm),
        P.injective (hq.trans ((hPaired i s).trans (congrArg (paired H t' i) hs)).symm)⟩
  let Q := (Homeomorph.refl Bool).prodCongr P
  have incl_rel (v : Fin 3 → ℝ) (x y : Bool × Pants H) :
      (doubleSetoid H v).r x y ↔ incl H v x.1 x.2 = incl H v y.1 y.2 :=
    ⟨Quotient.sound, Quotient.exact⟩
  have hRel (x y : Bool × Pants H) :
      (doubleSetoid H t).r x y ↔ (doubleSetoid H t').r (Q x) (Q y) := by
    obtain ⟨b, p⟩ := x
    obtain ⟨c, q⟩ := y
    rw [incl_rel, incl_rel]
    change incl H t b p = incl H t c q ↔ incl H t' b (P p) = incl H t' c (P q)
    rw [incl_eq_iff, incl_eq_iff, hCross, P.injective.eq_iff]
  exact ⟨Homeomorph.Quotient.congr Q hRel, fun _ _ => rfl⟩

end Bolza.PaperSkeleton.IntegratedChart.TwistPants

#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistPants.exists_sewn_twist
