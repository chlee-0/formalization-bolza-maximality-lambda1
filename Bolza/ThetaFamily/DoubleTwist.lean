/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoublePeriod
import Mathlib.Topology.Clopen
import Mathlib.Topology.Piecewise

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.DoubleTwist
open Set Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.DoublePeriod

private def onTrue {P : Type*} (e : P → P) (p : Bool × P) : Bool × P :=
  (p.1, if p.1 = true then e p.2 else p.2)

private theorem onTrue_continuous {P : Type*} [TopologicalSpace P] {e : P → P}
    (he : Continuous e) : Continuous (onTrue e) := by
  have hb : IsClopen {p : Bool × P | p.1 = true} :=
    (show IsClopen ({true} : Set Bool) from ⟨isClosed_discrete _, isOpen_discrete _⟩).preimage
      continuous_fst
  exact continuous_fst.prodMk
    ((he.comp continuous_snd).if (by rw [hb.frontier_eq]; simp) continuous_snd)

private def changeMap {H : RightAngledHexagon} {t u : Fin 3 → ℝ}
    (e : Pants H ≃ₜ Pants H) (he : ∀ i x, e (paired H t i x) = paired H u i x) :
    Double H t → Double H u :=
  lift (proj H u ∘ onTrue e) (fun i x => by
    change incl H u false (cuffParam H i x) = incl H u true (e (paired H t i x))
    rw [he]
    exact glue_eq H u i x)

private theorem changeMap_continuous {H : RightAngledHexagon} {t u : Fin 3 → ℝ}
    (e : Pants H ≃ₜ Pants H) (he : ∀ i x, e (paired H t i x) = paired H u i x) :
    Continuous (changeMap e he) :=
  lift_continuous ((proj_quotient H u).continuous.comp (onTrue_continuous e.continuous)) _

private theorem changeMap_left_inv {H : RightAngledHexagon} {t u : Fin 3 → ℝ}
    (e : Pants H ≃ₜ Pants H) (he : ∀ i x, e (paired H t i x) = paired H u i x)
    (hi : ∀ i x, e.symm (paired H u i x) = paired H t i x) :
    Function.LeftInverse (changeMap e.symm hi) (changeMap e he) := by
  intro z
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient H t).surjective z
  cases b
  · rfl
  · change incl H t true (e.symm (e p)) = incl H t true p
    rw [e.symm_apply_apply]

/-- A pants homeomorphism that rotates the marked cuff by s and fixes the
other cuffs pointwise. -/
def RotatesCuff {H : RightAngledHexagon} (i : Fin 3) (s : ℝ)
    (e : Pants H ≃ₜ Pants H) : Prop :=
  ∀ (j : Fin 3) (x : AddCircle (period H j)),
    e (cuffParam H j x) =
      cuffParam H j (((if j = i then s else 0 : ℝ) : AddCircle (period H j)) + x)

private theorem rotation_pairs {H : RightAngledHexagon} (t : Fin 3 → ℝ) {i : Fin 3} {s : ℝ}
    {e : Pants H ≃ₜ Pants H} (he : RotatesCuff i s e) (j : Fin 3)
    (x : AddCircle (period H j)) :
    e (paired H t j x) = paired H (shift t i s) j x :=
  (he j _).trans (congrArg (cuffParam H j) (Fold.fold_add_twist _ _ _ x).symm)

/-- Compose the second pants copy with a cuff rotation extension and
descend via the G3d rotation composition law. -/
@[no_expose] def shiftOfRotation {H : RightAngledHexagon} (t : Fin 3 → ℝ) {i : Fin 3} {s : ℝ}
    (e : Pants H ≃ₜ Pants H) (he : RotatesCuff i s e) :
    Double H t ≃ₜ Double H (shift t i s) := by
  let hf := rotation_pairs t he
  let hg := fun j x => (congrArg e.symm (hf j x)).symm.trans (e.symm_apply_apply _)
  exact
    { toEquiv :=
        ⟨changeMap e hf, changeMap e.symm hg,
          changeMap_left_inv e hf hg, changeMap_left_inv e.symm hg hf⟩
      continuous_toFun := changeMap_continuous e hf
      continuous_invFun := changeMap_continuous e.symm hg }

theorem shiftOfRotation_incl_false {H : RightAngledHexagon} (t : Fin 3 → ℝ) {i : Fin 3} {s : ℝ}
    (e : Pants H ≃ₜ Pants H) (he : RotatesCuff i s e) (p : Pants H) :
    shiftOfRotation t e he (incl H t false p) = incl H (shift t i s) false p := by
  unfold shiftOfRotation changeMap onTrue
  rfl

theorem shiftOfRotation_incl_true {H : RightAngledHexagon} (t : Fin 3 → ℝ) {i : Fin 3} {s : ℝ}
    (e : Pants H ≃ₜ Pants H) (he : RotatesCuff i s e) (p : Pants H) :
    shiftOfRotation t e he (incl H t true p) = incl H (shift t i s) true (e p) := by
  unfold shiftOfRotation changeMap onTrue
  rfl

end Bolza.ThetaFamily.DoubleTwist
