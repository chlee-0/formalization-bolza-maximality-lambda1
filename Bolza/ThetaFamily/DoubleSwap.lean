/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Double
import Mathlib.Topology.Order

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.DoubleSwap
open Set Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double

private theorem flip_glue (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    (i : Fin 3) (s : AddCircle (period H i)) :
    incl H t true (cuffParam H i s) = incl H t false (paired H t i s) := by
  have h := (glue_eq H t i (Fold.fold (period H i) (t i) s)).symm
  rwa [paired, fold_sq] at h

private def swapFun (H : RightAngledHexagon) (t : Fin 3 → ℝ) : Double H t → Double H t :=
  lift (fun x => incl H t (!x.1) x.2) (flip_glue H t)

private theorem swapFun_involutive (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    Function.Involutive (swapFun H t) := by
  intro z
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient H t).surjective z
  cases b <;> rfl

private theorem swapFun_continuous (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    Continuous (swapFun H t) := by
  exact lift_continuous ((proj_quotient H t).continuous.comp
    ((continuous_of_discreteTopology : Continuous Bool.not).comp continuous_fst
      |>.prodMk continuous_snd)) (flip_glue H t)

/-- Copy exchange descends at every twist because each cuff reflection squares
to the identity. -/
@[no_expose] def swap (H : RightAngledHexagon) (t : Fin 3 → ℝ) : Double H t ≃ₜ Double H t where
  toEquiv := ⟨swapFun H t, swapFun H t, swapFun_involutive H t, swapFun_involutive H t⟩
  continuous_toFun := swapFun_continuous H t
  continuous_invFun := swapFun_continuous H t

theorem swap_incl (H : RightAngledHexagon) (t : Fin 3 → ℝ) (b : Bool) (p : Pants H) :
    swap H t (incl H t b p) = incl H t (!b) p := by
  unfold swap swapFun
  rfl

private theorem fixed_incl_iff (H : RightAngledHexagon) (t : Fin 3 → ℝ) (b : Bool) (p : Pants H) :
    swap H t (incl H t b p) = incl H t b p ↔ Cross H t p p := by
  rw [swap_incl, incl_eq_iff]
  cases b <;> simp

/-- The fixed points are the two inherited half-twist points on each cuff. -/
theorem swap_fixed_iff (H : RightAngledHexagon) (t : Fin 3 → ℝ) (z : Double H t) :
    swap H t z = z ↔ ∃ i : Fin 3,
      z = incl H t false (cuffParam H i ((t i / 2 : ℝ) : AddCircle (period H i))) ∨
      z = incl H t false (cuffParam H i ((t i / 2 + period H i / 2 : ℝ) : AddCircle (period H i))) := by
  constructor
  · intro h
    obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient H t).surjective z
    change swap H t (incl H t b p) = incl H t b p at h
    obtain ⟨i, s, hp, hq⟩ := (fixed_incl_iff H t b p).mp h
    have hfix : Fold.fold (period H i) (t i) s = s :=
      cuffParam_injective H i (hq.symm.trans hp)
    have he : incl H t b p = incl H t false (cuffParam H i s) := by
      cases b
      · rw [hp]
      · rw [hq]
        exact (glue_eq H t i s).symm
    refine ⟨i, ?_⟩
    rcases (Fold.fold_fixed_iff _ _ _).mp hfix with hs | hs
    · exact Or.inl (hs ▸ he)
    · exact Or.inr (hs ▸ he)
  · rintro ⟨i, rfl | rfl⟩
    · apply (fixed_incl_iff H t false _).mpr
      exact ⟨i, _, rfl, (congrArg (cuffParam H i)
        ((Fold.fold_fixed_iff _ _ _).mpr (Or.inl rfl))).symm⟩
    · apply (fixed_incl_iff H t false _).mpr
      exact ⟨i, _, rfl, (congrArg (cuffParam H i)
        ((Fold.fold_fixed_iff _ _ _).mpr (Or.inr rfl))).symm⟩

end Bolza.ThetaFamily.DoubleSwap
