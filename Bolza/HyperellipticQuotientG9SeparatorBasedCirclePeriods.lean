/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyAngularLift
public import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorBasedCirclePeriods

open Set Topology
open Bolza.PaperSkeleton.BersDraft.CutTopologyAngularLift
open Bolza.ThinPartFermiQuotient (circle_eq_iff)

variable {Y : Type*} [TopologicalSpace Y] {x : Y}

private def interpolate (f g : C(unitInterval, ℝ)) (w : unitInterval × unitInterval) : ℝ :=
  (1 - w.1.val) * f w.2 + w.1.val * g w.2

private theorem interpolate_continuous (f g : C(unitInterval, ℝ)) :
    Continuous (interpolate f g) :=
  (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
    (f.continuous.comp continuous_snd))).add
    ((continuous_subtypeVal.comp continuous_fst).mul (g.continuous.comp continuous_snd))

private theorem based_homotopy_of_equal_turn (p q : Path x x)
    (F : C(UnitAddCircle, Y)) (f g : C(unitInterval, ℝ)) (n : ℤ)
    (hf : f 1 = f 0 + (n : ℝ)) (hg : g 1 = g 0 + (n : ℝ))
    (hp : ∀ t, F (f t : UnitAddCircle) = p t)
    (hq : ∀ t, F (g t : UnitAddCircle) = q t)
    (hstart : (f 0 : UnitAddCircle) = (g 0 : UnitAddCircle)) : p.Homotopic q := by
  obtain ⟨k, hk⟩ := (circle_eq_iff _ _).mp hstart
  let G : C(unitInterval, ℝ) := ⟨fun t => g t - (k : ℝ), g.continuous.sub continuous_const⟩
  have hG (t : unitInterval) : (G t : UnitAddCircle) = (g t : UnitAddCircle) :=
    (circle_eq_iff _ _).mpr ⟨k, by change g t = (g t - (k : ℝ)) + (k : ℝ); ring⟩
  have h₀ : G 0 = f 0 := by change g 0 - (k : ℝ) = f 0; rw [hk, add_sub_cancel_right]
  have h₁ : G 1 = f 1 := by
    change g 1 - (k : ℝ) = f 1
    rw [hg, hk, hf]
    ring
  have hfixed (s t : unitInterval) (he : G t = f t) : interpolate f G (s, t) = f t := by
    change (1 - s.val) * f t + s.val * G t = f t
    rw [he]
    ring
  refine ⟨{ toFun := fun w => F (interpolate f G w : UnitAddCircle)
            continuous_toFun := F.continuous.comp
              ((AddCircle.continuous_mk' (1 : ℝ)).comp (interpolate_continuous f G))
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · change F (interpolate f G (0, t) : UnitAddCircle) = p t
    simpa [interpolate] using hp t
  · change F (interpolate f G (1, t) : UnitAddCircle) = q t
    have h := (congrArg F (hG t)).trans (hq t)
    simpa [interpolate] using h
  · change F (interpolate f G (s, t) : UnitAddCircle) = p t
    have ht' : t = 0 ∨ t = 1 := ht
    rcases ht' with rfl | rfl
    · rw [hfixed s 0 h₀, hp]
    · rw [hfixed s 1 h₁, hp]

private def angular {A : Set Y} (E : UnitAddCircle ≃ₜ A)
    (p : Path x x) (hp : range p ⊆ A) : C(unitInterval, UnitAddCircle) :=
  ⟨fun t => E.symm ⟨p t, hp (mem_range_self t)⟩,
    E.symm.continuous.comp (p.continuous.subtype_mk _)⟩

private theorem angular_period {A : Set Y} (E : UnitAddCircle ≃ₜ A)
    (p : Path x x) (hp : range p ⊆ A)
    (hi : InjOn p {t | (t : ℝ) < 1}) :
    ∃ (f : C(unitInterval, ℝ)) (n : ℤ),
      (∀ t, (f t : UnitAddCircle) = angular E p hp t) ∧
        f 1 = f 0 + (n : ℝ) ∧ (n = 1 ∨ n = -1) := by
  apply exists_unit_lift
  · exact congrArg E.symm (Subtype.ext (p.target.trans p.source.symm))
  · intro s hs t ht h
    exact hi hs ht (congrArg Subtype.val (E.symm.injective h))

/-- Two embedded periods in the same circle and based at the same point
are homotopic relative to the basepoint, up to reversing one period. -/
theorem embedded_circle_periods {A : Set Y} (E : UnitAddCircle ≃ₜ A)
    (p q : Path x x) (hp : range p ⊆ A) (hq : range q ⊆ A)
    (hpi : InjOn p {t | (t : ℝ) < 1}) (hqi : InjOn q {t | (t : ℝ) < 1}) :
    p.Homotopic q ∨ p.Homotopic q.symm := by
  let F : C(UnitAddCircle, Y) :=
    ⟨fun θ => (E θ).val, continuous_subtypeVal.comp E.continuous⟩
  obtain ⟨f, n, hf, hfn, hn⟩ := angular_period E p hp hpi
  obtain ⟨g, m, hg, hgm, hm⟩ := angular_period E q hq hqi
  have hf' (t : unitInterval) : F (f t : UnitAddCircle) = p t := by
    rw [hf t]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨p t, hp (mem_range_self t)⟩)
  have hg' (t : unitInterval) : F (g t : UnitAddCircle) = q t := by
    rw [hg t]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨q t, hq (mem_range_self t)⟩)
  have hFi : Function.Injective F := fun _ _ h => E.injective (Subtype.ext h)
  have hs : m = n ∨ m = -n := by omega
  rcases hs with hmn | hmn
  · rw [hmn] at hgm
    exact Or.inl (based_homotopy_of_equal_turn p q F f g n hfn hgm hf' hg'
      (hFi ((hf' 0).trans (p.source.trans (q.source.symm.trans (hg' 0).symm)))))
  · let r : C(unitInterval, ℝ) :=
      ⟨fun t => g (unitInterval.symm t), g.continuous.comp unitInterval.continuous_symm⟩
    have hr : r 1 = r 0 + (n : ℝ) := by
      change g (unitInterval.symm 1) = g (unitInterval.symm 0) + (n : ℝ)
      rw [unitInterval.symm_one, unitInterval.symm_zero, hgm, hmn, Int.cast_neg]
      ring
    have hr' (t : unitInterval) : F (r t : UnitAddCircle) = q.symm t :=
      hg' (unitInterval.symm t)
    exact Or.inr (based_homotopy_of_equal_turn p q.symm F f r n hfn hr hf' hr'
      (hFi ((hf' 0).trans (p.source.trans (q.symm.source.symm.trans (hr' 0).symm)))))

end Bolza.HyperellipticQuotientG9SeparatorBasedCirclePeriods
