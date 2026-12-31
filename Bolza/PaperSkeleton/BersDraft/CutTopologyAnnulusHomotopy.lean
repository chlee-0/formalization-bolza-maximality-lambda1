/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
public import Bolza.PaperSkeleton.BersDraft.CutTopologyAngularLift
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyAnnulusHomotopy

open Set Topology Model ClosedGeodesicsHomotopy CutTopologyAngularLift

private def interpolate (f g : C(unitInterval, ℝ)) (w : unitInterval × unitInterval) : ℝ :=
  (1 - w.1.val) * f w.2 + w.1.val * g w.2

private theorem interpolate_continuous (f g : C(unitInterval, ℝ)) : Continuous (interpolate f g) :=
  (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
    (f.continuous.comp continuous_snd))).add
    ((continuous_subtypeVal.comp continuous_fst).mul (g.continuous.comp continuous_snd))

private theorem freeHomotopic_of_equal_winding {X : Surface} {x y : X.carrier}
    (p : Path x x) (q : Path y y) (F : C(unitInterval × UnitAddCircle, X.carrier))
    (f g : C(unitInterval, ℝ)) (n : ℤ)
    (hf : f 1 = f 0 + (n : ℝ)) (hg : g 1 = g 0 + (n : ℝ))
    (hp : ∀ t, F (0, (f t : UnitAddCircle)) = p t)
    (hq : ∀ t, F (1, (g t : UnitAddCircle)) = q t) : FreeHomotopic X p q := by
  refine ⟨{
    toFun := fun w => F (w.1, (interpolate f g w : UnitAddCircle))
    continuous_toFun := F.continuous.comp (continuous_fst.prodMk
      ((AddCircle.isCoveringMap_coe (1 : ℝ)).continuous.comp (interpolate_continuous f g)))
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s => ?_ }⟩
  · change F (0, (interpolate f g (0, t) : UnitAddCircle)) = p t
    simpa [interpolate] using hp t
  · change F (1, (interpolate f g (1, t) : UnitAddCircle)) = q t
    simpa [interpolate] using hq t
  · change F (s, (interpolate f g (s, 1) : UnitAddCircle)) =
      F (s, (interpolate f g (s, 0) : UnitAddCircle))
    have he : interpolate f g (s, 1) = interpolate f g (s, 0) + (n : ℝ) := by
      unfold interpolate
      dsimp only
      rw [hf, hg]
      ring
    exact congrArg (fun θ : UnitAddCircle => F (s, θ))
      ((ThinPartFermiQuotient.circle_eq_iff _ _).mpr ⟨n, he⟩).symm

/-- Embedded parametrizations of the two ends of a cylinder are freely
homotopic in the ambient surface after a possible reversal. -/
theorem annulus_unoriented {X : Surface} {x y : X.carrier}
    (p : Path x x) (q : Path y y) (F : C(unitInterval × UnitAddCircle, X.carrier))
    (a b : C(unitInterval, UnitAddCircle)) (ha₁ : a 1 = a 0) (hb₁ : b 1 = b 0)
    (ha : InjOn a {t | (t : ℝ) < 1}) (hb : InjOn b {t | (t : ℝ) < 1})
    (hp : ∀ t, F (0, a t) = p t) (hq : ∀ t, F (1, b t) = q t) :
    FreeHomotopic X p q ∨ FreeHomotopic X p q.symm := by
  obtain ⟨f, n, hf, hfn, hn⟩ := exists_unit_lift a ha₁ ha
  obtain ⟨g, m, hg, hgm, hm⟩ := exists_unit_lift b hb₁ hb
  have he : m = n ∨ m = -n := by omega
  have hf' (t : unitInterval) : F (0, (f t : UnitAddCircle)) = p t := by rw [hf, hp]
  rcases he with heq | hr
  · subst m
    refine Or.inl (freeHomotopic_of_equal_winding p q F f g n hfn hgm hf' fun t => ?_)
    rw [hg, hq]
  · let g' : C(unitInterval, ℝ) := ⟨fun t => g (unitInterval.symm t),
      g.continuous.comp unitInterval.continuous_symm⟩
    have hg' : g' 1 = g' 0 + (n : ℝ) := by
      change g (unitInterval.symm 1) = g (unitInterval.symm 0) + (n : ℝ)
      rw [unitInterval.symm_one, unitInterval.symm_zero, hgm, hr, Int.cast_neg]
      ring
    refine Or.inr (freeHomotopic_of_equal_winding p q.symm F f g' n hfn hg' hf' fun t => ?_)
    change F (1, (g (unitInterval.symm t) : UnitAddCircle)) = q (unitInterval.symm t)
    rw [hg, hq]

end Bolza.PaperSkeleton.BersDraft.CutTopologyAnnulusHomotopy
