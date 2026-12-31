/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleWinding

open Set PaperSkeleton.Model PaperSkeleton.ClosedGeodesicsHomotopy
open scoped Topology

private theorem winding_one_cannot_end_constant
    (H : C(unitInterval × unitInterval, UnitAddCircle)) (Q : C(unitInterval, ℝ))
    (hstart : ∀ t, H (0, t) = (Q t : UnitAddCircle))
    (hclose : ∀ s, H (s, 1) = H (s, 0)) (hconst : ∀ t, H (1, t) = H (1, 0))
    (hdegree : Q 1 = Q 0 + 1) : False := by
  let π : ℝ → UnitAddCircle := (↑)
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let K := cov.liftHomotopy H Q hstart
  have hK (s t : unitInterval) : π (K (s, t)) = H (s, t) :=
    congrFun (cov.liftHomotopy_lifts H Q hstart) (s, t)
  let finish (s : unitInterval) := K (s, 1)
  let translatedStart (s : unitInterval) := K (s, 0) + 1
  have htracks : π ∘ finish = π ∘ translatedStart := by
    funext s
    change π (K (s, 1)) = π (K (s, 0) + 1)
    have hperiod : π (K (s, 0)) = π (K (s, 0) + 1) :=
      (ThinPartFermiQuotient.circle_eq_iff _ _).mpr ⟨1, by rw [Int.cast_one]⟩
    exact (hK s 1).trans ((hclose s).trans ((hK s 0).symm.trans hperiod))
  have hinit : finish 0 = translatedStart 0 := by
    change K (0, 1) = K (0, 0) + 1
    rw [cov.liftHomotopy_zero H Q hstart 1, cov.liftHomotopy_zero H Q hstart 0]
    exact hdegree
  have hshift : finish = translatedStart := cov.eq_of_comp_eq
    (K.continuous.comp (continuous_id.prodMk continuous_const))
    ((K.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const)
    htracks 0 hinit
  have hrow : (fun t : unitInterval => K (1, t)) = fun _ => K (1, 0) :=
    cov.eq_of_comp_eq (K.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_const
      (funext fun t => (hK 1 t).trans ((hconst t).trans (hK 1 0).symm)) 0 rfl
  have hends : K (1, 1) = K (1, 0) := congrFun hrow 1
  have hshiftOne : K (1, 1) = K (1, 0) + 1 := congrFun hshift 1
  linarith only [hends, hshiftOne]

variable {X : Surface}

/-- A winding-one circle image obstructs a free homotopy to any loop
whose circle image is constant. -/
theorem not_freeHomotopic_of_unit_winding {y z : X.carrier} (p : Path y y) (q : Path z z)
    (F : C(X.carrier, UnitAddCircle)) (Q : C(unitInterval, ℝ))
    (hQ : ∀ t, (Q t : UnitAddCircle) = F (p t)) (hdegree : Q 1 = Q 0 + 1)
    (hq : ∀ t, F (q t) = F (q 0)) : ¬ FreeHomotopic X p q := by
  rintro ⟨H⟩
  let A := F.comp H.toHomotopy.toContinuousMap
  apply winding_one_cannot_end_constant A Q _ _ _ hdegree
  · intro t
    change F (H (0, t)) = (Q t : UnitAddCircle)
    exact (congrArg F (H.apply_zero t)).trans (hQ t).symm
  · intro s
    exact congrArg F (H.prop' s)
  · intro t
    change F (H (1, t)) = F (H (1, 0))
    exact (congrArg F (H.apply_one t)).trans ((hq t).trans (congrArg F (H.apply_one 0)).symm)

/-- A winding-one circle witness that vanishes on the cuff supplies
ambient essentiality and both nonperipheral exclusions. -/
theorem essential_nonperipheral_of_unit_winding {y z : X.carrier} (p : Path y y) (q : Path z z)
    (F : C(X.carrier, UnitAddCircle)) (Q : C(unitInterval, ℝ))
    (hQ : ∀ t, (Q t : UnitAddCircle) = F (p t)) (hdegree : Q 1 = Q 0 + 1)
    (hq : ∀ t, F (q t) = 0) :
    ¬ p.Homotopic (Path.refl y) ∧ ¬ (FreeHomotopic X p q ∨ FreeHomotopic X p q.symm) := by
  constructor
  · rintro ⟨H⟩
    apply not_freeHomotopic_of_unit_winding p (Path.refl y) F Q hQ hdegree (fun _ => rfl)
    refine ⟨⟨H.toHomotopy, ?_⟩⟩
    intro s
    change H (s, 1) = H (s, 0)
    exact (H.target s).trans (H.source s).symm
  · rintro (h | h)
    · exact not_freeHomotopic_of_unit_winding p q F Q hQ hdegree
        (fun t => (hq t).trans (hq 0).symm) h
    · exact not_freeHomotopic_of_unit_winding p q.symm F Q hQ hdegree
        (fun t => (hq (unitInterval.symm t)).trans (hq (unitInterval.symm 0)).symm) h

end Bolza.TorusSideHandleWinding
