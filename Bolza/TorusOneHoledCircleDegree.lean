/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiQuotient
public import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusOneHoledCircleDegree

open Set Topology
open ThinPartFermiQuotient (circle_eq_iff)

/-- Different lifts of a point of the unit circle differ by a nonzero
integer, so two lifts less than one apart must agree. -/
theorem eq_of_circle_eq {r s : ℝ} (he : (r : UnitAddCircle) = (s : UnitAddCircle))
    (hd : |r - s| < 1) : r = s := by
  obtain ⟨n, hn⟩ := (circle_eq_iff r s).mp he
  have h := abs_lt.mp hd
  have h₀ : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  have h₁ : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  have hz : n = 0 := by omega
  simpa only [hz, Int.cast_zero, add_zero] using hn.symm

/-- A homotopy of circle loops has real lifts of its first and last
paths with equal endpoint displacement. The basepoints may move. -/
theorem exists_lifts_same_displacement (H : C(unitInterval × unitInterval, UnitAddCircle))
    (hclose : ∀ s : unitInterval, H (s, 1) = H (s, 0)) (hstart : H (0, 0) = 0) :
    ∃ U V : ℝ → ℝ, Continuous U ∧ Continuous V ∧ U 0 = 0 ∧
      (∀ t : unitInterval, (U t : UnitAddCircle) = H (0, t)) ∧
      (∀ t : unitInterval, (V t : UnitAddCircle) = H (1, t)) ∧
      V 1 - V 0 = U 1 - U 0 := by
  let clamp := Set.projIcc (0 : ℝ) 1 zero_le_one
  let E : C(ℝ × ℝ, UnitAddCircle) :=
    ⟨fun z => H (clamp z.1, clamp z.2), H.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))⟩
  have hcl (s : unitInterval) : clamp (s : ℝ) = s :=
    Set.projIcc_of_mem zero_le_one s.property
  have hE (s t : unitInterval) : E ((s : ℝ), (t : ℝ)) = H (s, t) := by
    change H (clamp (s : ℝ), clamp (t : ℝ)) = H (s, t)
    rw [hcl s, hcl t]
  let π : ℝ → UnitAddCircle := fun r => r
  have cov : IsCoveringMap π := AddCircle.isCoveringMap_coe (1 : ℝ)
  have h₀ : π 0 = E (0, 0) := by
    change (0 : UnitAddCircle) = E (0, 0)
    exact hstart.symm.trans (hE 0 0).symm
  obtain ⟨K, ⟨hK₀, hK⟩, _⟩ := cov.existsUnique_continuousMap_lifts E (0, 0) 0 h₀
  have hproj (s t : unitInterval) : (K ((s : ℝ), (t : ℝ)) : UnitAddCircle) = H (s, t) :=
    (congrFun hK ((s : ℝ), (t : ℝ))).trans (hE s t)
  have hloop (s : unitInterval) : (K ((s : ℝ), 0) : UnitAddCircle) =
      (K ((s : ℝ), 1) : UnitAddCircle) :=
    (hproj s 0).trans ((hclose s).symm.trans (hproj s 1).symm)
  obtain ⟨n, hn⟩ := (circle_eq_iff _ _).mp (hloop 0)
  have hs : (fun s : unitInterval => K ((s : ℝ), 1)) =
      (fun s : unitInterval => K ((s : ℝ), 0) + (n : ℝ)) := by
    refine cov.eq_of_comp_eq
      (K.continuous.comp (continuous_subtypeVal.prodMk continuous_const))
      ((K.continuous.comp (continuous_subtypeVal.prodMk continuous_const)).add continuous_const)
      ?_ 0 hn
    funext s
    exact (hloop s).symm.trans ((circle_eq_iff _ _).mpr ⟨n, rfl⟩)
  refine ⟨fun t => K (0, t), fun t => K (1, t),
    K.continuous.comp (continuous_const.prodMk continuous_id),
    K.continuous.comp (continuous_const.prodMk continuous_id), hK₀, hproj 0, hproj 1, ?_⟩
  have hleft : K (0, 1) = K (0, 0) + (n : ℝ) := congrFun hs 0
  have hright : K (1, 1) = K (1, 0) + (n : ℝ) := congrFun hs 1
  change K (1, 1) - K (1, 0) = K (0, 1) - K (0, 0)
  linarith only [hleft, hright]

/-- An increase of one over a real lift sweeps out the whole circle. -/
theorem surjective_circle_of_displacement_one (V : ℝ → ℝ) (hV : Continuous V)
    (h : V 1 - V 0 = 1) : Function.Surjective (fun t : unitInterval => (V t : UnitAddCircle)) := by
  letI positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro q
  let r := AddCircle.equivIco (1 : ℝ) (V 0) q
  have hr : r.val ∈ Icc (V 0) (V 1) :=
    ⟨r.property.1, by linarith only [r.property.2, h]⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1
    (hV.comp continuous_subtypeVal) hr
  refine ⟨t, ?_⟩
  change (V t : UnitAddCircle) = q
  rw [show V t = r.val from ht]
  exact AddCircle.coe_equivIco

end Bolza.TorusOneHoledCircleDegree
