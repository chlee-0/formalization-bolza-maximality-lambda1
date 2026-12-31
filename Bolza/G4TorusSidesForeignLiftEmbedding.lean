/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesForeignLift
import all Bolza.G4TorusSidesForeignLift
import Bolza.PaperSkeleton.Straightening.CrosscutLift
import Bolza.PaperSkeleton.Straightening.Simplicity
import Mathlib.Tactic.Group

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesForeignLiftEmbedding

open Set PaperSkeleton.Model PaperSkeleton.ClosedGeodesics PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.Straightening.AxisTranslations (Primitive deck_eval_injective)
open PaperSkeleton.Straightening.CrosscutLift (lift_add_int)
open PaperSkeleton.Straightening.Simplicity (reduce_period)
open G4AmbientBridgeCylinder
open G4TorusSidesForeignLift (exponents_eq_of_transporter_eq)
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group} (a : AxisData X g)
variable (G : ℝ → ℍ)

private theorem compare_lift_parameters
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (hperiod : InjOn (X.projection ∘ G) (Ico (0 : ℝ) 1))
    (k l : X.group) {s t : ℝ}
    (h : cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G s)) = cylinderPoint a ((l : ℍ ≃ᵢ ℍ) (G t))) :
    ∃ (u : ℝ) (m n j : ℤ), s = u + (m : ℝ) ∧ t = u + (n : ℝ) ∧
      g ^ j * k * g ^ m = l * g ^ n := by
  obtain ⟨u, m, hu, rfl⟩ := reduce_period 0 s
  obtain ⟨v, n, hv, rfl⟩ := reduce_period 0 t
  rw [zero_add] at hu hv
  rw [lift_add_int G hG u m, lift_add_int G hG v n] at h
  have he := congrArg (cylinderProjection a) h
  rw [cylinderProjection_point, cylinderProjection_point, projection_invariant,
    projection_invariant, projection_invariant, projection_invariant] at he
  have huv : u = v := hperiod hu hv he
  subst v
  obtain ⟨j, hj⟩ := (cylinderPoint_fibres a _ _).mp h
  refine ⟨u, m, n, j, rfl, rfl, deck_eval_injective X (G u) ?_⟩
  simpa only [Subgroup.coe_mul, IsometryEquiv.mul_apply] using hj.symm

/-- No two points of a foreign lift are identified by the cyclic
quotient. Coinciding points would identify two integer periods. -/
theorem foreign_lift_injective
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (hperiod : InjOn (X.projection ∘ G) (Ico (0 : ℝ) 1))
    (hg : Primitive g)
    {k : X.group} (hk : ¬ ∃ j : ℤ, k = g ^ j) :
    Function.Injective (fun t => cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G t))) := by
  intro s t he
  obtain ⟨u, m, n, j, rfl, rfl, h⟩ := compare_lift_parameters a G hG hperiod k k he
  have he' : g ^ j * k * g ^ m = g ^ (0 : ℤ) * k * g ^ n := by
    simpa only [zpow_zero, one_mul] using h
  rw [exponents_eq_of_transporter_eq a hg hk he']

/-- A foreign lift of an embedded cyclic curve misses the selected
lift of that same curve. -/
theorem foreign_lift_disjoint_base
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (hperiod : InjOn (X.projection ∘ G) (Ico (0 : ℝ) 1))
    {k : X.group} (hk : ¬ ∃ j : ℤ, k = g ^ j) :
    Disjoint (range (fun t => cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G t))))
      (range (cylinderPoint a ∘ G)) := by
  apply disjoint_left.mpr
  rintro _ ⟨s, rfl⟩ ⟨t, he⟩
  have h : cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G s)) = cylinderPoint a (((1 : X.group) : ℍ ≃ᵢ ℍ) (G t)) := by
    simpa using he.symm
  obtain ⟨u, m, n, j, _, _, h'⟩ := compare_lift_parameters a G hG hperiod k 1 h
  apply hk
  refine ⟨-j + n - m, ?_⟩
  rw [zpow_sub, zpow_add, zpow_neg]
  simp only [one_mul] at h'
  rw [← h']
  group

end Bolza.G4TorusSidesForeignLiftEmbedding
