/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityVolumeDensity
public import Mathlib.Topology.Order.Compact
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.LocalMaximalitySourceDensityBounds
open Topology Set Filter MeasureTheory
open scoped ENNReal
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
/-- A literal positive continuous density has positive lower and finite upper endpoints on one compact source. -/
theorem positive_bounds (r : M → ℝ) (hr : Continuous r) (hp : ∀ x,0<r x) :
    ∃ a b : ℝ,0<a ∧ 0<b ∧ ∀ x,a≤r x ∧ r x≤b := by
  obtain ⟨x,hx,hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set M).Nonempty) hr.continuousOn
  obtain ⟨y,hy,hmax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (Set.univ : Set M).Nonempty) hr.continuousOn
  exact ⟨r x,r y,hp x,hp y,fun z => ⟨hmin (Set.mem_univ z),hmax (Set.mem_univ z)⟩⟩
variable [MeasurableSpace M] [BorelSpace M]
/-- Actual positive-density volume equality derives finite domination in both directions.
These constants are for one compact source, not a parameter-uniform neighborhood. -/
theorem finite_domination (mu nu : Measure M) (r : M → ℝ) (hr : Continuous r) (hp : ∀ x,0<r x)
    (hvol : nu=mu.withDensity (fun x => ENNReal.ofReal (r x))) :
    ∃ c d : ℝ≥0∞,c≠∞ ∧ d≠∞ ∧ nu≤c • mu ∧ mu≤d • nu := by
  obtain ⟨a,b,ha,hb,H⟩ := positive_bounds r hr hp
  have hback : mu=nu.withDensity (fun x => ENNReal.ofReal ((r x)⁻¹)) := by
    rw [hvol]
    have he : (fun x => ENNReal.ofReal ((r x)⁻¹))=(fun x => (ENNReal.ofReal (r x))⁻¹) :=
      funext (fun x => ENNReal.ofReal_inv_of_pos (hp x))
    rw [he]
    exact (LocalMaximalityVolumeDensity.inverse_cancel (fun x => ENNReal.ofReal (r x))
      (ENNReal.measurable_ofReal.comp hr.measurable)
      (fun x => ne_of_gt (ENNReal.ofReal_pos.mpr (hp x))) (fun _ => by simp) mu).symm
  refine ⟨ENNReal.ofReal b,ENNReal.ofReal a⁻¹,by simp,by simp,?_,?_⟩
  · rw [hvol,← withDensity_const]
    exact withDensity_mono (Eventually.of_forall (fun x => ENNReal.ofReal_le_ofReal (H x).2))
  · rw [hback,← withDensity_const]
    exact withDensity_mono (Eventually.of_forall (fun x => ENNReal.ofReal_le_ofReal
      (inv_anti₀ ha (H x).1)))
end Bolza.LocalMaximalitySourceDensityBounds
