/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCapGauge
import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberRadial

open Set Topology
open CutMeshPlanarNormalCapGauge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smaller convex cap with the same interior center as the chamber. -/
def radialCap (U : CenteredBody V) (ρ : ℝ) : Set V :=
  (fun x : V => ρ • x) '' U.carrier

theorem mem_radialCap_iff_gauge (U : CenteredBody V) {ρ : ℝ} (hρ : 0 < ρ) (x : V) :
    x ∈ radialCap U ρ ↔ gauge U.carrier x ≤ ρ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [gauge_smul_of_nonneg hρ.le, smul_eq_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left ((mem_body_iff_gauge U y).mp hy) hρ.le
  · intro hx
    refine ⟨ρ⁻¹ • x, (mem_body_iff_gauge U _).mpr ?_, ?_⟩
    · rw [gauge_smul_of_nonneg (inv_nonneg.mpr hρ.le), smul_eq_mul]
      simpa only [inv_mul_cancel₀ hρ.ne'] using mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hρ.le)
    · change ρ • (ρ⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]

theorem mem_interior_radialCap_iff_gauge (U : CenteredBody V) {ρ : ℝ} (hρ : 0 < ρ) (x : V) :
    x ∈ interior (radialCap U ρ) ↔ gauge U.carrier x < ρ := by
  let F : V ≃ₜ V := Homeomorph.smulOfNeZero ρ hρ.ne'
  change x ∈ interior (F '' U.carrier) ↔ _
  rw [← F.image_interior]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change gauge U.carrier (ρ • y) < ρ
    rw [gauge_smul_of_nonneg hρ.le, smul_eq_mul]
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left ((gauge_lt_one_iff_mem_interior U.convex U.zero_nhds).mpr hy) hρ
  · intro hx
    refine ⟨ρ⁻¹ • x, (gauge_lt_one_iff_mem_interior U.convex U.zero_nhds).mp ?_, ?_⟩
    · rw [gauge_smul_of_nonneg (inv_nonneg.mpr hρ.le), smul_eq_mul]
      simpa only [inv_mul_cancel₀ hρ.ne'] using mul_lt_mul_of_pos_left hx (inv_pos.mpr hρ)
    · change ρ • (ρ⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]

theorem frontier_radialCap (U : CenteredBody V) {ρ : ℝ} (hρ : 0 < ρ) :
    frontier (radialCap U ρ) = {x | gauge U.carrier x = ρ} := by
  have hclosed : IsClosed (radialCap U ρ) := by
    change IsClosed ((Homeomorph.smulOfNeZero ρ hρ.ne' : V ≃ₜ V) '' U.carrier)
    exact (Homeomorph.smulOfNeZero ρ hρ.ne' : V ≃ₜ V).isClosedMap _ U.closed
  rw [frontier, hclosed.closure_eq]
  ext x
  change (x ∈ radialCap U ρ ∧ x ∉ interior (radialCap U ρ)) ↔ gauge U.carrier x = ρ
  rw [mem_radialCap_iff_gauge U hρ, mem_interior_radialCap_iff_gauge U hρ, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem radialCap_subset_interior (U : CenteredBody V) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    radialCap U ρ ⊆ interior U.carrier := by
  intro x hx
  exact (gauge_lt_one_iff_mem_interior U.convex U.zero_nhds).mp
    (((mem_radialCap_iff_gauge U hρ _).mp hx).trans_lt hρ₁)

/-- Filling one chamber is coning its frontier to the center. Every nonzero
point has one positive radial parameter and one frontier point. -/
theorem radial_chamber_point (U : CenteredBody V) {x : V} (hx : x ∈ U.carrier) (h₀ : x ≠ 0) :
    ∃! a : ↥(Ioc (0 : ℝ) 1) × ↥(frontier U.carrier), a.1.val • a.2.val = x := by
  have hg := gauge_pos_of_ne U h₀
  let g : ↥(Ioc (0 : ℝ) 1) := ⟨gauge U.carrier x, hg, (mem_body_iff_gauge U _).mp hx⟩
  let y : ↥(frontier U.carrier) :=
    ⟨direction U x, (gauge_eq_one_iff_mem_frontier U.convex U.zero_nhds).mp (gauge_direction U h₀)⟩
  refine ⟨(g, y), radius_smul_direction U h₀, ?_⟩
  rintro ⟨r, w⟩ hw
  have hg₁ := (gauge_eq_one_iff_mem_frontier U.convex U.zero_nhds).mpr w.property
  have hr' : 0 < r.val := r.property.1
  have he : gauge U.carrier (r.val • w.val) = r.val := by
    rw [gauge_smul_of_nonneg hr'.le, smul_eq_mul, hg₁, mul_one]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change r.val = gauge U.carrier x
    rw [← he]
    exact congrArg (gauge U.carrier) hw
  · change w.val = direction U x
    rw [← direction_smul_unit U hg₁ hr']
    exact congrArg (direction U) hw

end Bolza.CutMeshPlanarNormalChamberRadial
