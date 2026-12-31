/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.MarkedStabilizers
public import Bolza.ThinPartNativeDirichlet

/-! The same nearest-center cell for the arithmetic and triangle actions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.CenterCell

open Metric
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.MarkedStabilizers (center_stabilizer)
open Bolza.R2EOctagonBelyiSide.Points (center)
open ThinPartNativeDirichlet (cell)

theorem native_at_triangle_center (g : triangleGroup) :
    ∃ a : octagonGroup, (a : ℍ ≃ᵢ ℍ) center = (g : ℍ ≃ᵢ ℍ) center := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (q_generator (q g))
  have ha : g * (r ^ n)⁻¹ ∈ cyclicSides := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (g * (r ^ n)⁻¹) = 1
    rw [map_mul, map_inv, map_zpow, hn, mul_inv_cancel]
  let a : octagonGroup :=
    ⟨↑(g * (r ^ n)⁻¹), (mem_sides_iff _).mp ha⟩
  have hr : r ^ n ∈ MulAction.stabilizer triangleGroup center := by
    rw [center_stabilizer]
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩
  have hfix : ((r ^ n)⁻¹ : triangleGroup) • center = center :=
    MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer triangleGroup center).inv_mem hr)
  refine ⟨a, ?_⟩
  change (g * (r ^ n)⁻¹) • center = g • center
  rw [mul_smul, hfix]

theorem center_cell_eq : cell octagonGroup center = cell triangleGroup center := by
  ext z
  constructor
  · intro hz g
    obtain ⟨a, ha⟩ := native_at_triangle_center g
    rw [← ha]
    exact hz a
  · intro hz a
    exact hz ⟨(a : ℍ ≃ᵢ ℍ), octagon_le_triangle a.property⟩

theorem center_cell_preserved (k : triangleGroup) (hk : (k : ℍ ≃ᵢ ℍ) center = center)
    {z : ℍ} (hz : z ∈ cell octagonGroup center) :
    (k : ℍ ≃ᵢ ℍ) z ∈ cell octagonGroup center := by
  rw [center_cell_eq] at hz ⊢
  intro g
  have hf : (k : ℍ ≃ᵢ ℍ) ((↑(k⁻¹ * g) : ℍ ≃ᵢ ℍ) center) = (g : ℍ ≃ᵢ ℍ) center := by
    change (k * (k⁻¹ * g)) • center = g • center
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  calc
    dist ((k : ℍ ≃ᵢ ℍ) z) center = dist z center := by
      simpa only [hk] using (k : ℍ ≃ᵢ ℍ).dist_eq z center
    _ ≤ dist z ((↑(k⁻¹ * g) : ℍ ≃ᵢ ℍ) center) := hz (k⁻¹ * g)
    _ = dist ((k : ℍ ≃ᵢ ℍ) z) ((g : ℍ ≃ᵢ ℍ) center) := by
      rw [← hf, (k : ℍ ≃ᵢ ℍ).dist_eq]

end Bolza.R2EOctagonBelyiSide.CenterCell
