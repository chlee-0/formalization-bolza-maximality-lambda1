/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCyclicDeckHits
public import Bolza.G4AmbientBridgePower
import Bolza.PaperSkeleton.Straightening.Simplicity
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesForeignLift

open Set Topology
open PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open PaperSkeleton.Straightening.AxisTranslations (Primitive)
open PaperSkeleton.Straightening.Simplicity (reduce_period)
open G4AmbientBridgeCylinder
open G4TorusSidesCyclicDeckHits (exists_finite_period_transporters)
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

private theorem exponents_eq_of_transporter_eq (a : AxisData X g) (hg : Primitive g)
    {k : X.group} (hk : ¬ ∃ j : ℤ, k = g ^ j) {m m' n n' : ℤ}
    (h : g ^ m * k * g ^ n = g ^ m' * k * g ^ n') : n = n' := by
  by_contra hn
  apply hk
  apply G4AmbientBridgePower.cyclic_of_power_relation a hg (sub_ne_zero.mpr hn)
    (m := m' - m)
  rw [zpow_sub, zpow_sub]
  calc
    k * (g ^ n * (g ^ n')⁻¹) * k⁻¹ =
        (g ^ m)⁻¹ * (g ^ m * k * g ^ n) * (g ^ n')⁻¹ * k⁻¹ := by group
    _ = (g ^ m)⁻¹ * g ^ m' := by rw [h]; group
    _ = (g ^ m') * (g ^ m)⁻¹ :=
      ((((Commute.refl g).zpow_left m).zpow_right m').inv_left).eq

/-- A foreign lift of the same cyclic class visits a compact cylinder
region during only finitely many periods. -/
theorem finite_periods_meeting_compact (a : AxisData X g) (hg : Primitive g)
    (G : C(ℝ, ℍ)) (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    {k : X.group} (hk : ¬ ∃ j : ℤ, k = g ^ j)
    {K : Set Cylinder} (hK : IsCompact K) :
    {n : ℤ | ∃ u ∈ Icc (0 : ℝ) 1,
      cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G (u + n))) ∈ K}.Finite := by
  obtain ⟨B, hB, hhit⟩ := exists_finite_period_transporters a G hG hK
  let N := {n : ℤ | ∃ u ∈ Icc (0 : ℝ) 1,
    cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G (u + n))) ∈ K}
  have h (n : N) : ∃ m : ℤ, g ^ m * k * g ^ n.val ∈ B := by
    obtain ⟨u, hu, hK'⟩ := n.property
    exact hhit k n.val u hu hK'
  choose m hm using h
  let F : N → B := fun n => ⟨g ^ m n * k * g ^ n.val, hm n⟩
  have hinj : Function.Injective F := fun n p hp =>
    Subtype.ext (exponents_eq_of_transporter_eq a hg hk (congrArg Subtype.val hp))
  letI finiteTransporters : Finite B := hB.to_subtype
  exact finite_coe_iff.mp (Finite.of_injective F hinj)

/-- The real parameters of a foreign lift over a compact cylinder
region form a compact set. This applies to the entire translated
curve, including the intervals between its integer parameters. -/
theorem isCompact_preimage_of_foreign_lift (a : AxisData X g) (hg : Primitive g)
    (G : C(ℝ, ℍ)) (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    {k : X.group} (hk : ¬ ∃ j : ℤ, k = g ^ j)
    {K : Set Cylinder} (hK : IsCompact K) :
    IsCompact ((fun t => cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G t))) ⁻¹' K) := by
  let H (t : ℝ) := cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G t))
  let N := {n : ℤ | ∃ u ∈ Icc (0 : ℝ) 1, H (u + n) ∈ K}
  have hN : N.Finite := finite_periods_meeting_compact a hg G hG hk hK
  have hcover : H ⁻¹' K ⊆ ⋃ n ∈ N, Icc (n : ℝ) (n + 1) := by
    intro t ht
    obtain ⟨u, n, hu, he⟩ := reduce_period 0 t
    rw [zero_add] at hu
    have hn : n ∈ N := ⟨u, ⟨hu.1, hu.2.le⟩, by
      change H (u + n) ∈ K
      exact he ▸ ht⟩
    refine mem_iUnion₂.mpr ⟨n, hn, ?_⟩
    rw [he]
    exact ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  have hc : IsCompact (⋃ n ∈ N, Icc (n : ℝ) (n + 1)) :=
    hN.isCompact_biUnion (fun _ _ => isCompact_Icc)
  have hH : Continuous H := (cylinderPoint_openQuotient a).continuous.comp
    ((k : ℍ ≃ᵢ ℍ).continuous.comp G.continuous)
  exact hc.of_isClosed_subset (hK.isClosed.preimage hH) hcover

end Bolza.G4TorusSidesForeignLift
