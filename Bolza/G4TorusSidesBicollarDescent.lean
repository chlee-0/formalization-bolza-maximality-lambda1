/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCollarSide
import Bolza.G4TorusSidesRadialShrink
import Bolza.G4PushOffTube
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesBicollarDescent

open Set Filter Metric Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open G4TorusSidesCollarSide G4TorusSidesRadialShrink
open G4PushOffTube (exists_relative_injective_tube)

private theorem exists_core_radius {Y : Type*} [TopologicalSpace Y]
    {C : Radial × UnitAddCircle → Y} (hc : Continuous C) {U : Set Y} (hU : IsOpen U)
    (hcore : range (fun θ : UnitAddCircle => C (CutTopologyCuffCylinder.center, θ)) ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ r < 2 ∧
      ∀ v : Radial × UnitAddCircle, |v.1.val| < r → C v ∈ U := by
  letI circlePeriodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hprod : ({CutTopologyCuffCylinder.center} : Set Radial) ×ˢ (univ : Set UnitAddCircle) ⊆ C ⁻¹' U := by
    intro p hp
    have h₀ : p.1 = CutTopologyCuffCylinder.center := mem_singleton_iff.mp hp.1
    exact hcore ⟨p.2, congrArg C (Prod.ext h₀.symm rfl)⟩
  obtain ⟨V, W, hV, _, hcenter, hW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hU.preimage hc) hprod
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV CutTopologyCuffCylinder.center (hcenter (mem_singleton _))
  let r := min 1 ε
  have hr : 0 < r := lt_min zero_lt_one hε
  have hr₂ : r < 2 := (min_le_left _ _).trans_lt one_lt_two
  refine ⟨r, hr, hr₂, fun p hp => hVW ⟨hball ?_, hW (mem_univ _)⟩⟩
  change dist p.1.val (0 : ℝ) < ε
  rw [Real.dist_eq, sub_zero]
  exact hp.trans_le (min_le_right _ _)

/-- A bicollar in a covering chart descends after shrinking if the
projection is injective on its core. The needed injectivity away from
the core follows from local injectivity and compactness. -/
theorem exists_bicollar_of_local_projection {Y : Type*} [TopologicalSpace Y]
    {X : Surface} {f : Y → X.carrier} (hf : Continuous f) (hopen : IsOpenMap f)
    (C : Radial × UnitAddCircle → Y) (hC : IsOpenEmbedding C)
    (hcore : InjOn f (range (fun θ : UnitAddCircle => C (CutTopologyCuffCylinder.center, θ))))
    (hlocal : ∀ y ∈ range (fun θ : UnitAddCircle => C (CutTopologyCuffCylinder.center, θ)),
      ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ InjOn f V) :
    ∃ F : Radial × UnitAddCircle → X.carrier,
      IsOpenEmbedding F ∧ collarCore F = f '' range (fun θ : UnitAddCircle => C (CutTopologyCuffCylinder.center, θ)) := by
  letI circlePeriodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let K := range (fun θ : UnitAddCircle => C (CutTopologyCuffCylinder.center, θ))
  have hK : IsCompact K :=
    isCompact_range (hC.continuous.comp (continuous_const.prodMk continuous_id))
  have htube : ∀ y ∈ K, ∃ V ∈ 𝓝 y, InjOn f (V ∩ (univ : Set Y)) := by
    intro y hy
    obtain ⟨V, hV, hyV, hi⟩ := hlocal y hy
    exact ⟨V, hV.mem_nhds hyV, hi.mono inter_subset_left⟩
  obtain ⟨U, hU, hKU, hu⟩ := exists_relative_injective_tube hf hK hcore htube
  have hi : InjOn f U := by simpa only [inter_univ] using hu
  obtain ⟨r, hr, hr₂, hbound⟩ := exists_core_radius hC.continuous hU hKU
  obtain ⟨S, hS, hfix, hrad⟩ := exists_core_fixed_shrink hr hr₂
  let F := f ∘ C ∘ S
  have hFu : ∀ p, C (S p) ∈ U := fun p => hbound (S p) (hrad p)
  have hFi : Function.Injective F := fun p q hpq =>
    hS.injective (hC.injective (hi (hFu p) (hFu q) hpq))
  refine ⟨F, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hf.comp (hC.continuous.comp hS.continuous)) hFi
    (hopen.comp (hC.isOpenMap.comp hS.isOpenMap)), ?_⟩
  have hF (θ : UnitAddCircle) : F (CutTopologyCuffCylinder.center, θ) = f (C (CutTopologyCuffCylinder.center, θ)) := by
    change f (C (S (CutTopologyCuffCylinder.center, θ))) = _
    rw [hfix]
  change range (fun θ => F (CutTopologyCuffCylinder.center, θ)) = f '' K
  exact (congrArg range (funext hF)).trans (range_comp f (fun θ => C (CutTopologyCuffCylinder.center, θ)))

end Bolza.G4TorusSidesBicollarDescent
