/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.RadialInitialInterval

open Set Topology

/-- An embedded radial interval beginning at the initial point of an
embedded arc and lying in that arc contains an initial part of it. -/
theorem exists_initial_arc_in_radial_range {Y : Type*} [TopologicalSpace Y]
    {R : ℝ} (hR : 0 < R) (f : unitInterval → Y) (hf : IsEmbedding f)
    (g : C(Icc (0 : ℝ) R, Y)) (hgi : Function.Injective g)
    (hzero : g ⟨0, le_rfl, hR.le⟩ = f 0) (hrange : range g ⊆ range f) :
    ∃ a : unitInterval, 0 < (a : ℝ) ∧ ∀ t : unitInterval,
      (t : ℝ) < (a : ℝ) → f t ∈ range g := by
  letI intervalPreconnected : PreconnectedSpace (Icc (0 : ℝ) R) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let e := hf.toHomeomorph
  let G : Icc (0 : ℝ) R → range f := fun r => ⟨g r, hrange (mem_range_self r)⟩
  let φ : Icc (0 : ℝ) R → unitInterval := e.symm ∘ G
  have hφ : Continuous φ := e.symm.continuous.comp (g.continuous.subtype_mk _)
  have hφf (r : Icc (0 : ℝ) R) : f (φ r) = g r :=
    congrArg (fun x : range f => x.val) (e.apply_symm_apply (G r))
  let r₀ : Icc (0 : ℝ) R := ⟨0, le_rfl, hR.le⟩
  let r₁ : Icc (0 : ℝ) R := ⟨R, hR.le, le_rfl⟩
  have hφ₀ : φ r₀ = 0 := hf.injective ((hφf r₀).trans hzero)
  have hφ₁ : 0 < (φ r₁ : ℝ) := by
    refine lt_of_le_of_ne (φ r₁).property.1 ?_
    intro h
    have he : φ r₁ = φ r₀ := (Subtype.ext h.symm : φ r₁ = 0).trans hφ₀.symm
    have hg : g r₁ = g r₀ := (hφf r₁).symm.trans ((congrArg f he).trans (hφf r₀))
    exact hR.ne' (congrArg (fun x : Icc (0 : ℝ) R => x.val) (hgi hg))
  refine ⟨φ r₁, hφ₁, fun t ht => ?_⟩
  let ψ : Icc (0 : ℝ) R → ℝ := fun r => (φ r).val
  have hψ : Continuous ψ := continuous_subtypeVal.comp hφ
  have hψ₀ : ψ r₀ = 0 := congrArg (fun x : unitInterval => x.val) hφ₀
  have hm : t.val ∈ Icc (ψ r₀) (ψ r₁) := ⟨hψ₀.symm ▸ t.property.1, ht.le⟩
  obtain ⟨r, hr⟩ := intermediate_value_univ r₀ r₁ hψ hm
  have hrt : φ r = t := Subtype.ext hr
  exact ⟨r, (hφf r).symm.trans (congrArg f hrt)⟩

end Bolza.PaperSkeleton.MetricPants.RadialInitialInterval
