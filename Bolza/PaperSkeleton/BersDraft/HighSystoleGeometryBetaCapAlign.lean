/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapCenters
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapAlign

open Set Topology Filter
open HighSystoleGeometryBetaCapCenters

variable {ι : Type*} [Finite ι]

private theorem exists_fresh_centers {U : Set ℂ} (ho : IsOpen U) (hn : U.Nonempty)
    (c d : ι → ℂ) : ∃ m : ι → ℂ, Function.Injective m ∧ (∀ i, m i ∈ U) ∧
      Disjoint (range c) (range m) ∧ Disjoint (range m) (range d) := by
  classical
  letI centersFintype : Fintype ι := Fintype.ofFinite ι
  let D := range c ∪ range d
  have hf : D.Finite := (finite_range c).union (finite_range d)
  obtain ⟨x, hx⟩ := hn
  have hU : U.Infinite := infinite_of_mem_nhds x (ho.mem_nhds hx)
  have hInf : (U \ D).Infinite := by
    intro hs
    apply hU
    exact (hs.union hf).subset (fun x hx => by
      by_cases hD : x ∈ D
      · exact Or.inr hD
      · exact Or.inl ⟨hx, hD⟩)
  let e := Set.Infinite.natEmbedding (U \ D) hInf
  let m (i : ι) := (e (Fintype.equivFin ι i).val).val
  have hm (i : ι) : m i ∈ U \ D := (e _).property
  refine ⟨m, fun i j he => (Fintype.equivFin ι).injective ?_, fun i => (hm i).1, ?_, ?_⟩
  · exact Fin.ext (e.injective (Subtype.ext he))
  · apply disjoint_left.mpr
    rintro _ hx ⟨i, rfl⟩
    exact (hm i).2 (Or.inl hx)
  · apply disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ hx
    exact (hm i).2 (Or.inr hx)

/-- Align centers even when the original and target configurations share
some points. A fresh configuration keeps the two moves disjoint. -/
theorem exists_align_centers {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hn : U.Nonempty) (c d : ι → ℂ) (hc' : Function.Injective c) (hd' : Function.Injective d)
    (hcu : ∀ i, c i ∈ U) (hdu : ∀ i, d i ∈ U) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ x ∉ U, H x = x) ∧
      ∀ i, H (c i) = d i ∧ (∀ᶠ x in 𝓝 (c i), dist (H x) (d i) = dist x (c i)) := by
  obtain ⟨m, hm, hmu, hcm, hmd⟩ := exists_fresh_centers ho hn c d
  obtain ⟨H, A, _, hAU, hfix, hH⟩ := exists_move_disjoint_centers ho hc c m hc' hm hcm hcu hmu
  obtain ⟨G, B, _, hBU, gfix, hG⟩ := exists_move_disjoint_centers ho hc m d hm hd' hmd hmu hdu
  refine ⟨H.trans G, fun x hx => ?_, fun i => ?_⟩
  · change G (H x) = x
    rw [hfix x (fun h => hx (hAU h)), gfix x (fun h => hx (hBU h))]
  · have ht : Tendsto H (𝓝 (c i)) (𝓝 (m i)) := by
      rw [← (hH i).1]
      exact H.continuous.continuousAt.tendsto
    refine ⟨?_, ?_⟩
    · change G (H (c i)) = d i
      rw [(hH i).1, (hG i).1]
    · filter_upwards [(hH i).2, ht.eventually (hG i).2] with x h₁ h₂
      exact h₂.trans h₁

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCapAlign
