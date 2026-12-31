/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaChamberTargetCoordinates
public import Bolza.CutMeshPlanarNormalCuffChamberPatch
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaChamberTargetShell

open Set
open CutMeshPlanarNormalCapGauge CutMeshPlanarNormalChamberRadial
open CutMeshPlanarNormalCuffChamberPatch HighSystoleGeometryBetaChamberTargetCoordinates
open PeakMarkedChart.AnnularSlit (angle)

/-- The target shell uses the designated cap, and its height-one
edge uses the specified outer angle. Its only extra fibres are
those prescribed on the height-zero edge. -/
theorem exists_chamber_target_shell {C K : Set ℂ}
    (hc : IsCompact C) (hv : Convex ℝ C)
    (hK : IsCompact K) (hKv : Convex ℝ K) (hn : (interior K).Nonempty)
    (hsub : K ⊆ interior C) (A : UnitAddCircle ≃ₜ ↥(frontier C))
    (g : unitInterval → unitInterval) (hg : Continuous g) (hm : Monotone g)
    (h₀ : g 0 = 0) (h₁ : g 1 = 1) :
    ∃ f : unitInterval × unitInterval → ℂ,
      Continuous f ∧ range f = C \ interior K ∧
      (∀ x, f (1, x) = (A (angle x)).val) ∧
      (∀ t x, f (t, x) ∈ frontier C ↔ t = 1) ∧
      (∀ t x, f (t, x) ∈ frontier K ↔ t = 0) ∧
      ∀ t s x y, f (t, x) = f (s, y) ↔ t = s ∧
        ((t = 0 ∧ angle (g x) = angle (g y)) ∨ (t ≠ 0 ∧ angle x = angle y)) := by
  obtain ⟨U, G, _, hC, hcap, _⟩ := exists_chamber_target_coordinates hc hv hK hKv hn hsub
  have hfront : G '' frontier U.carrier = frontier C := by rw [G.image_frontier, hC]
  have hinner : G '' frontier (radialCap U (1 / 2)) = frontier K := by
    rw [G.image_frontier, hcap]
  let E := (G.image (frontier U.carrier)).trans (Homeomorph.setCongr hfront)
  have hE (z : ↥(frontier U.carrier)) : (E z).val = G z.val := rfl
  obtain ⟨f, hf, hr, htop, _, ho, hi, hff⟩ := exists_cuff_chamber_patch U
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (A.trans E.symm)
    g hg hm h₀ h₁
  refine ⟨G ∘ f, G.continuous.comp hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [range_comp, hr, image_sdiff G.injective, G.image_interior, hC, hcap]
  · intro x
    change G (f (1, x)) = _
    rw [htop x]
    exact (hE (E.symm (A (angle x)))).symm.trans
      (congrArg Subtype.val (E.apply_symm_apply (A (angle x))))
  · intro t x
    change G (f (t, x)) ∈ frontier C ↔ _
    rw [← hfront]
    exact ⟨fun h => by
      obtain ⟨z, hz, he⟩ := h
      exact (ho t x).mp (G.injective he ▸ hz),
      fun h => mem_image_of_mem _ ((ho t x).mpr h)⟩
  · intro t x
    change G (f (t, x)) ∈ frontier K ↔ _
    rw [← hinner]
    exact ⟨fun h => by
      obtain ⟨z, hz, he⟩ := h
      exact (hi t x).mp (G.injective he ▸ hz),
      fun h => mem_image_of_mem _ ((hi t x).mpr h)⟩
  · intro t s x y
    change G (f (t, x)) = G (f (s, y)) ↔ _
    exact G.injective.eq_iff.trans (hff t s x y)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaChamberTargetShell
