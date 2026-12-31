/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberRadial
public import Mathlib.Analysis.Complex.Basic
import all Bolza.CutMeshPlanarNormalLocalCapTransport
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaChamberTargetCoordinates

open Set Topology
open scoped Pointwise
open CutMeshPlanarNormalCapGauge CutMeshPlanarNormalChamberRadial
open CutMeshPlanarNormalLocalCapTransport

private theorem image_self_of_fixed_off_interior (E : ℂ ≃ₜ ℂ) (C : Set ℂ)
    (hE : ∀ x ∉ interior C, E x = x) : E '' C = C := by
  have he : E '' Cᶜ = Cᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hE y (fun h => hy (interior_subset h))]
      exact hy
    · intro hx
      exact ⟨x, hx, hE x (fun h => hx (interior_subset h))⟩
  rw [image_compl_eq E.bijective] at he
  simpa only [compl_compl] using congrArg (fun s : Set ℂ => sᶜ) he

/-- A compact convex chamber with a designated convex cap has
centered radial coordinates carrying the radius-one-half cap to
that very cap. The change of coordinates on the outer chamber
frontier is just the translation back to the original center. -/
theorem exists_chamber_target_coordinates {C K : Set ℂ}
    (hc : IsCompact C) (hv : Convex ℝ C)
    (hK : IsCompact K) (hKv : Convex ℝ K) (hn : (interior K).Nonempty)
    (hsub : K ⊆ interior C) :
    ∃ (U : CenteredBody ℂ) (G : ℂ ≃ₜ ℂ) (c : ℂ), G '' U.carrier = C ∧
      G '' radialCap U (1 / 2) = K ∧ ∀ x ∈ frontier U.carrier, G x = c + x := by
  obtain ⟨c, hcK⟩ := hn
  let L : ℂ ≃ₜ ℂ := Homeomorph.addLeft (-c)
  let U := centered C c hc hv (hsub (interior_subset hcK))
  let K₀ := L '' K
  have hcarrier : U.carrier = L '' C := rfl
  have h0K : (0 : ℂ) ∈ interior K₀ := by
    change (0 : ℂ) ∈ interior (L '' K)
    rw [← L.image_interior]
    exact ⟨c, hcK, neg_add_cancel c⟩
  have hK₀c : IsCompact K₀ := hK.image L.continuous
  have hK₀v : Convex ℝ K₀ := by
    change Convex ℝ ((-c) +ᵥ K)
    exact hKv.vadd (-c)
  have hK₀sub : K₀ ⊆ interior U.carrier := by
    rw [hcarrier, ← L.image_interior]
    exact image_mono hsub
  let P : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hlt : (1 / 2 : ℝ) < 1 := by norm_num
  have hUc : IsCompact U.carrier := by rw [hcarrier]; exact hc.image L.continuous
  have hPc : IsCompact (radialCap U (1 / 2)) := hUc.image P.continuous
  have hPv : Convex ℝ (radialCap U (1 / 2)) :=
    U.convex.linear_image ((1 / 2 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ))
  have h0P : (0 : ℂ) ∈ interior (radialCap U (1 / 2)) := by
    exact (mem_interior_radialCap_iff_gauge U hpos _).mpr (by rw [gauge_zero]; exact hpos)
  obtain ⟨E, hE, hfix⟩ := exists_supported_cap_transport hPc hK₀c hUc hPv hK₀v U.convex
    h0P h0K (radialCap_subset_interior U hpos hlt) hK₀sub
  have hEC := image_self_of_fixed_off_interior E U.carrier hfix
  refine ⟨U, E.trans L.symm, c, ?_, ?_, ?_⟩
  · change (L.symm ∘ E) '' U.carrier = C
    rw [image_comp, hEC, hcarrier, image_image] <;> simp [Function.comp_def]
  · change (L.symm ∘ E) '' radialCap U (1 / 2) = K
    rw [image_comp, hE]
    unfold K₀
    rw [image_image] <;> simp [Function.comp_def]
  · intro x hx
    change L.symm (E x) = c + x
    rw [hfix x hx.2]
    change -(-c) + x = c + x
    rw [neg_neg]

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaChamberTargetCoordinates
