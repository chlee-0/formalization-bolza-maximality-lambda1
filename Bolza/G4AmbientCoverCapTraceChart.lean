/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesLocalStraightening

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverCapTraceChart

open Set Topology PaperSkeleton.Model
open G4TorusSidesLocalStraightening (exists_local_straight_chart)

/-- A moving point in the slit chart has a second planar chart inside
the given cap band in which the moving trace is a straight chord. -/
theorem exists_cap_trace_chart {X : Surface} {x : X.carrier}
    (p : Path x x) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    {O W : Set ℂ} (hO : IsOpen O) (F : O → X.carrier) (hF : IsOpenEmbedding F)
    (hW : IsOpen W) {z : O} (hzW : z.val ∈ W) (hzP : F z ∈ range p) :
    ∃ (U : Set ℂ) (g : U → ℂ) (a b : ℂ), IsOpen U ∧ z.val ∈ U ∧ U ⊆ W ∧
      IsOpenEmbedding g ∧ a ≠ b ∧
      ∀ u : U, u.val ∈ (Subtype.val : O → ℂ) '' (F ⁻¹' range p) ↔
        g u ∈ range (Path.segment a b) := by
  obtain ⟨D, f, a, b, hD, hzD, hf, _, _, _, hab, hftrace⟩ :=
    exists_local_straight_chart p hp hzP
  let v : O → ℂ := Subtype.val
  let A := F ⁻¹' D ∩ v ⁻¹' W
  let U := v '' A
  have hA : IsOpen A := (hD.preimage hF.continuous).inter (hW.preimage continuous_subtypeVal)
  have hU : IsOpen U := hO.isOpenEmbedding_subtypeVal.isOpenMap _ hA
  have hUO : U ⊆ O := by
    rintro _ ⟨w, _, rfl⟩
    exact w.property
  let i : U → O := Set.inclusion hUO
  have hii : IsOpenEmbedding i := by
    apply IsOpenEmbedding.of_comp _ hO.isOpenEmbedding_subtypeVal
    exact hU.isOpenEmbedding_subtypeVal
  have hiA (u : U) : i u ∈ A := by
    obtain ⟨w, hw, he⟩ := u.property
    have hwi : w = i u := Subtype.ext he
    rw [← hwi]
    exact hw
  let j (u : U) : D := ⟨F (i u), (hiA u).1⟩
  have hj : IsOpenEmbedding j := by
    apply IsOpenEmbedding.of_comp _ hD.isOpenEmbedding_subtypeVal
    exact hF.comp hii
  refine ⟨U, f ∘ j, a, b, hU, ⟨z, ⟨hzD, hzW⟩, rfl⟩, ?_, hf.comp hj, hab, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hw.2
  · intro u
    have htrace : u.val ∈ v '' (F ⁻¹' range p) ↔ F (i u) ∈ range p := by
      constructor
      · rintro ⟨w, hw, he⟩
        have hwi : w = i u := Subtype.ext he
        change F w ∈ range p at hw
        rwa [← hwi]
      · exact fun h => ⟨i u, h, rfl⟩
    exact htrace.trans (hftrace (j u))

end Bolza.G4AmbientCoverCapTraceChart
