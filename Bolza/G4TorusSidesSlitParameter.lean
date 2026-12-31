/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesSlitCuffChart
import all Bolza.G4TorusSidesSlitCuffChart
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesSlitParameter

open Set Topology
open PaperSkeleton.BersDraft
open CutTopologyCuffCylinder (Radial)
open G4TorusSidesSlitCuffChart (slitDomain plane phase_openEmbedding)

/-- The coordinate embedding into the signed parameter cylinder. -/
def slitParameter (a : ℝ) (z : slitDomain a) : Radial × UnitAddCircle :=
  (⟨z.val.im, z.property.2⟩, (z.val.re : UnitAddCircle))

theorem slitParameter_openEmbedding (a : ℝ) : IsOpenEmbedding (slitParameter a) := by
  let P : Set (ℝ × ℝ) := Ioo a (a + 1) ×ˢ Radial
  let E : slitDomain a ≃ₜ (Ioo a (a + 1) × Radial) :=
    (plane.isEmbedding.homeomorphOfSubsetRange (s := P) (by
      rw [plane.surjective.range_eq]
      exact subset_univ P)).trans (Homeomorph.Set.prod _ _)
  let J := Homeomorph.prodComm (Ioo a (a + 1)) Radial
  exact (IsOpenEmbedding.id.prodMap (phase_openEmbedding a)).comp (E.trans J).isOpenEmbedding

theorem exists_slitParameter_center (θ : UnitAddCircle) :
    ∃ (a : ℝ) (z : slitDomain a), slitParameter a z = (CutTopologyCuffCylinder.center, θ) := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective θ
  let a : ℝ := t - 1 / 2
  let z : slitDomain a := ⟨(t : ℂ), by
    change (t : ℂ).re ∈ Ioo a (a + 1) ∧ (t : ℂ).im ∈ Radial
    rw [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩, CutTopologyCuffCylinder.center.property⟩⟩
  refine ⟨a, z, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    change (t : ℂ).im = 0
    exact Complex.ofReal_im t
  · change ((t : ℂ).re : UnitAddCircle) = θ
    rw [Complex.ofReal_re]
    exact ht

end Bolza.G4TorusSidesSlitParameter
