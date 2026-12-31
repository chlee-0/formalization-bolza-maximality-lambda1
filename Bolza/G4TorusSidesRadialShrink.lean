/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesRadialShrink

open Set Topology
open PaperSkeleton.BersDraft
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)

private theorem shrink_bound {r : ℝ} (hr : 0 < r) (s : Radial) :
    |(r / 2) * s.val| < r := by
  have hs : |s.val| < 2 := abs_lt.mpr s.property
  rw [abs_mul, abs_of_pos (half_pos hr)]
  have h := mul_lt_mul_of_pos_left hs (half_pos hr)
  linarith only [h]

private def shrinkRadial {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) (s : Radial) : Radial :=
  ⟨(r / 2) * s.val, abs_lt.mp ((shrink_bound hr s).trans hr₂)⟩

private theorem shrinkRadial_openEmbedding {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) :
    IsOpenEmbedding (shrinkRadial hr hr₂) := by
  apply IsOpenEmbedding.of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal
  exact (Homeomorph.mulLeft₀ (r / 2) (half_pos hr).ne').isOpenEmbedding.comp
    isOpen_Ioo.isOpenEmbedding_subtypeVal

/-- Uniformly narrow the radial coordinate without changing any point
of the angular core. -/
theorem exists_core_fixed_shrink {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) :
    ∃ S : Radial × UnitAddCircle → Radial × UnitAddCircle, IsOpenEmbedding S ∧
      (∀ θ, S (CutTopologyCuffCylinder.center, θ) = (CutTopologyCuffCylinder.center, θ)) ∧ ∀ p, |(S p).1.val| < r := by
  let S : Radial × UnitAddCircle → Radial × UnitAddCircle :=
    fun p => (shrinkRadial hr hr₂ p.1, p.2)
  have hS : IsOpenEmbedding S :=
    (shrinkRadial_openEmbedding hr hr₂).prodMap IsOpenEmbedding.id
  have hcentre : shrinkRadial hr hr₂ CutTopologyCuffCylinder.center = CutTopologyCuffCylinder.center := Subtype.ext (mul_zero (r / 2))
  exact ⟨S, hS, fun θ => Prod.ext hcentre rfl, fun p => shrink_bound hr p.1⟩

end Bolza.G4TorusSidesRadialShrink
