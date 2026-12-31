/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeLoopCircle
import all Bolza.CutMeshPlanarNormalRimPuncture

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesPuncturedLift

open Set
open G4AmbientBridgeLoopCircle (exists_circle_of_loop)
open CutMeshPlanarNormalRimPuncture (circle_puncture_preconnected)

/-- A simple closed trace cut at one point remains preconnected. -/
theorem punctured_loop_preconnected {Y : Type*} [TopologicalSpace Y] {z : Y}
    (Q : Path z z) (hQ : InjOn Q {t : unitInterval | (t : ℝ) < 1})
    {w : Y} (hw : w ∈ range Q) :
    IsPreconnected (range Q \ {w}) := by
  obtain ⟨f, hfi, hf⟩ := exists_circle_of_loop Q hQ
  obtain ⟨θ, rfl⟩ := hf.symm.subset hw
  have h : f '' ({θ} : Set UnitAddCircle)ᶜ = range Q \ {f θ} := by
    ext y
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨hf.subset (mem_range_self φ),
        fun hm => hφ (mem_singleton_iff.mpr (hfi (mem_singleton_iff.mp hm)))⟩
    · rintro ⟨hy, hne⟩
      obtain ⟨φ, rfl⟩ := hf.symm.subset hy
      exact ⟨φ, fun hm => hne (mem_singleton_iff.mpr (congrArg f (mem_singleton_iff.mp hm))),
        rfl⟩
  rw [← h]
  exact (circle_puncture_preconnected θ).image f f.continuous.continuousOn

end Bolza.G4TorusSidesPuncturedLift
