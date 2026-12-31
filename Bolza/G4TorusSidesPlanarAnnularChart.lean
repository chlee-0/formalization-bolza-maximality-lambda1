/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesAnnularInterior
import all Bolza.G4AmbientBridgeCylinderAnnulus
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesPlanarAnnularChart

open Set Topology G4TorusSidesAnnulusBank
open G4TorusSidesAnnularInterior
open Bolza.G4AmbientBridgeCylinderAnnulus (planar_frontier)

/-- In an open planar chart the intermediate levels of a closed
annulus are precisely its ambient interior. -/
theorem mem_interior_iff_of_open_plane_chart {Y : Type*} [TopologicalSpace Y]
    {A : Set Y} {f : Y → ℂ} (hf : IsOpenEmbedding f)
    (C : unitInterval × UnitAddCircle ≃ₜ A) (u : unitInterval × UnitAddCircle) :
    (C u).val ∈ interior A ↔ u.1 ∈ Ioo (0 : unitInterval) 1 := by
  let E := hf.isEmbedding.homeomorphImage A
  let G := C.trans E
  have he : (G u).val = f (C u).val := rfl
  letI periodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hr : range ((Subtype.val : (f '' A : Set ℂ) → ℂ) ∘ G) = f '' A := by
    rw [G.surjective.range_comp, Subtype.range_val]
  have hc : IsClosed (f '' A) := by
    rw [← hr]
    exact (isCompact_range (continuous_subtypeVal.comp G.continuous)).isClosed
  have h := mem_interior_iff G hc (planar_frontier hc G) u
  rw [he] at h
  have hpre : f ⁻¹' interior (f '' A) = interior A := by
    rw [hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous,
      Set.preimage_image_eq A hf.injective]
  have hm : f (C u).val ∈ interior (f '' A) ↔ (C u).val ∈ interior A := by
    change (C u).val ∈ f ⁻¹' interior (f '' A) ↔ _
    rw [hpre]
  exact hm.symm.trans h

end Bolza.G4TorusSidesPlanarAnnularChart
