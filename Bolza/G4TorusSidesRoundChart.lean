/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesDiskScale
public import Bolza.PaperSkeleton.Model
import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesRoundChart

open Set Metric Topology PaperSkeleton.Model
open ThinPartFermi (Plane)
open G4TorusSidesCrosscutRim G4TorusSidesDiskScale

/-- Complex coordinates on an open chart at the chosen surface point. -/
theorem exists_complex_chart {X : Surface} (x : X.carrier) :
    ∃ (U : Set X.carrier) (g : U → ℂ), IsOpen U ∧ x ∈ U ∧ IsOpenEmbedding g := by
  let E := chartAt Plane x
  let g : E.source → ℂ :=
    Complex.equivRealProdCLM.symm.toHomeomorph ∘ Subtype.val ∘ E.toHomeomorphSourceTarget
  exact ⟨E.source, g, E.open_source, mem_chart_source Plane x,
    Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding.comp
      (E.open_target.isOpenEmbedding_subtypeVal.comp E.toHomeomorphSourceTarget.isOpenEmbedding)⟩

variable {Y : Type*} [TopologicalSpace Y] {g : Y → ℂ} {z : ℂ} {r : ℝ}

/-- Restrict complex coordinates to a closed round disk in their range,
with unit-disk parameters. -/
@[no_expose] def pullDisk (hg : IsOpenEmbedding g) (hr : 0 < r)
    (hD : closedBall z r ⊆ range g) : Disk ≃ₜ (g ⁻¹' closedBall z r : Set Y) :=
  let E : Disk ≃ₜ (closedBall z r : Set ℂ) :=
    (diskScale z hr).subtype (fun _ => (diskScale_mem_closed hr).symm)
  E.trans (hg.isEmbedding.homeomorphOfSubsetRange hD).symm

theorem pullDisk_coordinates (hg : IsOpenEmbedding g) (hr : 0 < r)
    (hD : closedBall z r ⊆ range g) (w : Disk) :
    g (pullDisk hg hr hD w).val = diskScale z hr w.val := by
  let E : Disk ≃ₜ (closedBall z r : Set ℂ) :=
    (diskScale z hr).subtype (fun _ => (diskScale_mem_closed hr).symm)
  let G := hg.isEmbedding.homeomorphOfSubsetRange hD
  change g (G.symm (E w)).val = (E w).val
  calc
    _ = (G (G.symm (E w))).val :=
      (hg.isEmbedding.homeomorphOfSubsetRange_apply_coe hD _).symm
    _ = _ := congrArg Subtype.val (G.apply_symm_apply (E w))

end Bolza.G4TorusSidesRoundChart
