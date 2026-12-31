/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleAffineCompression
import Bolza.TorusSideHandleClosedAffineFibres
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.PaperSkeleton.Straightening.Simplicity
import all Bolza.PaperSkeleton.BersDraft.CutTopologyTriangleProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleDevelopedPatchChart

open Set Filter Topology PaperSkeleton.Model
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshExistNativeSimplex
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartAmbientCharts (branch)
open ThinPartFanTriangles
open TorusSideHandleAffineCompression TorusSideHandleClosedAffineFibres
open scoped UpperHalfPlane

variable {X : Surface}

theorem patchParam_mem_triangle (P : TrianglePatch X) (t : FaceDomain) :
    patchParam P t ∈ triangle P.x P.p P.q := by
  rw [patchParam_eq_nativeSimplexChart]
  exact (nativeSimplexChart P.x P.p P.q P.nondegenerate t).property

/-- A single open native branch works for the whole translated patch.
Within it, projected membership in the patch determines native membership. -/
theorem eventually_mem_developed_patch (P : TrianglePatch X) (g : X.group)
    {w : ℍ} (hw : w ∈ (g : ℍ ≃ᵢ ℍ) '' triangle P.x P.p P.q) :
    ∀ᶠ u in 𝓝 w, X.projection u ∈ P.face → u ∈ (g : ℍ ≃ᵢ ℍ) '' triangle P.x P.p P.q := by
  let H : ℍ ≃ᵢ ℍ := g
  let V := (branch X.group X.disjoint P.center).target
  have hW : IsOpen (H '' V) := H.toHomeomorph.isOpenMap V
    (branch X.group X.disjoint P.center).open_target
  have hm : w ∈ H '' V := image_mono P.inBranch hw
  filter_upwards [hW.mem_nhds hm] with u hu hP
  obtain ⟨v, hv, rfl⟩ := hu
  obtain ⟨z, hz, he⟩ := hP
  have he' : X.projection z = X.projection v := he.trans (projection_invariant X g v)
  have h := patch_injective X P.center (P.inBranch hz) hv he'
  exact ⟨z, hz, congrArg H h⟩

theorem exists_patch_motion_at_param (P : TrianglePatch X) (t : FaceDomain) {w : ℍ}
    (h : X.projection (patchParam P t) = X.projection w) :
    ∃ g : X.group, (g : ℍ ≃ᵢ ℍ) (patchParam P t) = w ∧
      w ∈ (g : ℍ ≃ᵢ ℍ) '' triangle P.x P.p P.q := by
  obtain ⟨g, hg⟩ := (projection_eq_iff_deck X _ _).mp h
  exact ⟨g, hg, patchParam P t, patchParam_mem_triangle P t, hg⟩

end Bolza.TorusSideHandleDevelopedPatchChart
