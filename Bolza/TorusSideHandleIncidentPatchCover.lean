/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleDevelopedPatchChart
import Mathlib.Order.Filter.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleIncidentPatchCover

open Set Filter Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartFanTriangles
open TorusSideHandleAffineCompression TorusSideHandleDevelopedPatchChart
open scoped UpperHalfPlane

variable {X : Surface} {Y : Type} [TopologicalSpace Y] [T2Space Y] {f : ℕ}

private theorem eventually_faces_contain_center (G : Fin f → C(FaceDomain, Y))
    {B : Set ℍ} (J : B → Y) (hJ : Continuous J) (w : B) :
    ∀ᶠ u in 𝓝 w, ∀ q, J u ∈ range (G q) → J w ∈ range (G q) := by
  apply Filter.eventually_all.mpr
  intro q
  by_cases hw : J w ∈ range (G q)
  · exact Eventually.of_forall fun _ _ => hw
  · have hc := (isCompact_range (G q).continuous).isClosed
    filter_upwards [hJ.continuousAt.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hw)] with u hu hmem
    exact (hu hmem).elim

/-- A local chart into the cut is covered by the developed triangles
incident to its centre. The cut coordinate selects the correct bank
when two lifted boundary points have the same original projection. -/
theorem eventually_incident_developments_cover (G : Fin f → C(FaceDomain, Y))
    (P : Fin f → TrianglePatch X) (readout : Y → X.carrier)
    (hface : ∀ q t, readout (G q t) = X.projection (patchParam (P q) t))
    (hcover : (⋃ q, range (G q)) = univ)
    {B : Set ℍ} (J : B → Y) (hJ : Continuous J)
    (hproj : ∀ u : B, readout (J u) = X.projection u.val) (w : B)
    (g : {q : Fin f // J w ∈ range (G q)} → X.group)
    (hw : ∀ q : {q : Fin f // J w ∈ range (G q)},
      w.val ∈ (g q : ℍ ≃ᵢ ℍ) '' triangle (P q.val).x (P q.val).p (P q.val).q) :
    ∀ᶠ u in 𝓝 w, u.val ∈ ⋃ q : {q : Fin f // J w ∈ range (G q)},
      (g q : ℍ ≃ᵢ ℍ) '' triangle (P q.val).x (P q.val).p (P q.val).q := by
  have hpatch (q : {q : Fin f // J w ∈ range (G q)}) :
      ∀ᶠ u in 𝓝 w, X.projection u.val ∈ (P q.val).face →
        u.val ∈ (g q : ℍ ≃ᵢ ℍ) '' triangle (P q.val).x (P q.val).p (P q.val).q :=
    continuous_subtypeVal.continuousAt.eventually (eventually_mem_developed_patch (P q.val) (g q) (hw q))
  filter_upwards [eventually_faces_contain_center G J hJ w, Filter.eventually_all.mpr hpatch]
    with u hnear hlocal
  have hm : J u ∈ ⋃ q, range (G q) := by
    rw [hcover]
    exact mem_univ _
  obtain ⟨q, hq⟩ := mem_iUnion.mp hm
  let i : {q : Fin f // J w ∈ range (G q)} := ⟨q, hnear q hq⟩
  refine mem_iUnion.mpr ⟨i, hlocal i ?_⟩
  obtain ⟨t, ht⟩ := hq
  exact ⟨patchParam (P q) t, patchParam_mem_triangle (P q) t,
    (hface q t).symm.trans ((congrArg readout ht).trans (hproj u))⟩

end Bolza.TorusSideHandleIncidentPatchCover
