/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleIncidentPatchCover
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleIndexedEdgeCover

open Set Filter Topology Metric PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesicsLoops (projection_continuous)
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartFanTriangles
open TorusTwoHoledCutIndexedCore
open TorusSideHandleAffineCompression TorusSideHandleClosedReadout TorusSideHandleIncidentPatchCover
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c} {D : Core A}
variable {k : Fin D.count} {f : ℕ}

def compressedPoint (D : Core A) (k : Fin D.count) (y : D.side k) : D.piece k :=
  ⟨(D.compress k y).val, interior_subset (D.compress k y).property⟩

/-- The incident developments cover an actual ambient neighborhood of
an interior cut point. The local chart is the recorded compression
of its original side. -/
theorem indexed_interior_developments_cover (G : Fin f → C(FaceDomain, D.piece k))
    (P : Fin f → TrianglePatch X) (F : C((D.piece k), X.carrier))
    (hF : ExtendsInverseCompression D k F) (hface : ∀ q, AffineFaceCompression D k (P q) (G q))
    (hcover : (⋃ q, range (G q)) = univ) (w : ℍ) (hw : X.projection w ∈ D.side k)
    (g : {q : Fin f // compressedPoint D k ⟨X.projection w, hw⟩ ∈ range (G q)} → X.group)
    (hmark : ∀ q : {q : Fin f // compressedPoint D k ⟨X.projection w, hw⟩ ∈ range (G q)},
      w ∈ (g q : ℍ ≃ᵢ ℍ) '' triangle (P q.val).x (P q.val).p (P q.val).q) :
    (⋃ q : {q : Fin f // compressedPoint D k ⟨X.projection w, hw⟩ ∈ range (G q)},
      (g q : ℍ ≃ᵢ ℍ) '' triangle (P q.val).x (P q.val).p (P q.val).q) ∈ 𝓝 w := by
  let B := X.projection ⁻¹' D.side k
  have hB : IsOpen B := (D.sideOpen k).preimage (projection_continuous X)
  let L (u : B) : D.side k := ⟨X.projection u.val, u.property⟩
  let J (u : B) : D.piece k := compressedPoint D k (L u)
  have hL : Continuous L := ((projection_continuous X).comp continuous_subtypeVal).subtype_mk _
  have hJ : Continuous J :=
    (continuous_subtypeVal.comp ((D.compress k).continuous.comp hL)).subtype_mk _
  have hproj (u : B) : F (J u) = X.projection u.val := by
    exact (hF (D.compress k (L u))).trans
      (congrArg (fun y : D.side k => y.val) ((D.compress k).symm_apply_apply (L u)))
  have h := eventually_incident_developments_cover G P F
    (fun q t => readout_eq_projection_patchParam (P q) (G q) (hface q) F hF t)
      hcover J hJ hproj (⟨w, hw⟩ : B) g hmark
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h
  have hnb : ball w r ∩ B ∈ 𝓝 w := inter_mem (ball_mem_nhds w hr) (hB.mem_nhds hw)
  exact Filter.mem_of_superset hnb (by
    rintro u ⟨hu, huB⟩
    exact hs (show (⟨u, huB⟩ : B) ∈ ball (⟨w, hw⟩ : B) r from hu))

end Bolza.TorusSideHandleIndexedEdgeCover
