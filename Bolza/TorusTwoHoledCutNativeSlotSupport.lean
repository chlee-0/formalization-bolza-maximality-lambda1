/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutNumberedLeafReadout
import Bolza.TorusTwoHoledCutRefinedInteriorContact
import all Bolza.TorusSideHandleAffineSlots
import Bolza.TorusSideHandleDevelopedPatchChart
import all Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletCuffs
import all Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierSpokeSupport
import Bolza.PaperSkeleton.MetricPants.LiftedSupports

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutNativeSlotSupport

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshCellRealization CutMeshTriangleBoundary CutMeshEqualityPantsNativeRefinement
open CutTopologyTriangleProjection (TrianglePatch)
open CutTopologyCuffAxes CutTopologyDirichletCuffs CutTopologyDirichletChambers
open CutTopologyDirichletLines CutTopologyPolygonBoundary CutTopologyFrontierSpokeSupport
open CutTopologyCellRegions
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open PaperSkeleton.MetricPants.LiftedSupports (orientedScore orientedScore_affine orientedScore_zero)
open ThinPartFanMeasure ThinPartFanTriangles ThinPartNativeHalfspaces
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutClippedTriangles TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutRefinedInteriorContact TorusTwoHoledCutLabelledFan
open TorusTwoHoledCutCoherentFaces
open TorusSideHandleAffineSlots TorusSideHandleClosedCorners TorusSideHandleAffineCompression
open TorusSideHandleDevelopedPatchChart
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}
variable {P : MarkedClipping c o} {d : ℕ}

private theorem nativeSlot_mem_spoke (T : TrianglePatch X) (i : Fin 3) (t : EdgeDomain) :
    nativeSlot T i t ∈ spoke (nativeSlot T i (StdSimplex.single 0))
      (nativeSlot T i (StdSimplex.single 1)) := by
  rw [nativeSlot_single, nativeSlot_single]
  apply (spoke_mem_iff _ _ _).mpr
  have h₀ : sideCorner i (0 : Fin 2) = i := by simp [sideCorner]
  have h₁ : sideCorner i (1 : Fin 2) = i + 1 := by simp [sideCorner]
  rw [h₀, h₁, segment_eq_image]
  exact ⟨t.weights 1, ⟨t.weights_nonneg 1, t.weights_apply_le_one 1⟩, (slot_coordinates T i t).symm⟩

private theorem parent_coordinates (q : RefinedFace P d) {u : ℍ} (hu : u ∈ q.2.val.region) :
    coordinates u ∈ weakRegion P.axes o (P.center q.1.1).val := by
  rw [P.region_eq q.1.1]
  exact triangle_subset_region P q.1 (NativeTriangle.descendant_region_subset q.2.property hu)

/-- A spoke between two points of the same closed leaf stays on the
lifted cuff if a relative interior point of the spoke meets it. -/
theorem leaf_spoke_projects_into_cuff (q : RefinedFace P d) {u v w : ℍ}
    (hu : u ∈ q.2.val.region) (hv : v ∈ q.2.val.region) (hw : w ∈ q.2.val.region)
    (hopen : w ∈ openSpoke u v) (i : Fin n) (hc : X.projection w ∈ range (c i).path) :
    MapsTo X.projection (spoke u v) (range (c i).path) := by
  obtain ⟨j, hj⟩ := P.index_surjective i
  have hc' : X.projection w ∈ range ((c ∘ P.index) j).path := by
    change X.projection w ∈ range (c (P.index j)).path
    rwa [hj]
  obtain ⟨g, hg⟩ := mem_lift_of_projection P.axes j hc'
  let p : CellWall P.axes o :=
    ⟨(j, PaperSkeleton.Straightening.Carriers.carrier (g * P.axes.element j * g⁻¹)),
      ⟨⟨g, rfl⟩, w, hg, leaf_subset_cell q hw⟩⟩
  have hp : w ∈ (wall p).carrier := by
    rw [meetingLine_carrier]
    exact hg
  let z := (P.center q.1.1).val
  have hz : z ∈ cellWithoutCuffs (c ∘ P.index) o := (P.center q.1.1).property.1
  have hs := affine_zero_on_spoke_of_contact (orientedScore z (wall p))
    (orientedScore_affine z (wall p)) (mem_iInter.mp (parent_coordinates q hu).2 p)
    (mem_iInter.mp (parent_coordinates q hv).2 p) hopen (orientedScore_zero z (wall p) hp)
  intro y hy
  have hprod : affineScore (wall p) (coordinates z) * affineScore (wall p) (coordinates y) = 0 := hs y hy
  have hwall : y ∈ (wall p).carrier := (carrier_iff_equation (wall p) y).mpr
    ((mul_eq_zero.mp hprod).resolve_left (base_score_ne_zero hz p))
  rw [meetingLine_carrier] at hwall
  have hg' : y ∈ PaperSkeleton.Straightening.Carriers.carrier (g * P.axes.element j * g⁻¹) := hwall
  have hc'' := (projected_translate P.axes j g).le (mem_image_of_mem X.projection hg')
  change X.projection y ∈ range (c (P.index j)).path at hc''
  rwa [hj] at hc''

variable {A : Collars c} {C : CompatibleCore A} {L : ClosedFaces C P d}

theorem nativeSlot_projects_into_cuff (H : Coherence L) (q : RefinedFace P d)
    (a : Fin 3) {s : EdgeDomain} (hs : s ∈ positiveWeights) (i : Fin n)
    (hc : X.projection (nativeSlot (L.patch q) a s) ∈ range (c i).path) (t : EdgeDomain) :
    X.projection (nativeSlot (L.patch q) a t) ∈ range (c i).path := by
  have hm (r : EdgeDomain) : nativeSlot (L.patch q) a r ∈ q.2.val.region := by
    have hr := patchParam_mem_triangle (L.patch q) (StdSimplex.map (sideCorner a) r)
    rw [(H.vertices q).1, (H.vertices q).2.1, (H.vertices q).2.2] at hr
    exact hr
  exact leaf_spoke_projects_into_cuff q (hm (StdSimplex.single 0)) (hm (StdSimplex.single 1))
    (hm s) (nativeSlot_openSpoke (L.patch q) a hs) i hc (nativeSlot_mem_spoke (L.patch q) a t)

end Bolza.TorusTwoHoledCutNativeSlotSupport
