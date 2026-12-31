/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshClosedFan
public import Bolza.ThinPartAmbientCharts
import Bolza.ThinPartCellRadial
import Bolza.ThinPartTriangleSquare
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeBranchCover

open Set Metric Topology Model Geodesics
open ThinPartAmbientCharts ThinPartNativeHalfspaces ThinPartCellRadial ThinPartTriangleSquare
open CutTopologyCuffAxes CutTopologyCuffCylinder CutMeshPolygonMarks CutMeshClosedFan
open CutMeshFanBases
open scoped UpperHalfPlane

/-- A compact family of native points has one coordinate scale such that
the full preimage of each small coordinate ball lies in a native branch. -/
theorem exists_native_branch_radius (X : Surface) {S : Set ℍ} (hS : IsCompact S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∃ a : ℍ,
      coordinates ⁻¹' ball (coordinates z) δ ⊆ (branch X.group X.disjoint a).target := by
  let U (a : ℍ) := coordinates '' (branch X.group X.disjoint a).target
  have hOpen (a : ℍ) : IsOpen (U a) :=
    coordinates_openMap _ (branch X.group X.disjoint a).open_target
  have hCov : coordinates '' S ⊆ ⋃ a : ℍ, U a := by
    rintro _ ⟨z, _, rfl⟩
    have hz : z ∈ (branch X.group X.disjoint z).target :=
      (projection_localHomeomorph X.group X.disjoint).self_mem_localInverseAt_target
    exact mem_iUnion.mpr ⟨z, mem_image_of_mem coordinates hz⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (hS.image coordinates_continuous) hOpen hCov
  refine ⟨δ, hδ, fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := hball (coordinates z) (mem_image_of_mem coordinates hz)
  refine ⟨a, fun y hy => ?_⟩
  obtain ⟨w, hw, he⟩ := ha hy
  exact (coordinates_injective he) ▸ hw

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}

/-- One native branch scale works for the closed faces of the actual
marked polygon family, including their shared vertices and slots. -/
theorem exists_fan_branch_radius (P : MarkedPolygonFamily A D o) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q : FanFace P) (z : faceDomain P q), ∃ a : ℍ,
      coordinates ⁻¹' ball (coordinates z.val) δ ⊆ (branch X.group X.disjoint a).target := by
  letI fanFinite : Finite (FanFace P) := fanFace_finite P
  have hcompact : IsCompact (⋃ q : FanFace P, faceDomain P q) := by
    apply isCompact_iUnion
    intro q
    exact triangle_compact (P.center q.1).val (baseLeft q.2) (baseRight q.2)
  obtain ⟨δ, hδ, hbranch⟩ := exists_native_branch_radius X hcompact
  exact ⟨δ, hδ, fun q z => hbranch z.val (mem_iUnion.mpr ⟨q, z.property⟩)⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeBranchCover
