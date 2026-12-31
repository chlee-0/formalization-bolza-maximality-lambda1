/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletChambers
public import Bolza.PaperSkeleton.BersDraft.CutTopologySignedEdgeCopies
import Bolza.PaperSkeleton.MetricPants.AxisSeparation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistCuffCarrier

open Set Filter Topology Metric Model Geodesics
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyDirichletCuffs
open CutTopologyDirichletChambers CutTopologyDirichletLines CutTopologySignedEdgeCopies
open HyperbolicPolygons.Lines
open MetricPants.AxisSeparation (carrier_closed)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

theorem cuff_traces_disjoint (D : CuffCollars c) :
    Pairwise (fun i j : Fin 3 => Disjoint (range (c i).path) (range (c j).path)) :=
  fun i j hij => (D.disjointTube hij).mono (cuff_subset_tube D i) (cuff_subset_tube D j)

private theorem carrier_closed_of_meeting {K : Set ℍ} (p : meetingCuffs A K) :
    IsClosed p.val.2 := by
  obtain ⟨g, hg⟩ := p.property.1
  rw [hg]
  exact carrier_closed _

/-- Near a point of the lifted cuff, no other lifted cuff is present.
The compact ball is in the whole covering plane. -/
theorem projection_mem_cuffs_iff_wall_near (D : CuffCollars c) (L : CellWall A x)
    {w : ℍ} (hw : w ∈ (wall L).carrier) :
    ∀ᶠ z in 𝓝 w, X.projection z ∈ (⋃ i, range (c i).path) ↔ z ∈ (wall L).carrier := by
  let K := closedBall w 1
  letI finiteWalls : Finite (meetingCuffs A K) :=
    (meetingCuffs_finite A (isCompact_closedBall w 1)).to_subtype
  have hwL : w ∈ L.val.2 := meetingLine_carrier L ▸ hw
  let p : meetingCuffs A K := ⟨L.val, L.property.1,
    ⟨w, hwL, mem_closedBall_self zero_le_one⟩⟩
  let S := ⋃ t : {t : meetingCuffs A K // t ≠ p}, t.val.val.2
  have hS : IsClosed S :=
    isClosed_iUnion_of_finite (fun t : {t : meetingCuffs A K // t ≠ p} =>
      carrier_closed_of_meeting t.val)
  have hwS : w ∉ S := by
    intro hy
    obtain ⟨t, ht⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp
      (meetingLine_pairwise_disjoint A K (cuff_traces_disjoint D) t.property)
      ((meetingLine_carrier t.val).symm ▸ ht) ((meetingLine_carrier p).symm ▸ hwL)
  filter_upwards [Metric.ball_mem_nhds w (show (0 : ℝ) < 1 from zero_lt_one),
    hS.isOpen_compl.mem_nhds hwS] with z hzK hzS
  have hzK' : z ∈ K := ball_subset_closedBall hzK
  constructor
  · intro hz
    have hu : z ∈ K ∩ (X.projection ⁻¹' ⋃ i, range (c i).path) := ⟨hzK', hz⟩
    rw [intersect_cuff_preimage A K] at hu
    obtain ⟨t, ht⟩ := mem_iUnion.mp hu.2
    by_cases he : t = p
    · exact (meetingLine_carrier L).symm ▸ (show z ∈ p.val.2 from he ▸ ht)
    · exact (hzS (mem_iUnion.mpr ⟨⟨t, he⟩, ht⟩)).elim
  · intro hz
    have ht : z ∈ p.val.2 := meetingLine_carrier L ▸ hz
    have hu : z ∈ K ∩ ⋃ t : meetingCuffs A K, t.val.2 := ⟨hzK', mem_iUnion.mpr ⟨p, ht⟩⟩
    rw [← intersect_cuff_preimage A K] at hu
    exact hu.2

end Bolza.PaperSkeleton.BersDraft.CutMeshExistCuffCarrier
