/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisBoundary
public import Bolza.R2TriangleMap.Assembly
import Bolza.R2TriangleMap.TauCetiClosedDisc
import Bolza.R2TriangleMap.ActualCornerVertex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.TriangleDiskCoordinate

open Metric Set Topology Filter
open scoped UpperHalfPlane ContDiff Manifold
open R2AOctagonGenerators.MatrixBase (a u)
open R2EOctagonBelyiSide.Action (pTriangle h)
open R2EOctagonBelyiSide.CompactBisectors (modulusSq modulusSq_eq)
open R2EOctagonBelyiSide.NormalizedMap (ConformalSphere)
open R2EOctagonBelyiSide.Points (center midpoint one_lt_u)
open R2EOctagonBelyiSide.SectorMirrorGluing (boundary)
open R2EOctagonBelyiSide.SectorVertices (vertex_modulusSq vertex_horizontal)
open R2EOctagonBelyiSide.SideHalfTurn (halfTurn_side_coordinates)
open R2EOctagonBelyiSide.Vertex (vertex)
open R2TriangleMap.ActualCornerVertex (positiveVertex)
open R2TriangleMap.HalfSector (positiveHalf ClosedDisk)
open R2TriangleMap.SectorInterior (triangleCoordinate triangleCoordinate_positive)
open R2TriangleMap.EdgeSides (a_mul_radial_factor)
open WPNativeBolzaEvaluation (systole systole_pos)
open AxisGeometry (axisLine axis_zero axis_half)

private theorem positive_vertex_mem :
    positiveVertex ∈ positiveHalf ∧ boundary positiveVertex ∧ 0 < positiveVertex.re := by
  obtain ⟨hx, hy⟩ := halfTurn_side_coordinates vertex vertex_modulusSq
  change positiveVertex.re = -vertex.re at hx
  change positiveVertex.im = vertex.im at hy
  have hmod : modulusSq positiveVertex = u ^ 2 := by
    rw [← vertex_modulusSq, modulusSq_eq, modulusSq_eq, hx, hy, neg_sq]
  have ha : 0 < a := by unfold a; positivity
  have hsq : 0 < u ^ 2 - 1 := by nlinarith [one_lt_u, sq_nonneg (u - 1)]
  have hprod : a * (2 * positiveVertex.re) = u ^ 2 - 1 := by
    rw [hx]
    linear_combination -vertex_horizontal
  have hxpos : 0 < positiveVertex.re := by
    have he : 0 < a * (2 * positiveVertex.re) := hprod.symm ▸ hsq
    linarith only [(mul_pos_iff_of_pos_left ha).mp he]
  have hr : 2 * positiveVertex.re = (Real.sqrt 2 - 1) * (modulusSq positiveVertex - 1) := by
    apply mul_left_cancel₀ ha.ne'
    rw [hprod, ← mul_assoc, a_mul_radial_factor, one_mul, hmod]
  exact ⟨⟨⟨(abs_of_nonneg (mul_nonneg (by norm_num) hxpos.le)).trans_le hr.le, hmod.le⟩,
    hxpos.le⟩, Or.inr hmod, hxpos⟩

private theorem project_positive_vertex :
    pTriangle vertex = pTriangle positiveVertex :=
  (ThinPartEmbeddedCollar.ambientProjection_eq_iff _ _ _).mpr ⟨h, rfl⟩

theorem half_axis_ne_vertex {t : ℝ} (ht : t ∈ Icc 0 (systole / 2)) :
    pTriangle (axisLine t) ≠ pTriangle vertex := by
  intro hq
  obtain ⟨e, _, _, he, _⟩ := R2TriangleMap.TauCetiClosedDisc.hasClosedDiscCoordinate
  let p : positiveHalf := ⟨axisLine t, AxisBoundary.half_axis_mem_positiveHalf ht⟩
  let v : positiveHalf := ⟨positiveVertex, positive_vertex_mem.1⟩
  have hpv : pTriangle p = pTriangle v := hq.trans project_positive_vertex
  have heq := congrArg (triangleCoordinate e he) hpv
  rw [triangleCoordinate_positive e he p, triangleCoordinate_positive e he v] at heq
  have hz : axisLine t = positiveVertex :=
    congrArg Subtype.val (e.injective (Subtype.ext (OnePoint.coe_injective heq)))
  have hre : (axisLine t).re = 0 := by
    rw [AxisGeometry.axis_eq_vertical, R2EOctagonBelyiSide.CompactBisectors.vertical_re]
  exact positive_vertex_mem.2.2.ne' ((congrArg UpperHalfPlane.re hz).symm.trans hre)

/-- Retain the actual doubled-disk map through the removability step,
including its values on all three marked corners. -/
theorem exists_disk_conformalSphere :
    ∃ F : ConformalSphere,
      (∀ t ∈ Icc 0 (systole / 2), ∃ z ∈ sphere (0 : ℂ) 1,
        F (pTriangle (axisLine t)) = (z : OnePoint ℂ)) ∧
      (∃ z ∈ sphere (0 : ℂ) 1, F (pTriangle vertex) = (z : OnePoint ℂ)) ∧
      InjOn (fun t => F (pTriangle (axisLine t))) (Icc 0 (systole / 2)) := by
  obtain ⟨e, f, hval, he, hf⟩ := R2TriangleMap.TauCetiClosedDisc.hasClosedDiscCoordinate
  let T := triangleCoordinate e he
  have ha : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω T := by
    apply R2EOctagonBelyiSide.RemovableComparison.contMDiff_of_finite_exceptional T.continuous
      (show R2ConformalSphere.ThreeCorners.corners.Finite from
        ((finite_singleton _).insert _).insert _)
    intro q hq
    have hnear : ∀ᶠ x in 𝓝 q, x ∉ R2ConformalSphere.ThreeCorners.corners :=
      (((finite_singleton (pTriangle vertex)).insert (pTriangle midpoint)).insert
        (pTriangle center)).isClosed.isOpen_compl.mem_nhds hq
    apply R2ConformalSphere.ChartMap.contMDiffAt_of_eventually_mdifferentiableAt
    filter_upwards [hnear] with x hx
    rcases R2TriangleMap.SectorCases.representatives x hx with ⟨z, rfl, hz⟩ | ⟨z, rfl, hz⟩
    · exact R2TriangleMap.OrdinaryChart.mdifferentiableAt_of_pullback hx
        (R2TriangleMap.SectorInterior.pullback_mdifferentiableAt_negative e he hval hf hz)
    · apply R2TriangleMap.OrdinaryChart.mdifferentiableAt_of_pullback hx
      rcases hz with hz | hz | hz | hz
      · exact R2TriangleMap.SectorInterior.pullback_mdifferentiableAt_positive e he hval hf hz
      · exact R2TriangleMap.EdgeGerms.pullback_axis (he := he) z hz hval hf
      · exact R2TriangleMap.EdgeGerms.pullback_radial (he := he) z hz hval hf
      · exact R2TriangleMap.EdgeGerms.pullback_outer (he := he) z hz hval hf
  let F := R2ConformalSphere.Biholomorphic.conformalSphere_of_holomorphic_injective T
    (ha.mdifferentiable (by simp)) (R2TriangleMap.SectorInterior.triangleCoordinate_injective e he)
  have hF (q) : F q = T q := rfl
  refine ⟨F, fun t ht => ?_, ?_, fun s hs t ht hst => ?_⟩
  · rw [hF]
    exact AxisBoundary.triangle_coordinate_half_axis e he ht
  · let v : positiveHalf := ⟨positiveVertex, positive_vertex_mem.1⟩
    exact ⟨e v, (he v).mpr (Or.inr positive_vertex_mem.2.1),
      (congrArg F project_positive_vertex).trans ((hF _).trans (triangleCoordinate_positive e he v))⟩
  · let p : positiveHalf := ⟨axisLine s, AxisBoundary.half_axis_mem_positiveHalf hs⟩
    let q : positiveHalf := ⟨axisLine t, AxisBoundary.half_axis_mem_positiveHalf ht⟩
    have hpq : T (pTriangle p) = T (pTriangle q) :=
      (hF _).symm.trans (hst.trans (hF _))
    rw [triangleCoordinate_positive e he p, triangleCoordinate_positive e he q] at hpq
    exact AxisGeometry.axis_isometry.injective
      (congrArg Subtype.val (e.injective (Subtype.ext (OnePoint.coe_injective hpq))))

end Bolza.PaperSkeleton.BolzaFN.C7Theta.TriangleDiskCoordinate
