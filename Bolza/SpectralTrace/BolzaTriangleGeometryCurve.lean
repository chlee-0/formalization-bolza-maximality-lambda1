/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryChamber
public import Bolza.NativeChamberRamifiedDiskLift
public import Bolza.R2TriangleMap.Assembly
import Bolza.R2TriangleMap.TauCetiClosedDisc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
The arithmetic covering plane is the one used by the marked comparison with
the actual curve. Its octagon centre is the zero branch point. The order-eight
germ there is the existing vertex disk lift. The existing face and edge
graph lifts give the chart orders three and two. Matching those graph
loci to the corresponding uniformizing vertices requires the global
octahedral orbit-map comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryCurve

open Filter Topology GluedCurve CurveAtlas
open scoped UpperHalfPlane
open Bolza.NativeChamberSchwarzGerms (Chart)
open Bolza.R2EOctagonBelyiSide.Action (octagonGroup XOct pOct pTriangle)
open Bolza.R2EOctagonBelyiSide.Points (center)
open Bolza.R2EOctagonBelyiSide.NormalizedMap
open Bolza.R2CCyclicCoverIdentification (betaC betaC_first betaC_infinity)
open Bolza.SpectralTrace.BolzaTriangleGeometryChamber
open Bolza.ThinPartOctahedralRamification (vertex)

/-- Match the geometric vertex types to the actual curve atlas chart arguments. -/
def chartType (i : Fin 3) : Chart := ![Chart.vertex, Chart.face, Chart.edge] i

theorem chamber_angle_eq_chart_order (i : Fin 3) :
    chamber.interiorAngle i = Real.pi / (chartType i).order := by
  fin_cases i
  · simpa [chartType, Chart.order] using chamber_angles.1
  · simpa [chartType, Chart.order] using chamber_angles.2.1
  · simpa [chartType, Chart.order] using chamber_angles.2.2

private theorem point_eq_origin_of_beta_zero (p : Space)
    (hp : betaC p = ((0 : ℂ) : OnePoint ℂ)) : p = GlobalReciprocal.origin := by
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · have hx4 : a.val.1 ^ 4 = 0 :=
      OnePoint.coe_eq_coe.mp ((betaC_first a).symm.trans hp)
    have hx : a.val.1 = 0 := eq_zero_of_pow_eq_zero hx4
    have hy2 : a.val.2 ^ 2 = 0 := by rw [a.property, hx]; norm_num
    have hy : a.val.2 = 0 := eq_zero_of_pow_eq_zero hy2
    unfold GlobalReciprocal.origin
    exact congrArg (inclusion false) (Subtype.ext (Prod.ext hx hy))
  · exact (OnePoint.coe_ne_infty _ (hp.symm.trans betaC_infinity)).elim

private theorem zero_chart_center : (chart false .zero).symm 0 = GlobalReciprocal.origin := by
  apply point_eq_origin_of_beta_zero
  have h := BranchProjection.zero_branch_parameter 0 BranchChart.zero_in_domain
  unfold betaC
  rw [Function.comp_apply, h, OnePoint.map_some]
  norm_num

/-- Retain the sphere normalization of the marked comparison. -/
theorem exists_marked_biholomorphicComparison :
    ∃ N : Normalization,
      Nonempty (R2FMetricTransport.Base.BiholomorphicComparison (octagonQuotient N)) := by
  obtain ⟨F⟩ := Bolza.R2ConformalSphere.ThreeCorners.conformalSphere_of_triangleMap
    (Bolza.R2TriangleMap.Assembly.hasTriangleMap_of_closedDiscCoordinate
      Bolza.R2TriangleMap.TauCetiClosedDisc.hasClosedDiscCoordinate)
  obtain ⟨N⟩ := normalization_of_conformalSphere F
  exact ⟨N, Bolza.R2EOctagonBelyiSide.ConformalComparison.exists_biholomorphicComparison N⟩

/-- The marked comparison supplies the literal arithmetic group, projection,
and centre of the order-eight chart on the same curve. -/
theorem exists_marked_curve_cover :
    ∃ (G : WPNativeBolzaEvaluation.Geometry) (E : XOct ≃ₜ Space),
      G.group = octagonGroup ∧ (∀ z, E (pOct z) = G.projection z) ∧
        G.projection center = (chart false .zero).symm 0 := by
  obtain ⟨N, ⟨B⟩⟩ := exists_marked_biholomorphicComparison
  refine ⟨R2FMetricTransport.geometry B, B.homeomorph,
    R2FMetricTransport.geometry_group_eq B, fun _ => rfl, ?_⟩
  change B.homeomorph (pOct center) = (chart false .zero).symm 0
  rw [zero_chart_center]
  apply point_eq_origin_of_beta_zero
  change (betaC ∘ B.homeomorph) (pOct center) = _
  rw [B.beta_comp]
  change N.map (pTriangle center) = _
  exact N.center_zero

/-- The order-eight lift in the zero chart attaches to the image of the geometric vertex. -/
theorem exists_marked_vertex_lift :
    ∃ (G : WPNativeBolzaEvaluation.Geometry),
      G.group = octagonGroup ∧ G.projection center = (chart false .zero).symm 0 ∧
        ∃ L : Bolza.NativeChamberRamifiedDiskLift.Lift Chart.vertex (fun w => vertex (w ^ 2)) 0,
          ∀ᶠ w in 𝓝 (0 : ℂ),
            BranchProjection.branch ((chart false .zero).symm w) = ((w ^ 2 : ℂ) : OnePoint ℂ) ∧
            L.root w ^ 8 = vertex (w ^ 2) := by
  obtain ⟨G, _, hG, _, hcenter⟩ := exists_marked_curve_cover
  exact ⟨G, hG, hcenter, Bolza.NativeChamberRamifiedDiskLift.vertex_zero⟩

end Bolza.SpectralTrace.BolzaTriangleGeometryCurve
