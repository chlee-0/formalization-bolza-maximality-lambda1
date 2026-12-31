/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeConeDeficit
public import Bolza.ThinPartCellAreaCount

/-! The exact area of the Region II measure from the native quotient cell count. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeExactArea

open Set MeasureTheory Bundle GluedCurve
open scoped Manifold UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "vol" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "atlas" => LocalMaximalityCurveModelVolume.realAtlasVolume G.metric
local notation "edges" => Nat.card (ThinPartCellGluing.edges G.group UpperHalfPlane.I)
local notation "vertices" => Nat.card (ThinPartJunctionStars.quotientJunctions G.group UpperHalfPlane.I)

/-- The actual native Dirichlet cell decomposition with center `I` has one
face. This count says that its Euler characteristic is minus two. -/
def CellCount : Prop := edges = vertices + 3

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The source measure used in Region II has the same total mass as the
ambient native quotient. Evaluate the latter on its actual cells. -/
theorem source_area_eq_cell_count :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    (vol).real univ = 2 * Real.pi * ((edges : ℝ) - (vertices : ℝ) - 1) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : CompactSpace Space := CurveTopology.compact_space
  letI : CompactSpace (ThinPartEmbeddedCollar.Ambient G.group) := G.quotient.symm.compactSpace
  change ((vol) univ).toReal = _
  rw [ThinPartSourceVolume.total_volume G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo
    (LocalMaximalityCurveDensityRegularity.cover_isometry G.metric G.projection G.localDiffeo G.pullback)]
  exact ThinPartCellAreaCount.quotient_area_edges_vertices G.group G.disjoint UpperHalfPlane.I

set_option backward.isDefEq.respectTransparency false in
/-- The only count needed for exact native area is the actual vertex-edge
identity for this quotient. -/
theorem source_area_four_pi_iff :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    (vol).real univ = 4 * Real.pi ↔ CellCount G := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  rw [source_area_eq_cell_count G]
  change (2 * Real.pi) * ((edges : ℝ) - (vertices : ℝ) - 1) = 4 * Real.pi ↔
    edges = vertices + 3
  rw [show 4 * Real.pi = (2 * Real.pi) * 2 by ring]
  constructor
  · intro h
    have hgap := mul_left_cancel₀ Real.two_pi_pos.ne' h
    have hcast : (edges : ℝ) = (vertices : ℝ) + 3 := by linarith
    exact_mod_cast hcast
  · intro h
    have hcast : (edges : ℝ) = (vertices : ℝ) + 3 := by exact_mod_cast h
    rw [hcast]
    ring

set_option backward.isDefEq.respectTransparency false in
/-- The same count is equivalent to the atlas area used at the cone
endpoint. The transport is the established identity of measures. -/
theorem atlas_area_four_pi_iff :
    (atlas).real univ = 4 * Real.pi ↔ CellCount G := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  constructor
  · intro h
    exact (source_area_four_pi_iff G).mp (NativeConeDeficit.native_area_four_pi G h)
  · intro h
    have hSource := (source_area_four_pi_iff G).mpr h
    change (LocalMaximalityCurveDensityTransport.sourceVolume G.metric G.group G.disjoint
      G.quotient).real univ = 4 * Real.pi at hSource
    rw [WPNativeBolzaEvaluation.native_area G] at hSource
    exact hSource

set_option backward.isDefEq.respectTransparency false in
/-- This is the area premise in the form used by the Region II consumer. -/
theorem integral_one_four_pi_iff :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    (∫ _ : Space, (1 : ℝ) ∂vol) = 4 * Real.pi ↔ CellCount G := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  simpa only [integral_const, smul_eq_mul, mul_one] using source_area_four_pi_iff G

#print axioms Bolza.NativeExactArea.CellCount
#print axioms Bolza.NativeExactArea.source_area_eq_cell_count
#print axioms Bolza.NativeExactArea.source_area_four_pi_iff
#print axioms Bolza.NativeExactArea.atlas_area_four_pi_iff
#print axioms Bolza.NativeExactArea.integral_one_four_pi_iff

end Bolza.NativeExactArea
