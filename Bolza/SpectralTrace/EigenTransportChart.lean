/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenTransportCoordinates
import Bolza.SpectralTrace.EigenRegularityNative

noncomputable section

namespace Bolza.SpectralTrace.EigenTransportChart

open GluedCurve Metric Set TopologicalSpace Topology
open scoped UpperHalfPlane
open EigenRegularityCoordinates EigenTransportCoordinates
open ThinPartAmbientCharts (branch)

variable (G : WPNativeBolzaEvaluation.Geometry)

/-- The domain of the specified inverse branch in the Euclidean coordinates. -/
def sheet (z : ℍ) : Set Plane :=
  planePoint '' (branch G.group G.disjoint z).target

theorem sheet_open (z : ℍ) : IsOpen (sheet G z) :=
  planePoint_openEmbedding.isOpenMap _ (branch G.group G.disjoint z).open_target

theorem sheet_subset_upper (z : ℍ) : sheet G z ⊆ upper := by
  rintro _ ⟨w, _, rfl⟩
  exact planePoint_mem_upper w

theorem projection_injOn_sheet (z : ℍ) :
    InjOn (G.projection ∘ UpperHalfPlane.ofComplex ∘ coordinates.symm) (sheet G z) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ heq
  change G.projection (UpperHalfPlane.ofComplex (coordinates.symm (planePoint p))) =
    G.projection (UpperHalfPlane.ofComplex (coordinates.symm (planePoint q))) at heq
  rw [planePoint_leftInverse p, planePoint_leftInverse q] at heq
  have hab := G.quotient.injective ((G.projection_eq p).trans (heq.trans (G.projection_eq q).symm))
  have hpq := (branch G.group G.disjoint z).symm.injOn hp hq (by
    rw [ThinPartAmbientCharts.branch_symm]
    exact hab)
  exact congrArg planePoint hpq

/-- Every upper point lies in a ball with compact closure contained in one
actual injective sheet. -/
theorem exists_patch (x : Plane) (hx : x ∈ upper) :
    ∃ (z : ℍ) (Ω : Opens Plane), x ∈ Ω ∧ IsCompact (closure (Ω : Set Plane)) ∧
      closure (Ω : Set Plane) ⊆ sheet G z := by
  let z : ℍ := ⟨coordinates.symm x, hx⟩
  have hz : planePoint z = x := coordinates.apply_symm_apply x
  have hzmem : z ∈ (branch G.group G.disjoint z).target := by
    have hm := (branch G.group G.disjoint z).map_source
      (ThinPartAmbientCharts.branch_source G.group G.disjoint z)
    rwa [ThinPartAmbientCharts.branch_center G.group G.disjoint z] at hm
  have hs : x ∈ sheet G z := ⟨z, hzmem, hz⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((sheet_open G z).mem_nhds hs)
  have hb : closure (ball x r) ⊆ closedBall x r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  refine ⟨z, ⟨ball x r, isOpen_ball⟩, mem_ball_self hr, ?_, ?_⟩
  · exact (isCompact_closedBall x r).of_isClosed_subset isClosed_closure hb
  · exact hb.trans hsub

/-- The original surface region corresponding to the chosen lift sheet. -/
def source (z : ℍ) : Set Space :=
  G.quotient '' (branch G.group G.disjoint z).source

theorem source_eq_preimage (z : ℍ) :
    source G z = G.quotient.symm ⁻¹' (branch G.group G.disjoint z).source := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa only [mem_preimage, Homeomorph.symm_apply_apply] using hq
  · intro hy
    exact ⟨G.quotient.symm y, hy, G.quotient.apply_symm_apply y⟩

theorem source_open (z : ℍ) : IsOpen (source G z) := by
  rw [source_eq_preimage]
  exact (branch G.group G.disjoint z).open_source.preimage G.quotient.symm.continuous

end Bolza.SpectralTrace.EigenTransportChart
