/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.ComplexAtlasCharts

open Topology
open scoped UpperHalfPlane
open ThinPartEmbeddedCollar

/-- The upper half-plane in its literal complex coordinate. -/
def halfChart : OpenPartialHomeomorph ℍ ℂ :=
  UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph (fun z : ℍ => (z : ℂ))

theorem halfChart_source : halfChart.source = Set.univ :=
  UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph_source _

theorem halfChart_apply (z : ℍ) : halfChart z = (z : ℂ) := by
  rw [halfChart, UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph_apply]

/-- Transport an actual orbit-projection branch through the supplied quotient homeomorphism. -/
def surfaceBranch (X : Model.Surface) (z : ℍ) : OpenPartialHomeomorph X.carrier ℍ :=
  X.quotient.symm.toOpenPartialHomeomorph.trans (ThinPartAmbientCharts.branch X.group X.disjoint z)

theorem surfaceBranch_apply (X : Model.Surface) (z : ℍ) (q : X.carrier) :
    surfaceBranch X z q = ThinPartAmbientCharts.branch X.group X.disjoint z (X.quotient.symm q) :=
  rfl

theorem surfaceBranch_source (X : Model.Surface) (z : ℍ) :
    (surfaceBranch X z).source =
      X.quotient.symm ⁻¹' (ThinPartAmbientCharts.branch X.group X.disjoint z).source := by
  ext q
  simp [surfaceBranch, OpenPartialHomeomorph.trans_source]

theorem surfaceBranch_target (X : Model.Surface) (z : ℍ) :
    (surfaceBranch X z).target = (ThinPartAmbientCharts.branch X.group X.disjoint z).target := by
  ext w
  simp [surfaceBranch, OpenPartialHomeomorph.trans_target]

theorem surfaceBranch_symm (X : Model.Surface) (z : ℍ) :
    ((surfaceBranch X z).symm : ℍ → X.carrier) = X.projection := by
  funext w
  change X.quotient ((ThinPartAmbientCharts.branch X.group X.disjoint z).symm w) = _
  rw [ThinPartAmbientCharts.branch_symm, X.projection_eq]

theorem surfaceBranch_center (X : Model.Surface) (z : ℍ) :
    surfaceBranch X z (X.projection z) = z := by
  rw [surfaceBranch_apply, ← X.projection_eq z, X.quotient.symm_apply_apply,
    ThinPartAmbientCharts.branch_center]

/-- The quotient chart is the chosen half-plane lift read in the coordinate `z : ℂ`. -/
def chart (X : Model.Surface) (z : ℍ) : OpenPartialHomeomorph X.carrier ℂ :=
  (surfaceBranch X z).trans halfChart

theorem chart_apply (X : Model.Surface) (z : ℍ) (q : X.carrier) :
    chart X z q = (surfaceBranch X z q : ℂ) := by
  rw [chart, OpenPartialHomeomorph.trans_apply, halfChart_apply]

theorem chart_source (X : Model.Surface) (z : ℍ) :
    (chart X z).source = (surfaceBranch X z).source := by
  rw [chart, OpenPartialHomeomorph.trans_source, halfChart_source, Set.preimage_univ,
    Set.inter_univ]

theorem chart_target_subset (X : Model.Surface) (z : ℍ) :
    (chart X z).target ⊆ halfChart.target := by
  rw [chart, OpenPartialHomeomorph.trans_target]
  exact Set.inter_subset_left

theorem chart_symm_apply (X : Model.Surface) (z : ℍ) (w : ℂ) :
    (chart X z).symm w = X.projection (halfChart.symm w) := by
  rw [chart, OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply, surfaceBranch_symm]

theorem chart_cover (X : Model.Surface) (z : ℍ) : X.projection z ∈ (chart X z).source := by
  rw [chart_source, surfaceBranch_source, Set.mem_preimage, ← X.projection_eq z,
    X.quotient.symm_apply_apply]
  exact ThinPartAmbientCharts.branch_source X.group X.disjoint z

/-- The representative used to center the chart at each point of the actual surface. -/
def representative (X : Model.Surface) (q : X.carrier) : ℍ := (X.quotient.symm q).out

theorem projection_representative (X : Model.Surface) (q : X.carrier) :
    X.projection (representative X q) = q := by
  rw [← X.projection_eq]
  simp only [representative, ambientProjection, Quotient.out_eq, X.quotient.apply_symm_apply]

/-- The same complex chart written as real and imaginary coordinates. -/
def realChart (X : Model.Surface) (z : ℍ) : OpenPartialHomeomorph X.carrier ThinPartFermi.Plane :=
  (chart X z).trans Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph

theorem realChart_source (X : Model.Surface) (z : ℍ) :
    (realChart X z).source = (chart X z).source := by
  simp [realChart, OpenPartialHomeomorph.trans_source]

theorem realChart_target (X : Model.Surface) (z : ℍ) (p : ThinPartFermi.Plane) :
    p ∈ (realChart X z).target ↔ Complex.equivRealProdCLM.symm p ∈ (chart X z).target := by
  rw [realChart, OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
    Set.univ_inter] <;> rfl

theorem realChart_symm_apply (X : Model.Surface) (z : ℍ) (p : ThinPartFermi.Plane) :
    (realChart X z).symm p = X.projection (halfChart.symm (Complex.equivRealProdCLM.symm p)) := by
  change (chart X z).symm (Complex.equivRealProdCLM.symm p) = _
  exact chart_symm_apply X z _

end Bolza.PaperSkeleton.YangYau.ComplexAtlasCharts
