/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SurfacePatch
import Bolza.ThinPartSmoothSource
import Bolza.ThinPartSourceVolume

noncomputable section

namespace Bolza.PaperSkeleton.Model.SurfaceTest

open Bundle Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Manifold UpperHalfPlane
open SurfacePatch SpectralTrace.EigenRegularityCoordinates SpectralTrace.EigenTransportCoordinates
open SpectralTrace.EigenTransportArea SpectralTrace.EigenTransportRestriction
open ThinPartAmbientCharts (branch)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "E" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)

variable (G : Surface)

def chartMap (z : ℍ) (q : G.carrier) : Plane :=
  planePoint (branch G.group G.disjoint z (G.quotient.symm q))

theorem source_projection_mem (z w : ℍ) (hw : w ∈ (branch G.group G.disjoint z).target) :
    G.projection w ∈ source G z := by
  have h := (branch G.group G.disjoint z).map_target hw
  rw [ThinPartAmbientCharts.branch_symm] at h
  exact ⟨ThinPartEmbeddedCollar.ambientProjection G.group w, h, G.projection_eq w⟩

theorem chartMap_projection (z w : ℍ) (hw : w ∈ (branch G.group G.disjoint z).target) :
    chartMap G z (G.projection w) = planePoint w := by
  unfold chartMap
  rw [← G.projection_eq, G.quotient.symm_apply_apply,
    ← ThinPartAmbientCharts.branch_symm G.group G.disjoint z,
    (branch G.group G.disjoint z).right_inv hw]

theorem chartMap_analytic (z : ℍ) {q : G.carrier} (hq : q ∈ source G z) :
    ContMDiffAt P E ω (chartMap G z) q := by
  letI := ThinPartAmbientCharts.chartedSpace G.group G.disjoint
  letI := ThinPartAmbientCharts.analytic_manifold G.group G.disjoint
    (ThinPartIsometryAnalytic.groups_analytic G.group)
  rw [source_eq_preimage] at hq
  have hb := ThinPartAmbientCharts.branch_analytic G.group G.disjoint
    (ThinPartIsometryAnalytic.groups_analytic G.group) z (G.quotient.symm q) hq
  have hq' := ThinPartSmoothSource.inverse_analytic G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo q
  have hp : ContMDiff C E ω planePoint :=
    (coordinates.toContinuousLinearEquiv.contDiff.contMDiff :
      ContMDiff C E ω coordinates).comp ThinPartFermiCovering.coe_analytic
  exact (hp _).comp q (hb.comp q hq')

/-- A compact coordinate test descends on the chosen source chart and is
extended by zero off that chart. -/
def sourceTest (z : ℍ) (φ : Plane → ℝ) : G.carrier → ℝ :=
  (source G z).indicator (φ ∘ chartMap G z)

theorem sourceTest_pull (z : ℍ) (φ : Plane → ℝ) :
    EqOn (coordinateLift (fun w => sourceTest G z φ (G.projection w))) φ (sheet G z) := by
  rintro _ ⟨w, hw, rfl⟩
  change sourceTest G z φ (G.projection (UpperHalfPlane.ofComplex
    (coordinates.symm (planePoint w)))) = φ (planePoint w)
  rw [planePoint_leftInverse w, sourceTest, indicator_of_mem (source_projection_mem G z w hw),
    Function.comp_apply, chartMap_projection G z w hw]

/-- The closed support of the zero extension stays in the source chart. -/
theorem sourceTest_tsupport (z : ℍ) {φ : Plane → ℝ} (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ sheet G z) : tsupport (sourceTest G z φ) ⊆ source G z := by
  let F : Plane → G.carrier := G.projection ∘ UpperHalfPlane.ofComplex ∘ coordinates.symm
  have hcont : ContinuousOn F (tsupport φ) := by
    apply G.localDiffeo.contMDiff.continuous.comp_continuousOn
    apply UpperHalfPlane.ofComplex.continuousOn.comp
      coordinates.symm.continuous.continuousOn
    intro p hp
    have h := sheet_subset_upper G z (hs hp)
    change 0 < (coordinates.symm p).im at h
    exact UpperHalfPlane.ofComplex.map_target (mem_univ (⟨coordinates.symm p, h⟩ : ℍ))
  have hclosed := (hc.image_of_continuousOn hcont).isClosed
  have hsupp : support (sourceTest G z φ) ⊆ F '' tsupport φ := by
    intro q hq
    have hq' : q ∈ source G z := by
      by_contra hnot
      exact hq (indicator_of_notMem hnot _)
    have hp : chartMap G z q ∈ tsupport φ := by
      apply subset_closure
      intro he
      apply hq
      rw [sourceTest, indicator_of_mem hq', Function.comp_apply, he]
    refine ⟨chartMap G z q, hp, ?_⟩
    rw [source_eq_preimage] at hq'
    let w := branch G.group G.disjoint z (G.quotient.symm q)
    change G.projection (UpperHalfPlane.ofComplex (coordinates.symm (planePoint w))) = q
    rw [planePoint_leftInverse w, ← G.projection_eq]
    change G.quotient (ThinPartEmbeddedCollar.ambientProjection G.group
      (branch G.group G.disjoint z (G.quotient.symm q))) = q
    rw [ThinPartAmbientCharts.branch_section G.group G.disjoint z _ hq',
      G.quotient.apply_symm_apply]
  apply (closure_minimal hsupp hclosed).trans
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hs hp
  change G.projection (UpperHalfPlane.ofComplex (coordinates.symm (planePoint w))) ∈ source G z
  rw [planePoint_leftInverse w]
  exact source_projection_mem G z w hw

theorem sourceTest_smooth (z : ℍ) {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ sheet G z) :
    ContMDiff P 𝓘(ℝ, ℝ) ∞ (sourceTest G z φ) := by
  intro q
  by_cases hq : q ∈ source G z
  · have hchart : ContMDiffAt P E ∞ (chartMap G z) q :=
      (chartMap_analytic G z hq).of_le (by simp)
    apply ((hφ.contMDiff _).comp q hchart).congr_of_eventuallyEq
    filter_upwards [(source_open G z).mem_nhds hq] with y hy
    exact indicator_of_mem hy _
  · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hq (sourceTest_tsupport G z hc hs h))

/-- The projection carries the hyperbolic measure on the injective branch
to the native surface measure on the corresponding source patch. -/
theorem projection_measurePreserving (z : ℍ) :
    MeasurePreserving G.projection
      ((MeasureTheory.volume : Measure ℍ).restrict (branch G.group G.disjoint z).target)
      ((Model.volume G).restrict (source G z)) := by
  rw [Model.volume, ThinPartSourceAtlasVolume.atlasVolume_eq G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo G.pullback]
  have hq := ThinPartSourceVolume.measurePreserving G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo G.pullback
  have h := (hq.restrict_image_emb G.quotient.toMeasurableEquiv.measurableEmbedding
      (branch G.group G.disjoint z).source).comp
    (ThinPartAmbientVolume.projection_branch_measurePreserving G.group G.disjoint
      (ThinPartIsometryAnalytic.groups_analytic G.group) z)
  have he : G.quotient ∘ ThinPartEmbeddedCollar.ambientProjection G.group = G.projection :=
    funext G.projection_eq
  rw [he] at h
  exact h

/-- The surface integral on the patch written in the Euclidean coordinates
with the hyperbolic height weight. -/
theorem source_integral (z : ℍ) (f : G.carrier → ℝ)
    (hf : AEStronglyMeasurable f ((Model.volume G).restrict (source G z))) :
    (∫ q in source G z, f q ∂Model.volume G) =
      ∫ p in sheet G z, (1 / height p ^ 2) * coordinateLift (f ∘ G.projection) p := by
  have hp := projection_measurePreserving G z
  have hq : MeasurePreserving planePoint
      ((MeasureTheory.volume : Measure ℍ).restrict (branch G.group G.disjoint z).target)
      (planeArea.restrict (sheet G z)) := planePoint_restrict _
  have h1 : (∫ q in source G z, f q ∂Model.volume G) =
      ∫ w in (branch G.group G.disjoint z).target, f (G.projection w) := by
    rw [← hp.map_eq] at hf ⊢
    exact integral_map hp.aemeasurable hf
  have h2 := hq.integral_comp planePoint_openEmbedding.measurableEmbedding
    (coordinateLift (f ∘ G.projection))
  have h3 : ∀ w, coordinateLift (f ∘ G.projection) (planePoint w) = f (G.projection w) :=
    fun w => congrArg (f ∘ G.projection) (planePoint_leftInverse w)
  simp only [h3] at h2
  rw [h1, h2]
  exact area_setIntegral (sheet_open G z).measurableSet (sheet_subset_upper G z) _

/-- The scalar pairing with a descended test is the compact Euclidean
pairing with the hyperbolic area weight. -/
theorem sourceTest_mass {v : G.carrier → ℝ} (hv : AEStronglyMeasurable v (Model.volume G))
    (z : ℍ) (Ω : Opens Plane) (hs : (Ω : Set Plane) ⊆ sheet G z) (φ : 𝓓(Ω, ℝ)) :
    (∫ q, v q * sourceTest G z φ q ∂Model.volume G) =
      ∫ p in (Ω : Set Plane), (1 / height p ^ 2) * coordinateLift (v ∘ G.projection) p * φ p := by
  have htest := sourceTest_smooth G z φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hs)
  have hm := hv.mul htest.continuous.measurable.aestronglyMeasurable
  have hz : ∀ q ∉ source G z, v q * sourceTest G z φ q = 0 := by
    intro q hq
    rw [sourceTest, indicator_of_notMem hq, mul_zero]
  let F : Plane → ℝ := fun p => (1 / height p ^ 2) * coordinateLift (v ∘ G.projection) p * φ p
  have he : EqOn (fun p => (1 / height p ^ 2) *
      coordinateLift (fun w => v (G.projection w) * sourceTest G z φ (G.projection w)) p)
      F (sheet G z) := by
    intro p hp
    have ht := sourceTest_pull G z φ hp
    change sourceTest G z φ (G.projection (UpperHalfPlane.ofComplex (coordinates.symm p))) =
      φ p at ht
    simp only [F, coordinateLift, Function.comp_apply, ht, mul_assoc]
  have hzero : ∀ p ∉ (Ω : Set Plane), F p = 0 := by
    intro p hp
    simp only [F, φ.zero_on_compl hp, Pi.zero_apply, mul_zero]
  calc
    _ = ∫ q in source G z, v q * sourceTest G z φ q ∂Model.volume G :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∫ p in sheet G z, (1 / height p ^ 2) *
        coordinateLift (fun w => v (G.projection w) * sourceTest G z φ (G.projection w)) p :=
      source_integral G z _ hm.restrict
    _ = ∫ p in sheet G z, F p := setIntegral_congr_fun (sheet_open G z).measurableSet he
    _ = ∫ p, F p := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => hzero p (fun h => hp (hs h)))
    _ = ∫ p in (Ω : Set Plane), F p := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm

end Bolza.PaperSkeleton.Model.SurfaceTest

#print axioms Bolza.PaperSkeleton.Model.SurfaceTest.chartMap_analytic
#print axioms Bolza.PaperSkeleton.Model.SurfaceTest.sourceTest_pull
#print axioms Bolza.PaperSkeleton.Model.SurfaceTest.sourceTest_smooth
#print axioms Bolza.PaperSkeleton.Model.SurfaceTest.source_integral
#print axioms Bolza.PaperSkeleton.Model.SurfaceTest.sourceTest_mass
