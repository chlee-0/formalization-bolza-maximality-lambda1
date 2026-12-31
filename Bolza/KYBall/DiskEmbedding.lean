/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.BolzaSystole
import Bolza.KYBall.CayleyRestriction
import Bolza.LocalMaximalityCurveDensityTransport

/-! Unit-disk embedding and transport for the original Bolza metric in K3. -/

noncomputable section

namespace Bolza.KYBall.DiskEmbedding

open GluedCurve MeasureTheory Metric Set Topology
open scoped ContDiff Manifold UpperHalfPlane ENNReal
open ThinPartEmbeddedCollar (ambientProjection ambientProjection_eq_iff
  ambientProjection_continuous ambientProjection_open)
open WPNativeBolzaEvaluation (Geometry systole)

/-- Injectivity radius at least one, in the deck-displacement formulation on the
supplied hyperbolic cover. -/
def injRadiusAtLeastOne (G : Geometry) : Prop :=
  ∀ g : G.group, g ≠ 1 → ∀ z : ℍ, 2 ≤ dist z ((g : ℍ ≃ᵢ ℍ) z)

theorem bolza_injRadiusAtLeastOne (G : Geometry) : injRadiusAtLeastOne G := by
  intro g hg z
  have hs : (2 : ℝ) ≤ systole := by
    linarith only [BolzaSystole.systole_gt_273_div_100]
  exact hs.trans (R2TriangleMap.TauCetiR2.s_B_proved G g hg z)

private theorem projection_continuous (G : Geometry) : Continuous G.projection := by
  rw [← show G.quotient ∘ ambientProjection G.group = G.projection from funext G.projection_eq]
  exact G.quotient.continuous.comp (ambientProjection_continuous G.group)

private theorem projection_open (G : Geometry) : IsOpenMap G.projection := by
  rw [← show G.quotient ∘ ambientProjection G.group = G.projection from funext G.projection_eq]
  exact G.quotient.isOpenMap.comp (ambientProjection_open G.group)

private theorem projection_eq_iff (G : Geometry) (u v : ℍ) :
    G.projection u = G.projection v ↔ ∃ g : G.group, (g : ℍ ≃ᵢ ℍ) u = v := by
  rw [← G.projection_eq u, ← G.projection_eq v, G.quotient.injective.eq_iff]
  exact ambientProjection_eq_iff G.group u v

theorem disk_openEmbedding (G : Geometry) (hG : injRadiusAtLeastOne G)
    (z : ℍ) {s : ℝ} (hs : s ≤ 1) :
    IsOpenEmbedding (WPDiskEmbedding.ballProjection G.projection z s) :=
  WPDiskEmbedding.ballProjection_openEmbedding G.group G.projection
    (projection_continuous G) (projection_open G) (projection_eq_iff G) z 2 s
    (fun g hg => hG g hg z) (by linarith only [hs])

theorem unit_disk_injective (G : Geometry) (z : ℍ) :
    InjOn G.projection (ball z 1) :=
  WPDiskEmbedding.projection_ball_injOn G.group G.projection (projection_eq_iff G) z 2 1
    (fun g hg => bolza_injRadiusAtLeastOne G g hg z) (by norm_num)

private abbrev nativeVolume (G : Geometry) : Measure Space :=
  LocalMaximalityCurveDensityTransport.sourceVolume
    G.metric G.group G.disjoint G.quotient

private theorem disk_cayley_area (G : Geometry) (hG : injRadiusAtLeastOne G)
    (z : ℍ) {s : ℝ} (hs : s ≤ 1) :
    Measure.map (G.projection ∘ ThinPartCayleySchwarz.fromDisk z)
      (WPDiskVolume.diskMeasure (Real.tanh (s / 2))) =
      (nativeVolume G).restrict (G.projection '' ball z s) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold 𝓘(ℝ, ThinPartFermi.Plane) ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  exact WPDiskVolume.native_complex_area_pullback G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo z 2 s (fun g hg => hG g hg z)
    (by linarith only [hs])
    (LocalMaximalityCurveDensityRegularity.cover_isometry G.metric G.projection
      G.localDiffeo G.pullback)

/-- The native restriction on an embedded disk has exactly the hyperbolic area
of its lift. -/
theorem disk_measurePreserving (G : Geometry) (hG : injRadiusAtLeastOne G)
    (z : ℍ) {s : ℝ} (hs : s ≤ 1) :
    MeasurePreserving G.projection ((volume : Measure ℍ).restrict (ball z s))
      ((nativeVolume G).restrict (G.projection '' ball z s)) := by
  refine ⟨(projection_continuous G).measurable, ?_⟩
  rw [← CayleyRestriction.fromDisk_ball_map z s,
    AEMeasurable.map_map_of_aemeasurable (projection_continuous G).measurable.aemeasurable
      (CayleyRestriction.fromDisk_ball_aemeasurable z s)]
  exact disk_cayley_area G hG z hs

theorem disk_memLp (G : Geometry) (hG : injRadiusAtLeastOne G)
    (z : ℍ) {s : ℝ} (hs : s ≤ 1) {p : ℝ≥0∞} {f : Space → ℝ}
    (hf : MemLp f p (nativeVolume G)) :
    MemLp (f ∘ G.projection) p ((volume : Measure ℍ).restrict (ball z s)) :=
  (hf.restrict (G.projection '' ball z s)).comp_measurePreserving
    (disk_measurePreserving G hG z hs)

theorem disk_integral_eq (G : Geometry) (hG : injRadiusAtLeastOne G)
    (z : ℍ) {s : ℝ} (hs : s ≤ 1) {f : Space → ℝ}
    (hf : AEStronglyMeasurable f (nativeVolume G)) :
    (∫ w in ball z s, f (G.projection w)) =
      ∫ x in G.projection '' ball z s, f x ∂(nativeVolume G) := by
  have hmap := disk_measurePreserving G hG z hs
  have hlocal : AEStronglyMeasurable f ((nativeVolume G).restrict (G.projection '' ball z s)) :=
    hf.restrict
  rw [← hmap.map_eq] at hlocal ⊢
  exact (integral_map hmap.measurable.aemeasurable hlocal).symm

theorem disk_square_integral_le (G : Geometry) (hG : injRadiusAtLeastOne G)
    (z : ℍ) {s : ℝ} (hs : s ≤ 1) {f : Space → ℝ} (hf : MemLp f 2 (nativeVolume G)) :
    (∫ w in ball z s, f (G.projection w) ^ 2) ≤
      ∫ x, f x ^ 2 ∂(nativeVolume G) := by
  rw [disk_integral_eq G hG z hs hf.integrable_sq.aestronglyMeasurable]
  exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun x => sq_nonneg (f x))
    hf.integrable_sq

end Bolza.KYBall.DiskEmbedding
