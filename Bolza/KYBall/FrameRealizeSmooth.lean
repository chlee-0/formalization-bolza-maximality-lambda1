/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FrameRealizeColumns
import Bolza.SpectralTrace.EigenGradient
import Bolza.SpectralTrace.SigmaLiftCellMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.FrameRealizeSmooth

open GluedCurve MeasureTheory SpectralTrace MarkedFrameTypes FrameRealizeColumns
open scoped ContDiff Manifold UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "B" => SigmaLiftBase.markedComparison

private theorem smooth_of_cover (f : Space → ℝ) (u : ℍ → ℝ)
    (hu : ContDiffOn ℝ ∞ (u ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hcomp : ∀ z, f (markedGeometry.projection z) = u z) : Reference.Smooth f := by
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ u := by
    intro z
    have h := hu.contDiffAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
    have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℍ → ℂ) z :=
      (ThinPartFermiCovering.coe_analytic z).of_le (by simp)
    have he : (u ∘ UpperHalfPlane.ofComplex) ∘ ((↑) : ℍ → ℂ) = u := by
      funext w
      change u (UpperHalfPlane.ofComplex (w : ℂ)) = u w
      exact congrArg u (UpperHalfPlane.ofComplex_apply w)
    simpa only [he] using h.contMDiffAt.comp z hc
  intro p
  obtain ⟨z, rfl⟩ := T3NativeWPCover.surjective markedGeometry p
  let hd := R2FMetricTransport.Base.projection_real B z
  have hi : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ hd.localInverse (markedGeometry.projection z) :=
    hd.contMDiffAt_localInverse.of_le (by simp)
  refine ((hs (hd.localInverse (markedGeometry.projection z))).comp
    (markedGeometry.projection z) hi).congr_of_eventuallyEq ?_
  filter_upwards [hd.localInverse_eventuallyEq_right] with q hq
  change markedGeometry.projection (hd.localInverse q) = q at hq
  change f q = u (hd.localInverse q)
  exact (congrArg f hq).symm.trans (hcomp _)

/-- Native local elliptic regularity descends through the marked analytic cover. -/
theorem exists_smooth_representative (A : Cover) (v : ColumnSpace)
    (hv : v ∈ BolzaSpectralInput.eigenspace markedGeometry A) :
    ∃ f : Space → ℝ, Reference.Smooth f ∧ f =ᵐ[Volume] v := by
  let G := markedGeometry
  letI := ThinPartAmbientCharts.action G.group
  obtain ⟨u, hu, hae, hdeck, _⟩ := EigenGradient.exists_smooth_lift G A
    (e := BolzaSpectralInput.lambdaB G A) hv
  let s : Space → ℍ := (T3NativeWPCover.surjective G).hasRightInverse.choose
  have hs : Function.RightInverse s G.projection :=
    (T3NativeWPCover.surjective G).hasRightInverse.choose_spec
  let f : Space → ℝ := u ∘ s
  have hcomp (z : ℍ) : f (G.projection z) = u z := by
    have hq := hs (G.projection z)
    have hq' : G.quotient (ThinPartEmbeddedCollar.ambientProjection G.group (s (G.projection z))) =
        G.quotient (ThinPartEmbeddedCollar.ambientProjection G.group z) := by
      simpa only [G.projection_eq] using hq
    obtain ⟨g, hg⟩ := (ThinPartEmbeddedCollar.ambientProjection_eq_iff G.group _ _).mp
      (G.quotient.injective hq')
    exact ((hdeck g (s (G.projection z))).symm.trans (congrArg u hg))
  have hf := smooth_of_cover f u hu hcomp
  refine ⟨f, hf, ?_⟩
  have hm := SigmaLiftCellMeasure.cell_measurePreserving B UpperHalfPlane.I
  have hmeas : MeasurableSet {p : Space | f p = v p} :=
    measurableSet_eq_fun hf.continuous.measurable (Lp.stronglyMeasurable v).measurable
  have he : f =ᵐ[Measure.map G.projection
      (volume.restrict (ThinPartNativeDirichlet.cell G.group UpperHalfPlane.I))] v :=
    (ae_map_iff hm.measurable.aemeasurable hmeas).mpr
    ((ae_restrict_of_ae hae).mono fun z hz => (hcomp z).trans hz)
  rwa [hm.map_eq] at he

theorem lift_value_eq (A : Cover) {v : ColumnSpace} {f : Space → ℝ}
    (hf : Reference.Smooth f) (h : f =ᵐ[Volume] v) :
    Reference.value markedGeometry A (Reference.lift markedGeometry A f hf) = v := by
  have hlift : (fun p => Reference.value markedGeometry A
      (Reference.lift markedGeometry A f hf) p) =ᵐ[Volume] f :=
    T3AxialBaseline.liftSmooth_ae markedGeometry A f hf
  exact Lp.ext (Filter.EventuallyEq.trans hlift h)

end Bolza.KYBall.FrameRealizeSmooth
