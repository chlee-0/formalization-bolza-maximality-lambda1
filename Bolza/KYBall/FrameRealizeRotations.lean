/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FrameRealizeColumns
import Bolza.AntipodalChange

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.FrameRealizeRotations

open GluedCurve MeasureTheory SpectralTrace MarkedFrameTypes FrameRealizeColumns
open NativeTraceCovariance (axes trialSign)
open NativeQuarterCovariance (frameSign framePerm)
open scoped BigOperators

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "B" => SigmaLiftBase.markedComparison

private theorem pointwise_row {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : f =ᵐ[Volume] g) : f = g := by
  letI := LocalMaximalityModelMetric.bundle (gC := markedGeometry.metric)
  letI : Volume.IsOpenPosMeasure := by
    change (ThinPartSourceVolume.metricVolume markedGeometry.group markedGeometry.disjoint
      markedGeometry.quotient).IsOpenPosMeasure
    rw [← T3NativeWPMeasure.native_volume markedGeometry]
    exact T3NativeWPMeasure.positive_native_volume markedGeometry
  exact (hf.ae_eq_iff_eq Volume hg).mp h

private theorem scaled_row {d : Space → Space}
    (hd : MeasurePreserving d Volume Volume) (hc : Continuous d)
    (f g : Space → ℝ) (hf : Reference.Smooth f) (hg : Reference.Smooth g)
    (u v : ColumnSpace) (a s : ℝ)
    (hfu : f =ᵐ[Volume] (a • u : ColumnSpace)) (hgv : g =ᵐ[Volume] (a • v : ColumnSpace))
    (hrow : (fun p => u (d p)) =ᵐ[Volume] fun p => s * v p) :
    ∀ p, f (d p) = s * g p := by
  have h₁ := hd.quasiMeasurePreserving.ae (hfu.trans (Lp.coeFn_smul a u))
  have h₂ := hgv.trans (Lp.coeFn_smul a v)
  have he : (fun p => f (d p)) =ᵐ[Volume] fun p => s * g p := by
    filter_upwards [h₁, h₂, hrow] with p hp hq hr
    change f (d p) = a * u (d p) at hp
    change g p = a * v p at hq
    rw [hp, hq, hr]
    ring
  exact congrFun (pointwise_row (hf.continuous.comp hc) (continuous_const.mul hg.continuous) he)

theorem generator_rows (T : Intertwiner) (a : ℝ) (f : Fin 3 → Space → ℝ)
    (hf : ∀ i, Reference.Smooth (f i))
    (hrep : ∀ i, f i =ᵐ[Volume] (a • column T i : ColumnSpace))
    (g : GeneratorTransport.Generator) (i : Fin 3) (p : Space) :
    f i (g.homeomorph p) = trialSign g i * f (axes g i) p := by
  obtain ⟨lift, _, hlift, _, _⟩ := NativeDeckLift.exists_native_lifts B
  have hd := NativeDeckLiftVolume.deck_measurePreserving B (lift g)
  rw [hlift g] at hd
  exact scaled_row hd g.homeomorph.continuous _ _ (hf i) (hf (axes g i))
    _ _ a _ (hrep i) (hrep (axes g i))
    ((FirstEigenspace.SectorRows.forward_rows B T).1 g i) p

theorem quarter_rows (T : Intertwiner) (a : ℝ) (f : Fin 3 → Space → ℝ)
    (hf : ∀ i, Reference.Smooth (f i))
    (hrep : ∀ i, f i =ᵐ[Volume] (a • column T i : ColumnSpace))
    (i : Fin 3) (p : Space) :
    f i (GlobalQuarter.homeomorph p) = frameSign i * f (framePerm i) p := by
  obtain ⟨_, q, _, hq, _⟩ := NativeDeckLift.exists_native_lifts B
  have hd := NativeDeckLiftVolume.deck_measurePreserving B q
  rw [hq] at hd
  exact scaled_row hd GlobalQuarter.homeomorph.continuous _ _ (hf i) (hf (framePerm i))
    _ _ a _ (hrep i) (hrep (framePerm i))
    ((FirstEigenspace.SectorRows.forward_rows B T).2 i) p

theorem antipodal_rows (A : Cover) (hodd : AntipodalOddOnFirst A)
    (T : Intertwiner) (hspan : SpansFirst A T) (a : ℝ) (f : Fin 3 → Space → ℝ)
    (hf : ∀ i, Reference.Smooth (f i))
    (hrep : ∀ i, f i =ᵐ[Volume] (a • column T i : ColumnSpace))
    (i : Fin 3) (p : Space) :
    f i (Antipodal.antipodal p) = -f i p := by
  obtain ⟨_, ch, _, _, _, hmap, _⟩ := AntipodalChange.antipodal_change markedGeometry A
  have hd := ch.preserving
  rw [show (ch.map : Space → Space) = Antipodal.antipodal from funext hmap] at hd
  have hr := hodd (column T i) (column_mem A T hspan i)
  exact (scaled_row hd Antipodal.antipodal.continuous _ _ (hf i) (hf i)
    _ _ a (-1) (hrep i) (hrep i) (by simpa only [neg_one_mul] using hr) p).trans (neg_one_mul _)

/-- The column change is the cyclic relabeling from [Z,X,Y] to [X,Y,Z]. -/
theorem generator_row_in_ky_order (f : Fin 3 → ℝ) (g : GeneratorTransport.Generator) (i : Fin 3) :
    (∑ j : Fin 3, SphereGeneratorAction.matrix g (i + 1) (j + 1) * f (j + 1)) =
      trialSign g (i + 1) * f (axes g (i + 1)) := by
  cases g <;> fin_cases i <;>
    norm_num [Fin.sum_univ_three, SphereGeneratorAction.matrix, Octahedral.turnX,
      Octahedral.turnZ, Octahedral.cycle, trialSign, axes]

end Bolza.KYBall.FrameRealizeRotations
