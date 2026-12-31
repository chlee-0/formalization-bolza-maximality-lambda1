/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.NativeDeckVolume
import Bolza.ThinPartAmbientVolume
import Bolza.WPNativeBolzaEvaluation

noncomputable section

namespace Bolza.SpectralTrace.EigenRegularityDeck

open Filter GluedCurve MeasureTheory Set
open scoped UpperHalfPlane
open ThinPartAmbientCharts (action)
open WPNativeBolzaEvaluation (Geometry)

variable (G : Geometry)

private theorem upper_open_positive :
    Measure.IsOpenPosMeasure (volume : Measure ℍ) := by
  constructor
  intro U hU hne
  let L := ThinPartFermi.homeomorph 1 one_ne_zero
  have hp := ThinPartFermiVolume.lift_measurePreserving 1 zero_lt_one
  obtain ⟨z, hz⟩ := hne
  have hn : (L ⁻¹' U).Nonempty := ⟨L.symm z, by simpa only [mem_preimage, L.apply_symm_apply] using hz⟩
  have hpos := ThinPartAmbientVolume.coordinate_open_positive (L ⁻¹' U)
    (hU.preimage L.continuous) hn
  rw [ThinPartAmbientVolume.coordinateVolume_eq] at hpos
  have hpre : ThinPartFermiVolume.area 1 (L ⁻¹' U) = (volume : Measure ℍ) U :=
    hp.measure_preimage hU.measurableSet.nullMeasurableSet
  rw [← hpre]
  exact hpos.ne'

/-- A continuous representative of a pulled-back source function is deck invariant everywhere. -/
theorem invariant_of_ae_lift {u : Space → ℝ} {f : ℍ → ℝ}
    (hf : Continuous f) (hae : f =ᵐ[(volume : Measure ℍ)] (fun z => u (G.projection z))) :
    letI := action G.group
    ∀ (γ : G.group) (z : ℍ), f (γ • z) = f z := by
  letI := action G.group
  letI := upper_open_positive
  intro γ z
  have hp := NativeDeckVolume.measurePreserving G.group G.disjoint G.analytic γ
  have hi (w : ℍ) : G.projection (γ • w) = G.projection w := by
    exact (G.projection_eq (γ • w)).symm.trans
      ((congrArg G.quotient (ThinPartAmbientCharts.projection_invariant G.group γ w)).trans
        (G.projection_eq w))
  have h : (fun w : ℍ => f (γ • w)) =ᵐ[volume] f := by
    filter_upwards [hp.quasiMeasurePreserving.ae hae, hae] with w hw hfw
    change f (γ • w) = u (G.projection (γ • w)) at hw
    rw [hw, hi w, hfw]
  exact congrFun (((hf.comp (γ : ℍ ≃ᵢ ℍ).continuous).ae_eq_iff_eq volume hf).mp h) z

end Bolza.SpectralTrace.EigenRegularityDeck
