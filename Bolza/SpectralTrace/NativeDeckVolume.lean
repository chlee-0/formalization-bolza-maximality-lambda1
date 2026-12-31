/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartAmbientDivergence

/-! The actual deck action preserves native hyperbolic area. -/

noncomputable section

open MeasureTheory
open scoped UpperHalfPlane

namespace Bolza.SpectralTrace.NativeDeckVolume

open ThinPartFermi (lift inverse_right)
open ThinPartFermiVolume (area lift_measurePreserving)
open ThinPartAmbientDivergence (deck deck_apply)
open ThinPartAmbientCharts (action AnalyticAction LocalDisjoint)

/-- Transport the Fermi-coordinate deck action by the scale-one area map. -/
theorem measurePreserving (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) (g : Γ) :
    MeasurePreserving (fun w : ℍ => (g : ℍ ≃ᵢ ℍ) w) volume volume := by
  have hl := lift_measurePreserving 1 zero_lt_one
  have hd : MeasurePreserving (deck Γ g) (area 1) (area 1) := by
    simpa only [area, ThinPartWeightedDivergence.weightedArea, one_mul] using
      ThinPartAmbientDivergence.deck_measurePreserving Γ h ha g
  have hcomp := hl.comp hd
  have he : (lift 1) ∘ deck Γ g = (fun w : ℍ => (g : ℍ ≃ᵢ ℍ) w) ∘ lift 1 := by
    funext p
    change lift 1 (deck Γ g p) = (g : ℍ ≃ᵢ ℍ) (lift 1 p)
    rw [deck_apply, inverse_right 1 one_ne_zero]
  have hg := (g : ℍ ≃ᵢ ℍ).continuous.measurable
  refine ⟨hg, ?_⟩
  calc
    Measure.map (fun w : ℍ => (g : ℍ ≃ᵢ ℍ) w) volume =
        Measure.map (fun w : ℍ => (g : ℍ ≃ᵢ ℍ) w) (Measure.map (lift 1) (area 1)) :=
      congrArg _ hl.map_eq.symm
    _ = Measure.map ((fun w : ℍ => (g : ℍ ≃ᵢ ℍ) w) ∘ lift 1) (area 1) :=
      Measure.map_map hg hl.measurable
    _ = volume := by rw [← he]; exact hcomp.map_eq

/-- Supply the measure-invariance input for periodization on an analytic deck group. -/
theorem invariant (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := action Γ
    SMulInvariantMeasure Γ ℍ volume := by
  letI := action Γ
  constructor
  intro g s hs
  have hg := measurePreserving Γ h ha g
  change (volume : Measure ℍ) ((fun w : ℍ => (g : ℍ ≃ᵢ ℍ) w) ⁻¹' s) = volume s
  rw [← Measure.map_apply hg.measurable hs, hg.map_eq]

end Bolza.SpectralTrace.NativeDeckVolume

#print axioms Bolza.SpectralTrace.NativeDeckVolume.measurePreserving
#print axioms Bolza.SpectralTrace.NativeDeckVolume.invariant
