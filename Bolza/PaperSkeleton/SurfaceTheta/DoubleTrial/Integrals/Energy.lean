/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Admission
public import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.PieceGradient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Energy

open scoped NNReal
open Set MeasureTheory
open HyperbolicPolygons.Hexagon HyperbolicPants.Area HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.DoubleAtlasBall
open ThetaFamily.OrbitSurface.ConcreteAtlas ThetaFamily.OrbitSurface.ClosedDouble
open LipschitzNativeH1.Admission
open DoubleTrial.Descent DoubleTrial.Surface
open Integrals.Volume Integrals.PieceGradient

/-- The pants energy is the sum of the ordinary hyperbolic gradient
integrals of its two constituent hexagons. -/
def pantsEnergy {H : RightAngledHexagon} (f : Pants H → ℝ) : ℝ :=
  (∫ p, pieceEnergyDensity f false p ∂pieceArea H) +
    ∫ p, pieceEnergyDensity f true p ∂pieceArea H

private theorem half_energy (l : Lengths) (t : Triple) (f : Pants (thetaHexagon l) → ℝ)
    (hc : CuffCompatible t f) (b : Bool)
    (hg : Integrable (fun p => gradientNorm (surfaceTrial l t f hc) (half l t b p) ^ 2)
      (pantsArea (thetaHexagon l))) :
    (∫ p, gradientNorm (surfaceTrial l t f hc) (half l t b p) ^ 2 ∂pantsArea (thetaHexagon l)) =
      pantsEnergy f := by
  rw [pantsArea] at hg ⊢
  rw [integral_map_add (left_isometry _).continuous.measurable
    (right_isometry _).continuous.measurable hg, pantsEnergy]
  congr 1
  · exact integral_congr_ae ((piece_energy_ae l t f hc b false ∅ measure_empty).mono
      (fun _ h => h.2))
  · exact integral_congr_ae ((piece_energy_ae l t f hc b true ∅ measure_empty).mono
      (fun _ h => h.2))

/-- The two pants contribute identical ordinary energy to the admitted
weak gradient. Integrability comes from TS2a. -/
theorem surfaceTrial_gradient_energy (l : Lengths) (t : Triple) (f : Pants (thetaHexagon l) → ℝ)
    (hc : CuffCompatible t f)
    (hLp : MemLp (gradientNorm (surfaceTrial l t f hc)) 2 (sourceVolume (closedDoubleSurface l t))) :
    (∫ x, gradientNorm (surfaceTrial l t f hc) x ^ 2 ∂sourceVolume (closedDoubleSurface l t)) =
      2 * pantsEnergy f := by
  let g := fun x => gradientNorm (surfaceTrial l t f hc) x ^ 2
  have hg : Integrable g (PaperSkeleton.Model.volume (closedDoubleSurface l t)) := by
    rw [volume_eq]
    exact (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).mp hLp
  change (∫ x, g x ∂sourceVolume (closedDoubleSurface l t)) = _
  rw [← volume_eq, integral_halves l t g hg]
  rw [volume_eq_halves] at hg
  have h₀ := hg.left_of_add_measure.comp_measurable (half_continuous l t false).measurable
  have h₁ := hg.right_of_add_measure.comp_measurable (half_continuous l t true).measurable
  change (∫ p, g (half l t false p) ∂pantsArea (thetaHexagon l)) +
    (∫ p, g (half l t true p) ∂pantsArea (thetaHexagon l)) = _
  rw [half_energy l t f hc false h₀, half_energy l t f hc true h₁, two_mul]

/-- The native Dirichlet energy of the glued H¹ trial is twice the
independent pants energy. -/
theorem surfaceTrial_dirichlet (l : Lengths) (t : Triple) (f : Pants (thetaHexagon l) → ℝ)
    (hc : CuffCompatible t f) {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ u : SourceH1 (closedDoubleSurface l t),
      (sourceValue (closedDoubleSurface l t) u =ᵐ[sourceVolume (closedDoubleSurface l t)]
        surfaceTrial l t f hc) ∧
      sourceDirichlet (closedDoubleSurface l t) u u = 2 * pantsEnergy f := by
  obtain ⟨u, hu, _, hLp, hE⟩ := Integrals.Admission.surfaceTrial_native_h1 l t f hc hf
  exact ⟨u, hu, hE.trans (surfaceTrial_gradient_energy l t f hc hLp)⟩

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.Energy
