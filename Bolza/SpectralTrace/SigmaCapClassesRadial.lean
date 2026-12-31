/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapClassesProfile
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCapClassesRadial

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open TauCeti.UpperHalfPlane (geodesicLine geodesicLine_zero smul_geodesicLine
  exists_geodesicLine_zero_eq_and_dist_eq)
open SigmaCapClassesProfile
open TheoryFirst.CompactConvolution (convolution)

theorem convolution_invariant (g : PSL(2, ℝ)) (z w : ℍ) :
    convolution volume halfProfile (g • z) (g • w) =
      convolution volume halfProfile z w := by
  let f : ℍ → ℂ := fun u => halfProfile (dist (g • z) u) * halfProfile (dist u (g • w))
  have hp := (measurePreserving_smul g (volume : Measure ℍ)).integral_comp
    (IsometryEquiv.constSMul (X := ℍ) g).toHomeomorph.measurableEmbedding f
  change (∫ u : ℍ, f (g • u)) = ∫ u : ℍ, f u at hp
  simpa only [convolution, f, dist_smul] using hp.symm

/-- The same radial profile gives the two-centre convolution at every pair. -/
theorem convolution_radial (z w : ℍ) :
    convolution volume halfProfile z w = k₂ (dist z w) := by
  obtain ⟨g, hz, hw⟩ := exists_geodesicLine_zero_eq_and_dist_eq z w
  rw [k₂, abs_of_nonneg dist_nonneg]
  have hz' : g • UpperHalfPlane.I = z := (geodesicLine_zero g).symm.trans hz
  have hw' : g • geodesicLine 1 (dist z w) = w := by
    rw [smul_geodesicLine, mul_one, hw]
  calc
    _ = convolution volume halfProfile (g • UpperHalfPlane.I)
          (g • geodesicLine 1 (dist z w)) := congrArg₂ _ hz'.symm hw'.symm
    _ = _ := convolution_invariant g _ _

end Bolza.SpectralTrace.SigmaCapClassesRadial
