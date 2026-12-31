/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.LineCellMode
import Bolza.SpectralTrace.LineTriangleExclusion

/-! Scalar trace exclusion for the native oriented action. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineNativeExclusion

open R2FMetricTransport (geometry)
open SigmaLiftBase (markedComparison)
open EigenRegularityNative (eigenspaceAt)
open FirstEigenspace.Deck (eigenspaceAction)
open FirstEigenspace.Invariant (Stable)

private abbrev G := geometry markedComparison

/-- Every invariant line of the native oriented action has eigenvalue
outside the interval of positive eigenvalues at most four. -/
theorem not_invariant_line (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {e : ℝ} (he : e ≠ 0) (hle : e ≤ 4)
    (S : Submodule ℝ (eigenspaceAt G A e))
    (hd : Module.finrank ℝ S = 1)
    (hS : ∀ d, Stable S (eigenspaceAction markedComparison A e d)) : False := by
  obtain ⟨χ, V, U, hχ, hNorm, hRep, hSmooth, hEigen, hEquiv, hMean⟩ :=
    LineCellMode.exists_unit_mode_of_line A he S hd hS
  exact LineTriangleExclusion.not_low_scalar_mode χ hχ e hle V U
    hNorm hRep hSmooth hEigen hEquiv hMean

end Bolza.SpectralTrace.LineNativeExclusion
