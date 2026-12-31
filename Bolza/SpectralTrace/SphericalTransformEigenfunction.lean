/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SphericalTransformData
import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Basic

noncomputable section

open scoped UpperHalfPlane
open Bolza.SpectralTrace.SphericalTransformData

namespace Bolza.SpectralTrace.SphericalTransformEigenfunction

/-- The explicit model power has the eigenvalue `1/4 + r²` for the
nonnegative strong hyperbolic Laplacian used by TauCeti. -/
theorem hyperbolicLaplacian_modelPower (r : ℂ) (z : ℍ) :
    TauCeti.UpperHalfPlane.hyperbolicLaplacian (modelPower r) z =
      (1 / 4 + r ^ 2) * modelPower r z := by
  have hs : (1 / 2 + Complex.I * r) * (1 - (1 / 2 + Complex.I * r)) =
      (1 / 4 + r ^ 2 : ℂ) := by
    calc
      _ = 1 / 4 - r ^ 2 * Complex.I ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  unfold modelPower
  simpa only [hs] using
    TauCeti.UpperHalfPlane.hyperbolicLaplacian_im_cpow (1 / 2 + Complex.I * r) z

end Bolza.SpectralTrace.SphericalTransformEigenfunction
