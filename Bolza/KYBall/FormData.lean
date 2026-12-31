/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Real.Basic

namespace Bolza.KYBall.FormData

/-- Two transported forms with their entry readouts, the density and curvature
identities, and the centered variational inequality. The native specialization
installs the member metric in each readout. -/
structure Forms (H : Type*) [AddCommGroup H] [Module ℝ H]
    (energyEntries massEntries : H → H → ℝ) (one : H) (total : ℝ)
    (lowerDensity upperDensity : Prop) (representsPhi : H → Prop) (curvatureLoad : H → ℝ)
    (variationalBound : LinearMap.BilinForm ℝ H → LinearMap.BilinForm ℝ H → Prop) where
  Q : LinearMap.BilinForm ℝ H
  mass : LinearMap.BilinForm ℝ H
  q_eq : ∀ u v : H, Q u v = energyEntries u v
  mass_eq : ∀ u v : H, mass u v = massEntries u v
  total_eq : mass one one = total
  lower : lowerDensity
  upper : upperDensity
  phiH1 : H
  phi_eq : representsPhi phiH1
  curvatureEquation : ∀ v : H, Q phiH1 v = curvatureLoad v
  variational : variationalBound mass Q

end Bolza.KYBall.FormData
