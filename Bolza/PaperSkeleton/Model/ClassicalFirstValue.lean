/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model.Spectrum

noncomputable section
open scoped ContDiff Manifold
namespace Bolza.PaperSkeleton.Model

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- Classical first positive value on the quotient, defined by smooth solutions. -/
theorem sInf_positive_classical (X : Surface) :
    sInf {t : ℝ | 0 < t ∧ ∃ g : X.carrier → ℝ, ContMDiff P IR ∞ g ∧ g ≠ 0 ∧
      ∀ y, laplacian X g y = t * g y} = lambda1 X :=
  (lambda1_isLeast X).csInf_eq

end Bolza.PaperSkeleton.Model
