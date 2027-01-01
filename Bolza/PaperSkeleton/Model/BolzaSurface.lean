/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.MarkedWitness

noncomputable section

namespace Bolza

open Bolza.PaperSkeleton
open Bundle Manifold
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "P" => 𝓘(ℝ, Plane)

/-- The marked octagon quotient used to realize the canonical Bolza surface. -/
def bolzaModel : Model.Surface :=
  Reference.surface KYGlobal.MarkedWitness.witness

/-- The canonical Bolza surface, with the atlas and Riemannian bundle of the
marked octagon realization. -/
abbrev BolzaSurface : Type := bolzaModel.carrier

instance bolzaMetricSmooth :
    IsContMDiffRiemannianBundle P ∞ Plane (fun x : BolzaSurface => TangentSpace P x) := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle bolzaModel.projection
    bolzaModel.localDiffeo bolzaModel.pullback (Model.projection_surjective bolzaModel)
  exact IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

end Bolza
