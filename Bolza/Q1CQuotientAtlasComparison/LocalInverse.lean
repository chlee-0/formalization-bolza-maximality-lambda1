/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

namespace Bolza.Q1CQuotientAtlasComparison.LocalInverse

open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₀ E₁ E₂ : Type*} [NormedAddCommGroup E₀] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
  [NormedSpace 𝕜 E₀] [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂]
  {H₀ H₁ H₂ : Type*} [TopologicalSpace H₀] [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₀ : ModelWithCorners 𝕜 E₀ H₀} {I₁ : ModelWithCorners 𝕜 E₁ H₁}
  {I₂ : ModelWithCorners 𝕜 E₂ H₂}
  {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace H₀ X] [ChartedSpace H₁ Y] [ChartedSpace H₂ Z]
  {n : ℕ∞ω} {p : X → Y} {q : X → Z} {f : Y → Z}

/-- A commuting map agrees locally with `q` composed with an inverse branch of `p`. -/
theorem contMDiff_of_projection (hp : IsLocalDiffeomorph I₀ I₁ n p)
    (hs : Function.Surjective p) (hq : ContMDiff I₀ I₂ n q)
    (hcomm : ∀ x, f (p x) = q x) : ContMDiff I₁ I₂ n f := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  have hbranch := (hp x).contMDiffAt_localInverse
  refine ((hq ((hp x).localInverse (p x))).comp (p x) hbranch).congr_of_eventuallyEq ?_
  filter_upwards [(hp x).localInverse_eventuallyEq_right] with u hu
  change p ((hp x).localInverse u) = u at hu
  change f u = q ((hp x).localInverse u)
  exact (congrArg f hu).symm.trans (hcomm _)

end Bolza.Q1CQuotientAtlasComparison.LocalInverse
