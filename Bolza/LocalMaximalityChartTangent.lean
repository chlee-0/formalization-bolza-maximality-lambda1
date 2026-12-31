/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.LocalMaximalityChartTangent
open Topology Bundle
open scoped ContDiff Manifold
local notation "I" => 𝓘(ℝ,ℂ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold I ω M]
  (e : OpenPartialHomeomorph M ℂ) (he : e ∈ IsManifold.maximalAtlas I ω M)

include he in
/-- The actual chart derivative is continuous on the total bundle over its source. -/
theorem coordinates_continuous :
    Continuous (fun z : {z : TangentBundle I M // z.proj ∈ e.source} =>
      mfderiv I I e z.val.proj z.val.2) := by
  have ht : Continuous (fun z : {z : TangentBundle I M // z.proj ∈ e.source} =>
      tangentMap I I e z.val) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact ((contMDiffAt_of_mem_maximalAtlas he z.property).continuousAt_tangentMap
      (by simp : (1 : ℕ∞ω) ≤ ω)).comp continuous_subtypeVal.continuousAt
  exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph I).continuous.comp ht)
end Bolza.LocalMaximalityChartTangent

run_cmd do
  let n := ``Bolza.LocalMaximalityChartTangent.coordinates_continuous
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
