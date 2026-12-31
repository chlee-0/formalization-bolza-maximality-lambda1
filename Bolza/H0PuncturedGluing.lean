/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.Complex.RemovableSingularity
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.H0PuncturedGluing
open Complex Set Filter
open scoped Topology

/-- Equality on a punctured complex neighborhood fixes the common continuous center. -/
theorem center_eq (f g : ℂ → ℂ) (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : f 0=g 0 := by
  haveI : NeBot (𝓝[≠] (0 : ℂ)) := inferInstance
  have hfl : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (f 0)) := hf.mono_left nhdsWithin_le_nhds
  have hgl : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 (g 0)) := hg.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hfl (hgl.congr' he.symm)

/-- The punctured equality remains on its actual open overlap; no off-domain law is assumed. -/
theorem eq_on_open (f g : ℂ → ℂ) (V : Set ℂ) (hV : IsOpen V) (h0 : 0∈V)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : ∀ z∈V,z≠0 → f z=g z) : f 0=g 0 := by
  apply center_eq f g hf hg
  have hv : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ),z∈V :=
    mem_nhdsWithin_of_mem_nhds (hV.mem_nhds h0)
  have hn : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ),z≠0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hz
  filter_upwards [hv,hn] with z hz hz0
  exact he z hz hz0
end Bolza.H0PuncturedGluing

run_cmd do
  for n in [``Bolza.H0PuncturedGluing.center_eq,``Bolza.H0PuncturedGluing.eq_on_open] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"
#print Bolza.H0PuncturedGluing.center_eq
#print axioms Bolza.H0PuncturedGluing.center_eq
#print Bolza.H0PuncturedGluing.eq_on_open
#print axioms Bolza.H0PuncturedGluing.eq_on_open
#print tendsto_nhds_unique
#print axioms tendsto_nhds_unique
