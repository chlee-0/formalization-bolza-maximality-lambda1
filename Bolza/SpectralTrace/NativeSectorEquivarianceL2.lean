/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Homeomorph.Defs

/-! Inverse pullback on a fixed measure gives a left representation. The same native
measure can be used for either real or complex (L^2). The real-to-complex map below is
induced by the usual scalar embedding on a.e. values. This uses Mathlib
`Lp.compMeasurePreservingₗ` and its a.e. coercion formula in the core view.
TauCeti f98bd9c3's `RepresentationTheory/Continuous/LpKoopman.lean`, lines 64–85,
supplies continuous Koopman representations with the same inverse convention. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeSectorEquivarianceL2

open MeasureTheory
open scoped ENNReal

variable {X D : Type*} [TopologicalSpace X] [MeasurableSpace X] [Group D]
variable (mu : Measure X) (deck : D →* X ≃ₜ X)
variable (hmp : ∀ d, MeasurePreserving (deck d : X → X) mu mu)

/-- The left action on scalar L2, with `U d f = f ∘ deck(d⁻¹)` a.e. -/
def inversePullback (k : Type*) [NormedField k] : Representation k D (Lp k 2 mu) where
  toFun d := Lp.compMeasurePreservingₗ k (deck d⁻¹) (hmp d⁻¹)
  map_one' := by
    apply LinearMap.ext
    intro f
    change Lp.compMeasurePreserving _ (hmp (1 : D)⁻¹) f = f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f (hmp (1 : D)⁻¹)] with x hx
    rw [hx]
    simp only [Function.comp_apply, inv_one, map_one, Homeomorph.one_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    change Lp.compMeasurePreserving _ (hmp (g * h)⁻¹) f =
      Lp.compMeasurePreserving _ (hmp g⁻¹) (Lp.compMeasurePreserving _ (hmp h⁻¹) f)
    apply Lp.ext
    have hi := Filter.Tendsto.eventually (hmp g⁻¹).quasiMeasurePreserving.tendsto_ae
      (Lp.coeFn_compMeasurePreserving f (hmp h⁻¹))
    filter_upwards [Lp.coeFn_compMeasurePreserving f (hmp (g * h)⁻¹),
      Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving _ (hmp h⁻¹) f) (hmp g⁻¹),
      hi] with x hx hy hz
    simp only [Function.comp_apply] at hx hy hz
    rw [hx, hy, hz, mul_inv_rev, map_mul, Homeomorph.mul_apply]

/-- At an inverse lift the action is forward composition with the corresponding homeomorphism. -/
theorem inversePullback_inv_ae {k : Type*} [NormedField k] (d : D) (f : Lp k 2 mu) :
    (inversePullback mu deck hmp k d⁻¹ f : X → k) =ᵐ[mu] fun p => f (deck d p) := by
  change (Lp.compMeasurePreserving _ (hmp (d⁻¹)⁻¹) f : X → k) =ᵐ[mu] _
  filter_upwards [Lp.coeFn_compMeasurePreserving f (hmp (d⁻¹)⁻¹)] with x hx
  rw [hx]
  simp only [Function.comp_apply, inv_inv]

/-- Scalar inclusion on the same L2 measure, induced by `Complex.ofReal`. -/
def realToComplex : Lp ℝ 2 mu →ₗ[ℝ] Lp ℂ 2 mu :=
  Complex.ofRealCLM.compLpₗ 2 mu

/-- The scalar inclusion is literally real-to-complex inclusion on a.e. values. -/
theorem realToComplex_ae (f : Lp ℝ 2 mu) :
    (realToComplex mu f : X → ℂ) =ᵐ[mu] fun x => (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp' f

theorem realToComplex_injective : Function.Injective (realToComplex mu) := by
  intro f g h
  apply Lp.ext
  filter_upwards [realToComplex_ae mu f, realToComplex_ae mu g] with x hx hy
  have he : (f x : ℂ) = (g x : ℂ) := by rw [← hx, ← hy, h]
  exact congrArg Complex.re he

/-- Scalar inclusion commutes with the native deck action at each inverse lift. -/
theorem realToComplex_inversePullback_inv (d : D) (f : Lp ℝ 2 mu) :
    realToComplex mu (inversePullback mu deck hmp ℝ d⁻¹ f) =
      inversePullback mu deck hmp ℂ d⁻¹ (realToComplex mu f) := by
  apply Lp.ext
  have hi := Filter.Tendsto.eventually (hmp d).quasiMeasurePreserving.tendsto_ae
    (realToComplex_ae mu f)
  filter_upwards [realToComplex_ae mu (inversePullback mu deck hmp ℝ d⁻¹ f),
    inversePullback_inv_ae mu deck hmp d f,
    inversePullback_inv_ae mu deck hmp d (realToComplex mu f), hi] with x hx hy hz hw
  rw [hx, hy, hz, hw]

end Bolza.SpectralTrace.NativeSectorEquivarianceL2
