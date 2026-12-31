/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeFrameRemainingBounds

/-! Permutation invariance and quartic normalization of the RU2 corrector energy. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZRU2Algebra

open GluedCurve MeasureTheory
open scoped ContDiff Manifold BigOperators
open WPNativeBolzaEvaluation (Geometry)
open NativeFrameRemainingBounds (trialSquare trialSquare_ae trialCorrector)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

/-- The cyclic list contains each unordered pair exactly once. -/
theorem cycle_sum_eq_half (q : Fin 3 → Fin 3 → ℝ)
    (hSym : ∀ i j, q i j = q j i) (hDiag : ∀ i, q i i = 0) :
    (∑ i : Fin 3, q (i + 1) (i + 2)) = (∑ i : Fin 3, ∑ j : Fin 3, q i j) / 2 := by
  simp only [Fin.sum_univ_three]
  change q 1 2 + q 2 0 + q 0 1 =
    ((q 0 0 + q 0 1 + q 0 2) + (q 1 0 + q 1 1 + q 1 2) +
      (q 2 0 + q 2 1 + q 2 2)) / 2
  rw [hDiag 0, hDiag 1, hDiag 2, hSym 0 2, hSym 1 0, hSym 2 1]
  ring

theorem cycle_sum_perm (q : Fin 3 → Fin 3 → ℝ)
    (hSym : ∀ i j, q i j = q j i) (hDiag : ∀ i, q i i = 0) (σ : Equiv.Perm (Fin 3)) :
    (∑ i : Fin 3, q (σ (i + 1)) (σ (i + 2))) = ∑ i : Fin 3, q (i + 1) (i + 2) := by
  have h := cycle_sum_eq_half (fun i j => q (σ i) (σ j))
    (fun i j => hSym (σ i) (σ j)) (fun i => hDiag (σ i))
  change (∑ i : Fin 3, q (σ (i + 1)) (σ (i + 2))) =
    (∑ i : Fin 3, ∑ j : Fin 3, q (σ i) (σ j)) / 2 at h
  rw [h, cycle_sum_eq_half q hSym hDiag]
  congr 1
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, q (σ i) j :=
      Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (q (σ i))
    _ = _ := Equiv.sum_comp σ (fun i => ∑ j : Fin 3, q i j)

set_option backward.isDefEq.respectTransparency false in
private theorem trialSquare_mul (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (f : Space → ℝ) (hf : ContMDiff P IR 1 f) (a : ℝ)
    (ha : ContMDiff P IR 1 (fun p => a * f p)) :
    trialSquare (G := G) (A := A) (fun p => a * f p) ha =
      a ^ 2 • trialSquare f hf := by
  let u : Reference.H1 G A := trialSquare (fun p => a * f p) ha
  let v : Reference.H1 G A := trialSquare f hf
  apply Subtype.ext
  change Reference.value G A u = a ^ 2 • Reference.value G A v
  apply Lp.ext
  filter_upwards [trialSquare_ae (G := G) (A := A) (fun p => a * f p) ha,
    trialSquare_ae (G := G) (A := A) f hf, Lp.coeFn_smul (a ^ 2) (Reference.value G A v)]
    with p hu hv hScale
  change Reference.value G A u p = (a * f p) ^ 2 at hu
  change Reference.value G A v p = f p ^ 2 at hv
  rw [hu, hScale, Pi.smul_apply, smul_eq_mul, hv]
  ring

/-- Both slots of the native form scale by the square of the column scale. -/
theorem corrector_energy_mul (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (t : Fin 3 → Space → ℝ) (ht : ∀ i, ContMDiff P IR 1 (t i)) (a : ℝ)
    (ha : ∀ i, ContMDiff P IR 1 (fun p => a * t i p)) (i : Fin 3) :
    let u : Reference.H1 G A := trialCorrector t ht i
    let v : Reference.H1 G A := trialCorrector (fun i p => a * t i p) ha i
    Reference.energy G A v v = a ^ 4 * Reference.energy G A u u := by
  dsimp only
  have h : trialCorrector (G := G) (A := A) (fun i p => a * t i p) ha i =
      a ^ 2 • trialCorrector t ht i := by
    unfold trialCorrector
    rw [trialSquare_mul G A _ (ht (i + 1)) a (ha (i + 1)),
      trialSquare_mul G A _ (ht (i + 2)) a (ha (i + 2)), smul_sub]
  rw [h]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The unit-mass scale turns the raw corrector energy into the RU2 quotient. -/
theorem normalized_energy_bound (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (t : Fin 3 → Space → ℝ) (ht : ∀ i, ContMDiff P IR 1 (t i)) {a m I : ℝ}
    (ha : ∀ i, ContMDiff P IR 1 (fun p => a * t i p)) (i : Fin 3)
    (hScale : a ^ 2 * m ^ 2 = 1)
    (hRaw : let u : Reference.H1 G A := trialCorrector t ht i
      Reference.energy G A u u = I)
    (hBound : I / m ^ 4 < 2.7789) :
    let v : Reference.H1 G A := trialCorrector (fun i p => a * t i p) ha i
    Reference.energy G A v v < 2.7789 := by
  dsimp only
  rw [corrector_energy_mul G A t ht a ha i, hRaw]
  have h4 : a ^ 4 * m ^ 4 = 1 := by
    rw [show a ^ 4 * m ^ 4 = (a ^ 2 * m ^ 2) ^ 2 by ring, hScale, one_pow]
  have hm₄ : m ^ 4 ≠ 0 := right_ne_zero_of_mul_eq_one h4
  have hNorm : a ^ 4 * I = I / m ^ 4 := by
    apply (eq_div_iff hm₄).2
    rw [mul_right_comm, h4, one_mul]
  rwa [hNorm]

end Bolza.KYBall.KYNativeZRU2Algebra

#print axioms Bolza.KYBall.KYNativeZRU2Algebra.cycle_sum_eq_half
#print axioms Bolza.KYBall.KYNativeZRU2Algebra.cycle_sum_perm
#print axioms Bolza.KYBall.KYNativeZRU2Algebra.corrector_energy_mul
#print axioms Bolza.KYBall.KYNativeZRU2Algebra.normalized_energy_bound
