/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EnergyIntegrability
import Bolza.KYBall.EnergyWeights

noncomputable section

namespace Bolza.KYBall.EnergyReduction

open MeasureTheory EnergyIntegral EnergyIntegrability
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {vol : Measure Ω}

theorem substitution_weighted (W : Weight) (ν : Ω → ℂ) (X Y : Fin 3 → Ω → ℂ)
    (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hν : AEStronglyMeasurable ν vol) (hk : ∀ᵐ p ∂vol, ‖ν p‖ ≤ k)
    (hX : ∀ i, MemLp (X i) 2 vol) (hY : ∀ i, MemLp (Y i) 2 vol) :
    let Z := fun i p => Y i p + act (ν p) (X i p)
    pairing vol W (fun p => deform (ν p)) (X + Y) (X + Y) =
      pairing vol W (fun _ => base) X X + 2 * pairing vol W (fun p => lin (ν p)) X X +
      pairing vol W (fun _ => base) X Y + pairing vol W (fun _ => base) Y X -
      pairing vol W (fun _ => base) Y Y + 2 * pairing vol W (fun p => inv (ν p)) Z Z := by
  let Z := fun i p => Y i p + act (ν p) (X i p)
  have entry (i j : Fin 3) :
      (∫ p, deform (ν p) (X i p + Y i p) (X j p + Y j p) ∂vol) =
        (∫ p, base (X i p) (X j p) ∂vol) + 2 * (∫ p, lin (ν p) (X i p) (X j p) ∂vol) +
        (∫ p, base (X i p) (Y j p) ∂vol) + (∫ p, base (Y i p) (X j p) ∂vol) -
        (∫ p, base (Y i p) (Y j p) ∂vol) + 2 * (∫ p, inv (ν p) (Z i p) (Z j p) ∂vol) :=
    integral_substitution (hk.mono fun p hp => hp.trans_lt hk1)
      (base_integrable (hX i) (hX j)) (lin_integrable hν hk (hX i) (hX j))
      (base_integrable (hX i) (hY j)) (base_integrable (hY i) (hX j))
      (base_integrable (hY i) (hY j))
      (inverse_integrable hν hk0 hk1 hk
        (corrected_memLp hν hk (hX i) (hY i)) (corrected_memLp hν hk (hX j) (hY j)))
  change pairing vol W (fun p => deform (ν p)) (X + Y) (X + Y) = _
  simp only [pairing, Pi.add_apply, entry, Fin.sum_univ_three]
  ring

theorem corrected_weighted (W : Weight) (ν : Ω → ℂ) (X Y : Fin 3 → Ω → ℂ)
    (k : ℝ) (hk0 : 0 ≤ k)
    (hν : AEStronglyMeasurable ν vol) (hk : ∀ᵐ p ∂vol, ‖ν p‖ ≤ k)
    (hX : ∀ i, MemLp (X i) 2 vol) (hY : ∀ i, MemLp (Y i) 2 vol) :
    let Z := fun i p => Y i p + act (ν p) (X i p)
    pairing vol W (fun _ => base) Z Z =
      pairing vol W (fun _ => base) Y Y +
      pairing vol W (fun p => lin (ν p)) X Y +
      pairing vol W (fun p => lin (ν p)) Y X +
      pairing vol W (fun p a b => ‖ν p‖ ^ 2 * base a b) X X := by
  have entry (i j : Fin 3) :
      (∫ p, base (Y i p + act (ν p) (X i p)) (Y j p + act (ν p) (X j p)) ∂vol) =
        (∫ p, base (Y i p) (Y j p) ∂vol) +
        (∫ p, lin (ν p) (X i p) (Y j p) ∂vol) +
        (∫ p, lin (ν p) (Y i p) (X j p) ∂vol) +
        (∫ p, ‖ν p‖ ^ 2 * base (X i p) (X j p) ∂vol) := by
    have h1 := base_integrable (hY i) (hY j)
    have h2 := lin_integrable hν hk (hX i) (hY j)
    have h3 := lin_integrable hν hk (hY i) (hX j)
    have h4 := square_integrable hν hk0 hk (hX i) (hX j)
    refine (integral_congr_ae (ae_of_all _ fun p =>
      corrected_pair (ν p) (X i p) (X j p) (Y i p) (Y j p))).trans ?_
    have h12 : Integrable (fun p => base (Y i p) (Y j p) + lin (ν p) (X i p) (Y j p)) vol :=
      h1.add h2
    have h123 : Integrable (fun p => base (Y i p) (Y j p) + lin (ν p) (X i p) (Y j p) +
        lin (ν p) (Y i p) (X j p)) vol := h12.add h3
    rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
  dsimp only
  simp only [pairing, entry, Fin.sum_univ_three]
  ring

private theorem pairing_add (W : Weight) (B C : Ω → ℂ → ℂ → ℝ) (Z : Fin 3 → Ω → ℂ)
    (hB : ∀ i j, Integrable (fun p => B p (Z i p) (Z j p)) vol)
    (hC : ∀ i j, Integrable (fun p => C p (Z i p) (Z j p)) vol) :
    pairing vol W (fun p a b => B p a b + C p a b) Z Z =
      pairing vol W B Z Z + pairing vol W C Z Z := by
  simp only [pairing, integral_add (hB _ _) (hC _ _), mul_add, Finset.sum_add_distrib]

theorem inverse_weighted (W : Weight) (hW : W.PosSemidef)
    (ν : Ω → ℂ) (Z : Fin 3 → Ω → ℂ) (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hν : AEStronglyMeasurable ν vol) (hk : ∀ᵐ p ∂vol, ‖ν p‖ ≤ k)
    (hZ : ∀ i, MemLp (Z i) 2 vol) :
    (1 - k ^ 2) * pairing vol W (fun p => inv (ν p)) Z Z ≤
      pairing vol W (fun _ => base) Z Z + pairing vol W (fun p => lin (ν p)) Z Z := by
  have hb (i j : Fin 3) := base_integrable (hZ i) (hZ j)
  have hl (i j : Fin 3) := lin_integrable hν hk (hZ i) (hZ j)
  have hi (i j : Fin 3) := inverse_integrable hν hk0 hk1 hk (hZ i) (hZ j)
  have hp (i j : Fin 3) :
      Integrable (fun p => base (Z i p) (Z j p) + lin (ν p) (Z i p) (Z j p)) vol :=
    (hb i j).add (hl i j)
  rw [← pairing_add W _ _ Z hb hl]
  rw [pairing_integral vol W _ Z Z hi, pairing_integral vol W _ Z Z hp, ← integral_const_mul]
  apply integral_mono_ae
  · exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _
      fun j _ => (hi i j).const_mul (W i j)).const_mul _
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _
      fun j _ => (hp i j).const_mul (W i j)
  · filter_upwards [hk] with p hp
    exact EnergyWeights.inverse_comparison (ν p) k hp hk1 W hW (fun i => Z i p)

theorem unweight_cubic (e : Fin 3 → ℝ) (ν : Ω → ℂ) (Z : Fin 3 → Ω → ℂ) (k : ℝ)
    (hν : AEStronglyMeasurable ν vol) (hk : ∀ᵐ p ∂vol, ‖ν p‖ ≤ k)
    (hZ : ∀ i, MemLp (Z i) 2 vol) :
    pairing vol (Weights.W e) (fun p => lin (ν p)) Z Z ≤
      pairing vol 1 (fun p => lin (ν p)) Z Z +
        k * Weights.length e * pairing vol 1 (fun _ => base) Z Z := by
  have hl (i j : Fin 3) := lin_integrable hν hk (hZ i) (hZ j)
  have hb (i j : Fin 3) := base_integrable (hZ i) (hZ j)
  have hadd : pairing vol (Weights.W e) (fun p => lin (ν p)) Z Z =
      pairing vol 1 (fun p => lin (ν p)) Z Z +
        pairing vol (Weights.U e) (fun p => lin (ν p)) Z Z := by
    simp only [pairing, Weights.W, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hadd]
  apply add_le_add_right
  rw [pairing_integral vol _ _ Z Z hl, pairing_integral vol _ _ Z Z hb, ← integral_const_mul]
  apply integral_mono_ae
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _
      fun j _ => (hl i j).const_mul (Weights.U e i j)
  · exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _
      fun j _ => (hb i j).const_mul ((1 : Weight) i j)).const_mul _
  · filter_upwards [hk] with p hp
    exact EnergyWeights.weight_removal (ν p) k hp e (fun i => Z i p)

end Bolza.KYBall.EnergyReduction
