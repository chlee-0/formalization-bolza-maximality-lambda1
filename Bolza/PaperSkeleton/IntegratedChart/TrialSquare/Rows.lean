/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Base
import Mathlib.Tactic.Ring

/-! Same-parity contractions for the stored symmetric lower triangles. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Rows

open TrialRows (Piece Plane Jet basisJet quadraticEntry meanEntry)
open KYFiniteReplay.Analytic (Basis Lower lowerEntry)
open LengthMap.Program (om Jl C11 C12 C22)
open Base

private def pair (l : Fin 3 → ℝ) (s : Piece) (x : Plane) (a b : Jet) : ℝ :=
  2 * om s x * (kinetic l s x a b - threshold * Jl l s x * a.1 * b.1)

private theorem pair_comm (l : Fin 3 → ℝ) (s : Piece) (x : Plane) (a b : Jet) :
    pair l s x a b = pair l s x b a := by
  unfold pair kinetic
  ring

private theorem even_pair (l : Fin 3 → ℝ) (s : Piece) (x : Plane) (i j : Fin 5) :
    quadraticEntry l (.inl (lowerEntry i j)) s x =
      pair l s x (basisJet s x (.inl i)) (basisJet s x (.inl j)) := by
  rcases le_total i j with h | h
  · simp only [lowerEntry, max_eq_right h, min_eq_left h]
    calc
      _ = pair l s x (basisJet s x (.inl j)) (basisJet s x (.inl i)) := rfl
      _ = _ := pair_comm l s x (basisJet s x (.inl j)) (basisJet s x (.inl i))
  · simp only [lowerEntry, max_eq_left h, min_eq_right h] <;> rfl

private theorem odd_pair (l : Fin 3 → ℝ) (s : Piece) (x : Plane) (i j : Fin 3) :
    quadraticEntry l (.inr (lowerEntry i j)) s x =
      pair l s x (basisJet s x (.inr i)) (basisJet s x (.inr j)) := by
  rcases le_total i j with h | h
  · simp only [lowerEntry, max_eq_right h, min_eq_left h]
    calc
      _ = pair l s x (basisJet s x (.inr j)) (basisJet s x (.inr i)) := rfl
      _ = _ := pair_comm l s x (basisJet s x (.inr j)) (basisJet s x (.inr i))
  · simp only [lowerEntry, max_eq_left h, min_eq_right h] <;> rfl

private theorem mul_column_product {n : ℕ} (y f g : Fin n → ℝ) (k : ℝ) :
    k * (∑ i, y i * f i) * (∑ j, y j * g j) =
      ∑ i, ∑ j, y i * (k * f i * g j) * y j := by
  calc
    _ = ∑ i, (k * (y i * f i)) * (∑ j, y j * g j) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

private theorem block_pair {n : ℕ} (b : Fin n → Basis) (y : Fin n → ℝ)
    (l : Fin 3 → ℝ) (s : Piece) (x : Plane) :
    pair l s x (blockJet b y s x) (blockJet b y s x) =
      ∑ i, ∑ j, y i * pair l s x (basisJet s x (b i)) (basisJet s x (b j)) * y j := by
  let a := blockJet b y s x
  have h : pair l s x a a =
      (2 * om s x) *
        (C11 l s x * a.2.1 * a.2.1 +
          (C12 l s x * a.2.1 * a.2.2 + C12 l s x * a.2.2 * a.2.1) +
          C22 l s x * a.2.2 * a.2.2 - (threshold * Jl l s x) * a.1 * a.1) := by
    unfold pair kinetic
    ring
  rw [h]
  dsimp only [a, blockJet]
  simp only [mul_column_product]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    unfold pair kinetic
    ring

private theorem unshifted_pair (l : Fin 3 → ℝ) (s : Piece) (x : Plane) (a : Jet) :
    shiftedDensity l s x 2 a 0 = pair l s x a a := by
  unfold shiftedDensity pair
  ring

theorem even_density (l : Fin 3 → ℝ) (s : Piece) (x : Plane) (y : Fin 5 → ℝ) (c : ℝ) :
    evenShift l y c s x =
      quadratic (fun e => quadraticEntry l (.inl e) s x) y +
        (2 * threshold * c) * mean (fun i => meanEntry l i s x) y -
          (threshold * c ^ 2) * (2 * areaDensity l s x) := by
  have hQ : evenShift l y 0 s x = quadratic (fun e => quadraticEntry l (.inl e) s x) y := by
    unfold evenShift quadratic
    rw [unshifted_pair, block_pair]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun p : ℝ => y i * p * y j) (even_pair l s x i j).symm
  have hM : mean (fun i => meanEntry l i s x) y =
      (2 * om s x * Jl l s x) * (blockJet Sum.inl y s x).1 := by
    unfold mean blockJet
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold meanEntry; ring
  rw [← hQ, hM]
  unfold evenShift shiftedDensity areaDensity
  ring

theorem odd_density (l : Fin 3 → ℝ) (s : Piece) (x : Plane) (y : Fin 3 → ℝ) :
    oddUnshifted l y s x = quadratic (fun e => quadraticEntry l (.inr e) s x) y := by
  unfold oddUnshifted quadratic
  rw [unshifted_pair, block_pair]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (fun p : ℝ => y i * p * y j) (odd_pair l s x i j).symm

end Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Rows
