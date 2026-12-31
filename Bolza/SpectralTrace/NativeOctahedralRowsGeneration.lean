/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeOctahedralRowsSphere
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The six marks form one orbit and a quarter-turn generates four distinct
elements in the stabilizer of the mark at zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeOctahedralRowsGeneration

open Complex Topology TauCeti GeneratorTransport
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryQuotient (deckQuotient)
open BolzaTriangleGeometryIndex (reduceDeck)
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open NativeOctahedralRowsSphere

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

def orbitMark : Fin 2 ⊕ Fin 4 → OnePoint ℂ
  | .inl i => if i = 0 then ((0 : ℂ) : OnePoint ℂ) else OnePoint.infty
  | .inr j => ((I ^ j.val : ℂ) : OnePoint ℂ)

theorem equatorPowers_injective : Function.Injective (fun j : Fin 4 => I ^ j.val) := by
  intro i j h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | norm_num [pow_succ, I_mul_I, mul_re, mul_im] at hr <;>
        norm_num [pow_succ, I_mul_I, mul_re, mul_im] at hi

theorem orbitMark_injective : Function.Injective orbitMark := by
  intro i j h
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      first | rfl | simp [orbitMark, OnePoint.coe_ne_infty, OnePoint.infty_ne_coe] at h
  · fin_cases i
    · exact ((pow_ne_zero _ I_ne_zero) ((OnePoint.coe_eq_coe.mp h).symm)).elim
    · exact (OnePoint.infty_ne_coe _ h).elim
  · fin_cases j
    · exact (pow_ne_zero _ I_ne_zero (OnePoint.coe_eq_coe.mp h)).elim
    · exact (OnePoint.coe_ne_infty _ h).elim
  · exact congrArg Sum.inr (equatorPowers_injective (OnePoint.coe_eq_coe.mp h))

theorem quarter_pow_apply (q : deckQuotient)
    (hq : curveDeckAction B q = GlobalQuarter.homeomorph) (n : ℕ) (z : ℂ) :
    reducedSphereAction B (reduceDeck q ^ n) (z : OnePoint ℂ) =
      ((I ^ n * z : ℂ) : OnePoint ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Homeomorph.mul_apply, ih, reducedSphereAction_quarter B q hq,
      OnePoint.map_some, pow_succ', mul_assoc]

theorem cycleSphere_zero :
    NativeDeckLiftCoordinates.cycleSphere ((0 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  classical
  change (if (0 : ℂ) + I = 0 then OnePoint.infty
    else (((-(0 : ℂ) + I) / (0 + I) : ℂ) : OnePoint ℂ)) = _
  simp [I_ne_zero]

def orbitRepresentative (lift : Generator → deckQuotient) (q : deckQuotient) :
    Fin 2 ⊕ Fin 4 → TriangleGroup 2 3 4
  | .inl i => if i = 0 then 1 else reduceDeck (lift .reciprocal)
  | .inr j => reduceDeck q ^ j.val * reduceDeck (lift .cycle)

theorem orbitRepresentative_apply (lift : Generator → deckQuotient) (q : deckQuotient)
    (hlift : ∀ g, curveDeckAction B (lift g) = g.homeomorph)
    (hq : curveDeckAction B q = GlobalQuarter.homeomorph) (i : Fin 2 ⊕ Fin 4) :
    reducedSphereAction B (orbitRepresentative lift q i) ((0 : ℂ) : OnePoint ℂ) = orbitMark i := by
  rcases i with i | j
  · fin_cases i
    · simp [orbitRepresentative, orbitMark]
    · simpa [orbitRepresentative, orbitMark, generatorSphereMap, BranchProjection.inversion_coe]
        using reducedSphereAction_generator B .reciprocal (lift .reciprocal) (hlift .reciprocal)
          ((0 : ℂ) : OnePoint ℂ)
  · rw [orbitRepresentative, map_mul, Homeomorph.mul_apply,
      reducedSphereAction_generator B .cycle (lift .cycle) (hlift .cycle)]
    change reducedSphereAction B (reduceDeck q ^ j.val)
      (NativeDeckLiftCoordinates.cycleSphere ((0 : ℂ) : OnePoint ℂ)) = _
    rw [cycleSphere_zero, quarter_pow_apply B q hq]
    simp [orbitMark]

theorem orbitRepresentative_mem (lift : Generator → deckQuotient) (q : deckQuotient)
    (i : Fin 2 ⊕ Fin 4) :
    orbitRepresentative lift q i ∈ Subgroup.closure (reduceDeck '' insert q (Set.range lift)) := by
  let K := Subgroup.closure (reduceDeck '' insert q (Set.range lift))
  have hq : reduceDeck q ∈ K := Subgroup.subset_closure ⟨q, Set.mem_insert _ _, rfl⟩
  have hg (g : Generator) : reduceDeck (lift g) ∈ K :=
    Subgroup.subset_closure ⟨lift g, Set.mem_insert_of_mem _ ⟨g, rfl⟩, rfl⟩
  change orbitRepresentative lift q i ∈ K
  rcases i with i | j
  · change (if i = 0 then 1 else reduceDeck (lift .reciprocal)) ∈ K
    by_cases hi : i = 0
    · rw [if_pos hi]
      exact K.one_mem
    · rw [if_neg hi]
      exact hg .reciprocal
  · exact K.mul_mem (K.pow_mem hq _) (hg .cycle)

theorem orbitStabilizer_injective (lift : Generator → deckQuotient) (q : deckQuotient)
    (hlift : ∀ g, curveDeckAction B (lift g) = g.homeomorph)
    (hq : curveDeckAction B q = GlobalQuarter.homeomorph) :
    Function.Injective (fun p : (Fin 2 ⊕ Fin 4) × Fin 4 =>
      orbitRepresentative lift q p.1 * reduceDeck q ^ p.2.val) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  change orbitRepresentative lift q i * reduceDeck q ^ j.val =
    orbitRepresentative lift q k * reduceDeck q ^ l.val at h
  have h₀ := congrArg (fun a => reducedSphereAction B a ((0 : ℂ) : OnePoint ℂ)) h
  simp only [map_mul, Homeomorph.mul_apply, quarter_pow_apply B q hq, mul_zero,
    orbitRepresentative_apply B lift q hlift hq] at h₀
  have hik := orbitMark_injective h₀
  subst k
  have hp := mul_left_cancel h
  have h₁ := congrArg (fun a => reducedSphereAction B a ((1 : ℂ) : OnePoint ℂ)) hp
  simp only [quarter_pow_apply B q hq, mul_one, OnePoint.coe_eq_coe] at h₁
  exact congrArg (fun t => (i, t)) (equatorPowers_injective h₁)

/-- The supplied lifts generate the whole reduced octahedral group. -/
theorem himages (lift : Generator → deckQuotient) (q : deckQuotient)
    (hlift : ∀ g, curveDeckAction B (lift g) = g.homeomorph)
    (hq : curveDeckAction B q = GlobalQuarter.homeomorph) :
    Subgroup.closure (reduceDeck '' insert q (Set.range lift)) = ⊤ := by
  let K := Subgroup.closure (reduceDeck '' insert q (Set.range lift))
  have hcard := TriangleGroup.natCard_two_three_four
  letI : Finite (TriangleGroup 2 3 4) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have hqmem : reduceDeck q ∈ K := Subgroup.subset_closure ⟨q, Set.mem_insert _ _, rfl⟩
  let f : (Fin 2 ⊕ Fin 4) × Fin 4 → K := fun p =>
    ⟨orbitRepresentative lift q p.1 * reduceDeck q ^ p.2.val,
      K.mul_mem (orbitRepresentative_mem lift q p.1) (K.pow_mem hqmem _)⟩
  have hf : Function.Injective f := fun _ _ he =>
    orbitStabilizer_injective B lift q hlift hq (congrArg Subtype.val he)
  apply K.eq_top_of_le_card
  have hlo := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_prod, Nat.card_sum, hcard] using hlo

end Bolza.SpectralTrace.NativeOctahedralRowsGeneration
