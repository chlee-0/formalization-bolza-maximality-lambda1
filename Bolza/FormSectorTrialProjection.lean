/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.FormTrialProjection

/-! Sector variant of the form-level trial projection.

`FormTrialProjection` asks for the gap `c M r r ≤ D r r` on EVERY `r` with
`M one r = 0` and `M (E i) r = 0`. The rotation sector gap lemma of the manuscript proves
the larger cutoff only on a sector: a
subspace `S` that contains the frame `E` and the trials. Here `S` is any
submodule of `V`, with these hypotheses:

- `hES : ∀ i, E i ∈ S` and, for the trials, `htS : ∀ i, trial i ∈ S`;
- the sector gap `hgap : ∀ r ∈ S, M one r = 0 → (∀ i, M (E i) r = 0) → c * M r r ≤ D r r`.

`proj M E v` is a combination of the `E i`, so `proj_mem` and `rem_mem` keep the
projection and the remainder in `S`. Then the gap applies to the remainder,
and `sector_projection_bounds` and `sector_trial_projection` give the same
bounds as `projection_bounds` and `trial_projection`, with the same constants
`ε = card·(U-L)` and `γ = c-U`. `sector_trial_projection_of_deficit` takes a
direct bound `ε` on the summed trial deficit instead. `full_gap_sector` shows that the old full gap
gives the sector gap for every `S`, so the new statements only weaken the
hypothesis. No surface, eigenspace, enclosure or gap is assumed true.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormSectorTrialProjection

open FormTrialProjection (proj rem)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : Type*} [Fintype n]
variable (D M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (E : n → V) (S : Submodule ℝ V)

/-- The projection is a combination of the frame, so it stays in the sector. -/
theorem proj_mem (hES : ∀ i, E i ∈ S) (v : V) : proj M E v ∈ S := by
  show ∑ j, M (E j) v • E j ∈ S
  exact S.sum_mem fun j _ => S.smul_mem _ (hES j)

/-- The remainder of a sector vector stays in the sector. -/
theorem rem_mem (hES : ∀ i, E i ∈ S) (v : V) (hv : v ∈ S) : rem M E v ∈ S := by
  show v - proj M E v ∈ S
  exact S.sub_mem hv (proj_mem M E S hES v)

/-- The full-H1 gap gives the sector gap for every sector. -/
theorem full_gap_sector (one : V) (c : ℝ)
    (hgap : ∀ r, M one r = 0 → (∀ i, M (E i) r = 0) → c * M r r ≤ D r r) :
    ∀ r ∈ S, M one r = 0 → (∀ i, M (E i) r = 0) → c * M r r ≤ D r r :=
  fun r _ => hgap r

/-- Gap transfer to one admissible sector vector. -/
theorem sector_projection_bounds [DecidableEq n] (hES : ∀ i, E i ∈ S)
    (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hDs : ∀ x y, D x y = D y x) (hMs : ∀ x y, M x y = M y x) (Λ c : ℝ)
    (hΛ : 0 ≤ Λ) (hc : Λ < c)
    (heig : ∀ i w, D (E i) w = Λ * M (E i) w)
    (one : V) (hone : ∀ i, M one (E i) = 0)
    (hgap : ∀ r ∈ S, M one r = 0 → (∀ i, M (E i) r = 0) → c * M r r ≤ D r r)
    (v : V) (hvS : v ∈ S) (hv : M one v = 0) :
    (c - Λ) * M (rem M E v) (rem M E v) ≤ D v v - Λ * M v v ∧
      D (rem M E v) (rem M E v) ≤
        (D v v - Λ * M v v) + Λ * ((D v v - Λ * M v v) / (c - Λ)) := by
  have hs := FormTrialProjection.deficit_split D M E hON hDs hMs Λ heig v
  have hg := hgap (rem M E v) (rem_mem M E S hES v hvS)
    (FormTrialProjection.one_rem M E one hone v hv)
    (fun i => FormTrialProjection.M_E_rem M E hON hMs i v)
  have hcl : 0 < c - Λ := by linarith
  have h1 : (c - Λ) * M (rem M E v) (rem M E v) ≤ D v v - Λ * M v v := by
    rw [hs]; nlinarith
  refine ⟨h1, ?_⟩
  have h2 : M (rem M E v) (rem M E v) ≤ (D v v - Λ * M v v) / (c - Λ) := by
    rw [le_div_iff₀ hcl]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hΛ
  linarith

/-- Summed sector trial projection with ε = card·(U-L) and γ = c-U. -/
theorem sector_trial_projection [DecidableEq n] (hES : ∀ i, E i ∈ S)
    (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hDs : ∀ x y, D x y = D y x) (hMs : ∀ x y, M x y = M y x)
    (hMpos : ∀ x, 0 ≤ M x x) (Λ c L U : ℝ)
    (hL : L ≤ Λ) (hU : Λ ≤ U) (hUc : U < c) (hΛ : 0 ≤ Λ)
    (heig : ∀ i w, D (E i) w = Λ * M (E i) w)
    (one : V) (hone : ∀ i, M one (E i) = 0)
    (hgap : ∀ r ∈ S, M one r = 0 → (∀ i, M (E i) r = 0) → c * M r r ≤ D r r)
    (trial : n → V) (htS : ∀ i, trial i ∈ S) (hunit : ∀ i, M (trial i) (trial i) = 1)
    (hmean : ∀ i, M one (trial i) = 0)
    (henergy : ∑ i, D (trial i) (trial i) ≤ Fintype.card n * U) :
    let ε := Fintype.card n * (U - L)
    let γ := c - U
    ∑ i, M (rem M E (trial i)) (rem M E (trial i)) ≤ ε / γ ∧
      ∑ i, D (rem M E (trial i)) (rem M E (trial i)) ≤ ε + U * (ε / γ) := by
  intro ε γ
  have hγ : 0 < γ := by simp only [γ]; linarith
  have hb := fun i => sector_projection_bounds D M E S hES hON hDs hMs Λ c hΛ (by linarith)
    heig one hone hgap (trial i) (htS i) (hmean i)
  have hsplit := fun i => FormTrialProjection.deficit_split D M E hON hDs hMs Λ heig (trial i)
  set m := ∑ i, M (rem M E (trial i)) (rem M E (trial i))
  have hdef : ∑ i, (D (trial i) (trial i) - Λ * M (trial i) (trial i)) ≤ ε := by
    simp only [hunit, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    simp only [ε]
    nlinarith
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => hMpos _
  have hcm : (c - Λ) * m ≤ ε := by
    calc (c - Λ) * m = ∑ i, (c - Λ) * M (rem M E (trial i)) (rem M E (trial i)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ i, (D (trial i) (trial i) - Λ * M (trial i) (trial i)) :=
          Finset.sum_le_sum fun i _ => (hb i).1
      _ ≤ ε := hdef
  have hγm : γ * m ≤ ε := by
    have : γ * m ≤ (c - Λ) * m := mul_le_mul_of_nonneg_right (by simp only [γ]; linarith) hm0
    linarith
  have hmb : m ≤ ε / γ := by rw [le_div_iff₀ hγ]; linarith
  refine ⟨hmb, ?_⟩
  have hDsum : ∑ i, D (rem M E (trial i)) (rem M E (trial i)) =
      ∑ i, (D (trial i) (trial i) - Λ * M (trial i) (trial i)) + Λ * m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsplit i]; ring
  have hεγ : 0 ≤ ε / γ := le_trans hm0 hmb
  have h1 : Λ * m ≤ U * (ε / γ) :=
    le_trans (mul_le_mul_of_nonneg_left hmb hΛ) (mul_le_mul_of_nonneg_right hU hεγ)
  rw [hDsum]
  linarith

/-- Summed sector trial projection from a direct bound `ε` on the summed trial
deficit `∑ (D tᵢ tᵢ - Λ M tᵢ tᵢ)`, with `γ = c-U`. The energy bound
`ε + U·(ε/γ)` equals `c·ε/γ`. The trials need not be unit vectors. -/
theorem sector_trial_projection_of_deficit [DecidableEq n] (hES : ∀ i, E i ∈ S)
    (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hDs : ∀ x y, D x y = D y x) (hMs : ∀ x y, M x y = M y x)
    (hMpos : ∀ x, 0 ≤ M x x) (Λ c U ε : ℝ)
    (hU : Λ ≤ U) (hUc : U < c) (hΛ : 0 ≤ Λ)
    (heig : ∀ i w, D (E i) w = Λ * M (E i) w)
    (one : V) (hone : ∀ i, M one (E i) = 0)
    (hgap : ∀ r ∈ S, M one r = 0 → (∀ i, M (E i) r = 0) → c * M r r ≤ D r r)
    (trial : n → V) (htS : ∀ i, trial i ∈ S) (hmean : ∀ i, M one (trial i) = 0)
    (hdef : ∑ i, (D (trial i) (trial i) - Λ * M (trial i) (trial i)) ≤ ε) :
    ∑ i, M (rem M E (trial i)) (rem M E (trial i)) ≤ ε / (c - U) ∧
      ∑ i, D (rem M E (trial i)) (rem M E (trial i)) ≤ ε + U * (ε / (c - U)) := by
  have hγ : 0 < c - U := by linarith
  have hb := fun i => sector_projection_bounds D M E S hES hON hDs hMs Λ c hΛ (by linarith)
    heig one hone hgap (trial i) (htS i) (hmean i)
  have hsplit := fun i => FormTrialProjection.deficit_split D M E hON hDs hMs Λ heig (trial i)
  set m := ∑ i, M (rem M E (trial i)) (rem M E (trial i))
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => hMpos _
  have hcm : (c - Λ) * m ≤ ε := by
    calc (c - Λ) * m = ∑ i, (c - Λ) * M (rem M E (trial i)) (rem M E (trial i)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ i, (D (trial i) (trial i) - Λ * M (trial i) (trial i)) :=
          Finset.sum_le_sum fun i _ => (hb i).1
      _ ≤ ε := hdef
  have hγm : (c - U) * m ≤ ε := by
    have : (c - U) * m ≤ (c - Λ) * m := mul_le_mul_of_nonneg_right (by linarith) hm0
    linarith
  have hmb : m ≤ ε / (c - U) := by rw [le_div_iff₀ hγ]; linarith
  refine ⟨hmb, ?_⟩
  have hDsum : ∑ i, D (rem M E (trial i)) (rem M E (trial i)) =
      ∑ i, (D (trial i) (trial i) - Λ * M (trial i) (trial i)) + Λ * m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsplit i]; ring
  have hεγ : 0 ≤ ε / (c - U) := le_trans hm0 hmb
  have h1 : Λ * m ≤ U * (ε / (c - U)) :=
    le_trans (mul_le_mul_of_nonneg_left hmb hΛ) (mul_le_mul_of_nonneg_right hU hεγ)
  rw [hDsum]
  linarith

end Bolza.FormSectorTrialProjection

#print axioms Bolza.FormSectorTrialProjection.proj_mem
#print axioms Bolza.FormSectorTrialProjection.rem_mem
#print axioms Bolza.FormSectorTrialProjection.full_gap_sector
#print axioms Bolza.FormSectorTrialProjection.sector_projection_bounds
#print axioms Bolza.FormSectorTrialProjection.sector_trial_projection
#print axioms Bolza.FormSectorTrialProjection.sector_trial_projection_of_deficit
