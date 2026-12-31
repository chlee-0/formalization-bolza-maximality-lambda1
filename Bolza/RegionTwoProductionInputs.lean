/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.QuarticBudgetMonotone
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Exact upper bounds for the Λ₀ generation of the Region II budget.
The source is the `Lambda_0` entry of the inputs table, with one
correction: `Pphi` one unit up in the last digit and the exact record mass
endpoints μ₋ = 99999999946/10¹¹, μ₊ = 100000000054/10¹¹.

The error bounds `e` and `Z` use Λ₀ = `BolzaSpectralInput.lower` and the spectral cutoff.
The theorem `valid` checks the budget at `2483 / 10000`. The theorem
`trial_mass_certified` derives the normalization bounds from `μ₋ ≤ m ≤ μ₊`.
Applying the budget requires a spectral lower bound and the actual trial mass enclosure. -/

@[expose] public section
noncomputable section

namespace Bolza.RegionTwoProductionInputs

open QuarticBudgetMonotone

/-- The production budget uses the upper endpoints of the pinned input table. -/
def productionInputs : Inputs where
  S := 546619421535679 / 10 ^ 15
  Lam := 3838892128129742 / 10 ^ 15
  Du := 4466474292121783 / 10 ^ 15
  Mu := 534773591857325 / 10 ^ 15
  Uu := 1883349960294053 / 10 ^ 15
  Rphi := 11516676384389006 / 10 ^ 15
  Pphi := 357725110110887 / 10 ^ 15
  Z := 10254213900001 / 10 ^ 15
  e := 4446242250001 / 10 ^ 15
  g0 := 31862756080203 / 10 ^ 15
  rchi := 2499901368517 / 10 ^ 15
  Cchi := 125357470200987 / 10 ^ 15
  dpsi := 361584141643 / 10 ^ 15
  ell0 := 491692920478166 / 10 ^ 15
  P0 := 357725109917715 / 10 ^ 15
  dm := 540001 / 10 ^ 15
  P4 := 69538019 / 10 ^ 8

theorem valid : productionInputs.Valid (2483 / 10000) := by
  norm_num [Inputs.Valid, productionInputs] <;> linarith only [Real.pi_gt_d20]

local notation "massLo" => (99999999946 / 10 ^ 11 : ℝ)
local notation "massHi" => (100000000054 / 10 ^ 11 : ℝ)

/-- Both record mass endpoints meet the budget: the reciprocal lower endpoint and the upper
endpoint are within `dm`, the normalized trial amplitude stays below `Pphi`, and the lower
endpoint is at least both thresholds of `trial_mass_enclosure`. -/
theorem trial_mass_arithmetic :
    0 < massLo ∧ 1 / massLo - 1 ≤ productionInputs.dm ∧ massHi - 1 ≤ productionInputs.dm ∧
    productionInputs.P0 / massLo ≤ productionInputs.Pphi ∧
    1 / (1 + productionInputs.dm) ≤ massLo ∧
    productionInputs.P0 / productionInputs.Pphi ≤ massLo := by
  norm_num [productionInputs]

/-- The normalization field follows if the actual mass meets both lower
thresholds of the production budget and the pinned upper endpoint. -/
theorem trial_mass_enclosure (m : ℝ)
    (hLower : max (1 / (1 + productionInputs.dm))
      (productionInputs.P0 / productionInputs.Pphi) ≤ m)
    (hUpper : m ≤ massHi) :
    ∃ μminus μplus : ℝ, 0 < μminus ∧ μminus ≤ m ∧ m ≤ μplus ∧
      1 / μminus - 1 ≤ productionInputs.dm ∧ μplus - 1 ≤ productionInputs.dm ∧
      productionInputs.P0 / μminus ≤ productionInputs.Pphi := by
  have hInv : 1 / (1 + productionInputs.dm) ≤ m := (le_max_left _ _).trans hLower
  have hTrial : productionInputs.P0 / productionInputs.Pphi ≤ m :=
    (le_max_right _ _).trans hLower
  have hm : 0 < m := lt_of_lt_of_le (by norm_num [productionInputs]) hInv
  have hd : 0 < 1 + productionInputs.dm := by norm_num [productionInputs]
  have hp : 0 < productionInputs.Pphi := by norm_num [productionInputs]
  refine ⟨m, massHi, hm, le_rfl, hUpper, ?_, trial_mass_arithmetic.2.2.1, ?_⟩
  · have hmul := (div_le_iff₀ hd).mp hInv
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hm).mpr
    simpa only [add_comm productionInputs.dm 1, mul_comm] using hmul
  · exact (div_le_iff₀ hm).mpr (by
      simpa only [mul_comm] using (div_le_iff₀ hp).mp hTrial)

/-- The certified record enclosure `μ₋ ≤ m ≤ μ₊` alone supplies the normalization field. -/
theorem trial_mass_certified (m : ℝ) (hLo : massLo ≤ m) (hHi : m ≤ massHi) :
    ∃ μminus μplus : ℝ, 0 < μminus ∧ μminus ≤ m ∧ m ≤ μplus ∧
      1 / μminus - 1 ≤ productionInputs.dm ∧ μplus - 1 ≤ productionInputs.dm ∧
      productionInputs.P0 / μminus ≤ productionInputs.Pphi := by
  obtain ⟨h0, hInv, hHiDm, hP, -, -⟩ := trial_mass_arithmetic
  exact ⟨massLo, massHi, h0, hLo, hHi, hInv, hHiDm, hP⟩

end Bolza.RegionTwoProductionInputs

#print axioms Bolza.RegionTwoProductionInputs.productionInputs
#print axioms Bolza.RegionTwoProductionInputs.valid
#print axioms Bolza.RegionTwoProductionInputs.trial_mass_arithmetic
#print axioms Bolza.RegionTwoProductionInputs.trial_mass_enclosure
#print axioms Bolza.RegionTwoProductionInputs.trial_mass_certified
