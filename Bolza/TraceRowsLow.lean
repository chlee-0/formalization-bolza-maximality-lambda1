/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.FormEnergyRows
public import Bolza.FormRow3
public import Bolza.FormRow9
public import Bolza.FormRows78
public import Bolza.FormRows1112

/-! Rows 1–12 of the Region II quartic budget, in the form of the `h4` premise
of `TraceSourceForm.trace_source_form`. Row 1 is the input bound on the six raw
terms. Rows 7–9 account for the barrier replacement and the trial normalization.
The remaining rows apply to the same forms and frame columns as the conclusion. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.TraceRowsLow
open MeasureTheory QuarticBudgetMonotone

/-- The rows 1–12 bound for the quartic remainder. `φ0` is the raw trial frame,
`φh` the mass-normalized trial frame and `φ` the aligned true frame. The two
barrier forms represent the weights `ψbar` and `m * ψbar`. -/
theorem quartic_remainder_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D0 M : LinearMap.BilinForm ℝ V)
    (I : Inputs) (t lam : ℝ) (ht : 0 < t) (hS : 0 < I.S) (hk1 : I.S * t < 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (hDu : 0 ≤ I.Du) (hMu : 0 ≤ I.Mu)
    (Qb Qc Rl Rr Mm Mψ Mmψ Mψbar Mmψbar : LinearMap.BilinForm ℝ V)
    (φ φh u φ0 r : Fin 3 → V)
    (hD0 : ∀ f, 0 ≤ D0 f f) (hD0symm : ∀ f g, D0 f g = D0 g f)
    (hM : ∀ f, 0 ≤ M f f) (horth : ∀ i, D0 (φ i) (u i) = 0)
    (hφ : ∑ i, D0 (φ i) (φ i) ≤ 3 * I.Lam)
    (hu : ∑ i, D0 (u i) (u i) ≤ I.Du * t ^ 2)
    (ha : Real.sqrt (∑ i, D0 (φ i - φh i) (φ i - φh i)) ≤ I.dPhi)
    (hQc : ∀ f g, |Qc f g| ≤ 2 * (I.S * t) ^ 3 *
      (Real.sqrt (D0 f f) * Real.sqrt (D0 g g)))
    (hRl : ∀ f g, |Rl f g| ≤ 2 * (I.S * t) ^ 4 *
      (Real.sqrt (D0 f f) * Real.sqrt (D0 g g)))
    (hRr : ∀ f, |Rr f f| ≤ 2 * (I.S * t) ^ 5 / (1 - I.S * t) * D0 f f)
    (hZ : 0 ≤ I.Z) (he : 0 ≤ I.e) (he1 : I.e ^ 2 < 1)
    (hDφh : ∑ i, D0 (φh i) (φh i) ≤ I.Rphi) (hMφh : ∑ i, M (φh i) (φh i) ≤ 3)
    (hDp : ∑ i, D0 (φh i - r i) (φh i - r i) ≤ I.Rphi)
    (hMp : ∑ i, M (φh i - r i) (φh i - r i) ≤ 3)
    (hDr : ∑ i, D0 (r i) (r i) ≤ I.Z ^ 2) (hMr : ∑ i, M (r i) (r i) ≤ I.e ^ 2)
    (halign : ∀ i, φ i =
      (Real.sqrt (1 - (∑ j, M (r j) (r j)) / 3))⁻¹ • (φh i - r i))
    (mφ : ℝ) (hmφ : 0 < mφ) (hnormalize : ∀ i, φh i = (1 / Real.sqrt mφ) • φ0 i)
    (hδ : |1 / mφ - 1| ≤ I.dm) (hδsqrt : |1 / Real.sqrt mφ - 1| ≤ I.dm)
    (hP0 : 0 ≤ I.P0)
    (hEraw : ∑ i, D0 (φ0 i) (φ0 i) ≤ (1 + I.dm) * I.Rphi)
    (hQraw : |(∑ i, Rl (φ0 i) (φ0 i)) + 2 * lam * ∑ i, Mmψbar (φ0 i) (φ0 i)| ≤
      t ^ 4 * (2 * I.S ^ 4 * (∑ i, D0 (φ0 i) (φ0 i)) +
        6 * I.Lam * (I.S ^ 2 / 2 + I.dpsi) * I.P0))
    (value : V → X → ℝ) (m psi ψbar : X → ℝ) (hd : 0 ≤ I.dpsi) (hPφ : 0 ≤ I.Pphi)
    (hm : ∀ᵐ x ∂μ, 0 ≤ m x ∧ m x ≤ I.S ^ 2 * t ^ 2)
    (hmi : Integrable m μ) (hmint : ∫ x, m x ∂μ = t ^ 2)
    (hpsi : ∀ᵐ x ∂μ, 0 ≤ psi x ∧ psi x ≤ I.S ^ 2 * t ^ 2 / 2)
    (hbarrier : ∀ᵐ x ∂μ, |psi x - ψbar x| ≤ I.dpsi * t ^ 2)
    (hu2 : ∀ i, Integrable (fun x => value (u i) x ^ 2) μ)
    (hφh2 : ∀ i, Integrable (fun x => value (φh i) x ^ 2) μ)
    (hφhSup : ∀ i, ∀ᵐ x ∂μ, value (φh i) x ^ 2 ≤ I.Pphi)
    (huMass : ∑ i, ∫ x, value (u i) x ^ 2 ∂μ ≤ I.Mu * t ^ 2)
    (hφhMass : ∑ i, ∫ x, value (φh i) x ^ 2 ∂μ ≤ 3)
    (hbarrierU : ∑ i, (Mψ (u i) (u i) - Mψbar (u i) (u i)) =
      ∑ i, ∫ x, value (u i) x ^ 2 * (psi x - ψbar x) ∂μ)
    (hbarrierTrial : ∑ i, (Mmψ (φh i) (φh i) - Mmψbar (φh i) (φh i)) =
      ∑ i, ∫ x, m x * value (φh i) x ^ 2 * (psi x - ψbar x) ∂μ)
    (hMmψCross : ∑ i, Mmψ (φh i) (u i) =
      ∫ x, m x * (∑ i, value (φh i) x * value (u i) x) * psi x ∂μ)
    (hMmψU : ∑ i, Mmψ (u i) (u i) =
      ∑ i, ∫ x, m x * value (u i) x ^ 2 * psi x ∂μ)
    (h1 : (∑ i, (Qb (u i) (u i) + 2 * Qc (φ0 i) (u i) + Rl (φ0 i) (φ0 i))) +
        lam * (∑ i, (Mm (u i) (u i) - 2 * Mψbar (u i) (u i))) +
        2 * lam * (∑ i, Mmψbar (φ0 i) (φ0 i)) ≤ t ^ 4 * I.P4) :
    ((∑ i, (Qb (u i) (u i) + 2 * Qc (φh i) (u i) + Rl (φh i) (φh i))) +
          2 * (∑ i, Qc (φ i - φh i) (u i)) +
          (∑ i, (Rl (φ i) (φ i) - Rl (φh i) (φh i))) +
          2 * (∑ i, Rl (φ i) (u i)) +
          (∑ i, Rl (u i) (u i)) +
          (∑ i, Rr (φ i + u i) (φ i + u i)) +
          (∑ i, Qc (u i) (u i))) +
        lam * (∑ i, (Mm (u i) (u i) - 2 * Mψ (u i) (u i))) +
        (2 * lam * (∑ i, Mmψ (φh i) (φh i)) + 4 * lam * (∑ i, Mmψ (φh i) (u i)) +
          2 * lam * (∑ i, Mmψ (u i) (u i))) ≤
      t ^ 4 * (I.q 0 t + I.q 1 t + I.q 2 t + I.q 3 t + I.q 4 t + I.q 5 t + I.q 6 t + I.q 7 t +
        I.q 8 t + I.q 9 t + I.q 10 t + I.q 11 t) := by
  have hLam : 0 ≤ I.Lam := hlam0.trans hlam
  have hRp : 0 ≤ I.Rphi := (Finset.sum_nonneg fun i _ => hD0 (φh i)).trans hDφh
  have hq0 : I.q 0 t = I.P4 := rfl
  have row2 := (le_abs_self _).trans
    (FormEnergyRows.row2_source D0 I t ht hS hDu hD0 (fun f g => Qc f g) hQc
      (fun i => φ i - φh i) u ha hu)
  have row3 := FormRow3.row3_source D0 M Rl I t ht hS hZ he he1 hD0 hM hRl
    φh r hDφh hMφh hDp hMp hDr hMr
  simp only [← halign] at row3
  have row3le := (le_abs_self _).trans row3
  have row4 := (le_abs_self _).trans
    (FormEnergyRows.row4_source D0 I t ht hS hDu hLam hD0 (fun f g => Rl f g) hRl φ u hφ hu)
  have row5 := (le_abs_self _).trans
    (FormEnergyRows.row5_source D0 I t ht hS hD0 (fun f g => Rl f g) hRl u hu)
  have row6 := (le_abs_self _).trans
    (FormEnergyRows.row6_source D0 I t ht hS hk1 hD0symm (fun f => Rr f f) hRr φ u horth hφ hu)
  have row7 := FormRows78.row7_source μ I t lam hlam0 hlam hd hMu
    (fun i => value (u i)) (fun x => psi x - ψbar x) hbarrier hu2 huMass
  rw [← hbarrierU] at row7
  have row7le := (neg_le_abs _).trans row7
  have hm0 : ∀ᵐ x ∂μ, 0 ≤ m x := hm.mono fun _ hx => hx.1
  have row8 := FormRows78.row8_source μ I t lam hlam0 hlam hd hPφ
    (fun i => value (φh i)) m (fun x => psi x - ψbar x) hbarrier hm0 hmi hmint hφhSup
  rw [← hbarrierTrial] at row8
  have row8le := (le_abs_self _).trans row8

  let L := 2 * ∑ i, Qc (φ0 i) (u i)
  let Q := (∑ i, Rl (φ0 i) (φ0 i)) + 2 * lam * ∑ i, Mmψbar (φ0 i) (φ0 i)
  have huSqrt : Real.sqrt (∑ i, D0 (u i) (u i)) ≤ Real.sqrt I.Du * t := by
    rw [← FormEnergyRows.sqrt_mul_sq hDu ht.le]
    exact Real.sqrt_le_sqrt hu
  have hc : 0 ≤ 2 * (I.S * t) ^ 3 := by positivity
  have hL := FormEnergyRows.sum_form_le D0 (fun f g => Qc f g) hc hD0 hQc φ0 u
  have hLraw : |L| ≤
      t ^ 4 * (4 * I.S ^ 3 * Real.sqrt (∑ i, D0 (φ0 i) (φ0 i)) * Real.sqrt I.Du) := by
    dsimp only [L]
    rw [abs_mul, abs_two]
    calc
      _ ≤ 2 * (2 * (I.S * t) ^ 3 *
          (Real.sqrt (∑ i, D0 (φ0 i) (φ0 i)) * (Real.sqrt I.Du * t))) := by
        refine mul_le_mul_of_nonneg_left (hL.trans ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left huSqrt (Real.sqrt_nonneg _)) hc
      _ = _ := by ring
  have hscaleSq : (1 / Real.sqrt mφ) * (1 / Real.sqrt mφ) = 1 / mφ := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hmφ.le]
  have hscaleL : 2 * (∑ i, Qc (φh i) (u i)) = (1 / Real.sqrt mφ) * L := by
    simp only [L, hnormalize, map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  have hscaleQ : (∑ i, Rl (φh i) (φh i)) + 2 * lam * (∑ i, Mmψbar (φh i) (φh i)) =
      (1 / mφ) * Q := by
    simp only [Q, hnormalize, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
      hscaleSq, ← Finset.mul_sum]
    ring
  have row9 := (le_abs_self _).trans
    (FormRow9.row9_source I t mφ L Q (∑ i, D0 (φ0 i) (φ0 i)) hmφ hS.le hDu hLam hd hP0 hRp
      hδ hδsqrt (Finset.sum_nonneg fun i _ => hD0 (φ0 i)) hEraw hLraw hQraw)
  rw [← hscaleL, ← hscaleQ] at row9
  dsimp only [L, Q] at row9

  have row10 := (le_abs_self _).trans
    (FormEnergyRows.row10_source D0 I t ht hS hD0 (fun f g => Qc f g) hQc u hu)
  have row11 := FormRows1112.row11_source μ I t lam ht.le hlam0 hlam hMu
    (fun i => value (φh i)) (fun i => value (u i)) m psi hm hpsi hφh2 hu2 hφhMass huMass
  rw [← hMmψCross] at row11
  have row11le := (le_abs_self _).trans row11
  have row12 := FormRows1112.row12_source μ I t lam hlam0 hlam hMu
    (fun i => value (u i)) m psi hm hpsi hu2 huMass
  rw [← hMmψU] at row12
  have row12le := (le_abs_self _).trans row12

  rw [hq0]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1 ⊢
  simp only [Finset.sum_sub_distrib] at row7le row8le
  linarith only [h1, row2, row3le, row4, row5, row6, row7le, row8le, row9, row10, row11le, row12le]

end Bolza.TraceRowsLow

run_cmd do
  let n := ``Bolza.TraceRowsLow.quartic_remainder_le
  let info ← Lean.getConstInfo n
  if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
  if let some value := info.value? then
    if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TraceRowsLow.quartic_remainder_le
