/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.TraceProjectionInputs
public import Bolza.TraceCubicRealize
public import Bolza.TraceRowsLow

/-! Region II trace on one projected frame in WP-normalized coordinates.
The same direction supplies the perturbation forms, correctors, and barrier.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TraceSourceAssembled
open MeasureTheory QuarticBudgetMonotone TraceQuadSlot TraceCubicSlot TraceCubicRealize
open scoped BigOperators

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
/-- The source-form trace bound with the quadratic, cubic, frame error, and
quartic remainder premises supplied on one frame. The direction maps use
WP-normalized coordinates, so the quadratic slot has `2 * W = 1`. -/
theorem trace_source_form_assembled {V Ev Ef Dir : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Ev] [Module ℝ Ev]
    [AddCommGroup Ef] [Module ℝ Ef] [AddCommGroup Dir] [Module ℝ Dir]
    {Space : Type*} [MeasurableSpace Space] (μ : Measure Space)
    (B : LinearMap.BilinForm ℝ Ev)
    (D0 P M Mm Mψ Mg Mmψ Mψbar Mmψbar Qb Rl Rr : LinearMap.BilinForm ℝ V)
    (I : Inputs) (t lam : ℝ) (ht : 0 < t) (hS : 0 < I.S) (hk1 : I.S * t < 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (hMu : 0 ≤ I.Mu) (hDu : 0 ≤ I.Du)
    (basis trial φ0 : Fin 3 → V) (one : V)
    (ν : K →ₗ[ℝ] Dir) (χ : Fin 3 → Fin 3 → V) (xh yh : Fin 3 → ℝ)
    (hunit : TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1)
    (Q2 M2 : Fin 3 → Dir →ₗ[ℝ] Dir →ₗ[ℝ] ℝ)
    (Q₃ : Dir →ₗ[ℝ] Dir →ₗ[ℝ] Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V)
    (Q₁V : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V)
    (Q₁E : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ Ev)
    (Pψ : K →ₗ[ℝ] K →ₗ[ℝ] Ev) (χt : Ev)
    (value : V → Space → ℝ) (valueE : Ev → Space → ℝ)
    (psi chi chiW : Ev) (m : Space → ℝ)
    (Qh : Ev → Ev → ℝ) (R : Ef →ₗ[ℝ] Ev) (L2 : Ef → ℝ) (mE WhatE Lψ Lχ : Ef)
    (Jψ Bψχ E τ α b3 β mφ : ℝ) (ys : Octahedral.Triple) (ε ε' : Fin 3 → ℝ) :
    let q := t • ((xh, yh) : K)
    let r := fun i => FormTrialProjection.rem M basis (trial i)
    let F := TraceProjectionInputs.alignedFrame M basis trial
    let u := fun i => uL χ i q
    let Qa := Q₁V (ν q)
    let Qc := Q₃ (ν q) (ν q) (ν q)
    let Q1 := Q₁E (ν q)
    let ψt := Pψ q q
    let psiF := valueE psi
    let chiF := valueE chi
    let ψbar := valueE ψt
    let a := D0 - lam • M
    let C := cub (cubicTri ν Q₃ Q₁V Q₁E Pψ trial χ χt lam)
    let A := C (0, fun _ => 1)
    let Bc := C (e 1 + e 2, e 0)
    let X := Real.sqrt (TraceQuadSlot.sq xh)
    let Y := Real.sqrt (TraceQuadSlot.sq yh)
    ∀ (_hQ1 : ∀ f g, |Q1 f g| ≤ 2 * (I.S * t) *
          (Real.sqrt (B f f) * Real.sqrt (B g g)))
      (_hQh : ∀ f g, |Qh f g| ≤ 2 * (I.S * t) ^ 2 / (1 - I.S * t) *
          (Real.sqrt (B f f) * Real.sqrt (B g g)))
      (_hpsi : Real.sqrt (B psi psi) ≤ I.gpsi * t ^ 2)
      (_hd : Real.sqrt (B (chi - chiW) (chi - chiW)) ≤ t * I.dW t / Real.sqrt 8)
      (_hchi : Real.sqrt (B chi chi) ≤ I.gchi t)
      (_hm : ∀ᵐ x ∂μ, 0 ≤ m x ∧ m x ≤ I.S ^ 2 * t ^ 2)
      (_hpsiF : ∀ᵐ x ∂μ, 0 ≤ psiF x ∧ psiF x ≤ I.S ^ 2 * t ^ 2 / 2)
      (_hchiF : ∀ᵐ x ∂μ, 0 ≤ chiF x) (_hchii : Integrable chiF μ)
      (_hmass : ∫ x, chiF x ∂μ ≤ (3 + t ^ 2 * I.Mu) / 2)
      (_hD0 : ∀ x y, D0 x y = D0 y x) (_hM : ∀ x y, M x y = M y x)
      (_hMg : ∀ x y, Mg x y = Mg y x) (_heig : ∀ i v, D0 (F i) v = lam * M (F i) v)
      (_hnorm : ∀ i, M (F i) (F i) = 1) (_horth : ∀ i, M (F i) (u i) = 0)
      (_hNK : ∑ i, (Mψ + Mg) (trial i + u i) (trial i + u i) = Jψ - Bψχ + E)
      (_hJ : Jψ = ∑ i, (Mψ (trial i + u i) (trial i + u i) -
        Mmψ (trial i + u i) (trial i + u i)))
      (_hB : Bψχ = Q1 psi chi + Qh psi chi +
        ∫ x, (I.csT t * (1 - m x) - 2) * psiF x * chiF x ∂μ)
      (_hdpsi : 0 ≤ I.dpsi) (_hrchi : 0 ≤ I.rchi)
      (_hR : ∀ v, Real.sqrt (B (R v) (R v)) ≤ L2 v / Real.sqrt 8)
      (_hψ : psi = R mE) (_hχW : chiW = R WhatE) (_hψt : R Lψ = ψt) (_hχt : R Lχ = χt)
      (_hg0 : Real.sqrt (B χt χt) ≤ I.g0)
      (_hrW : L2 (WhatE - Lχ) ≤ I.rchi * Real.sqrt (4 * Real.pi))
      (_hrψ : L2 (mE - Lψ) ≤ 2 * I.dpsi * t ^ 2 * Real.sqrt (4 * Real.pi))
      (_h16 : -(2 * lam * E) ≤ t ^ 4 * Inputs.q I 15 t)
      (_he2 : -(2 * lam * ∑ i, Mg (F i - trial i) (F i - trial i)) ≤ t ^ 2 * I.eps2 t)
      (_he3 : -(4 * lam * ∑ i, Mg (F i - trial i) (trial i)) ≤
        t ^ 3 * (4 * I.Lam * I.etap * Real.sqrt (3 * I.Pphi) *
          (I.p t / Real.sqrt (I.alpha t * I.beta t) + I.S ^ 3 * t / 2)))
      (_h17 : -(4 * lam * ∑ i, Mg (F i - trial i) (u i)) ≤ t ^ 4 * Inputs.q I 16 t)
      (_h18 : lam * ∑ i, (M one (F i + u i) - Mm one (F i + u i) +
            2 * (Mψ + Mg) one (F i + u i)) ^ 2 /
          (M one one - Mm one one + 2 * (Mψ + Mg) one one) ≤ t ^ 4 * Inputs.q I 17 t)
      (_hP : P = Qa + Qb + Qc + Rl + Rr)
      (_ha : ∀ x y, Qa x y = Qa y x) (_hb : ∀ x y, Qb x y = Qb y x)
      (_hc : ∀ x y, Qc x y = Qc y x) (_hl : ∀ x y, Rl x y = Rl y x)
      (_hmS : ∀ x y, Mm x y = Mm y x) (_hψS : ∀ x y, Mψ x y = Mψ y x)
      (_hmψS : ∀ x y, Mmψ x y = Mmψ y x)
      (_hQa : ∀ i j, Qa (F i) (F j) = Octahedral.splitting β ys i j)
      (_hcross : ∑ i, (Mm - 2 • Mψ) (F i) (u i) = 0)
      (_hq2 : ∑ i, Qb (F i) (u i) = 0)
      (_hInv : CubicInvariant C ε ε') (_hb3 : 0 ≤ b3)
      (_hBc : 0 ≤ Bc) (_hA : |A| ≤ 3 * Bc) (_hBb : Bc ^ 2 ≤ 3 * b3 ^ 2)
      (_hε : ∀ i, ε i ^ 2 = 1) (_hε' : ∀ i, ε' i ^ 2 = 1)
      (_hd01 : ∀ v, dForm ν Q2 M2 lam (sflip s01 v) = dForm ν Q2 M2 lam v)
      (_hd02 : ∀ v, dForm ν Q2 M2 lam (sflip s02 v) = dForm ν Q2 M2 lam v)
      (_hda : ∀ v, dForm ν Q2 M2 lam (anti v) = dForm ν Q2 M2 lam v)
      (_hdr : ∀ v, dForm ν Q2 M2 lam (rot ε ε' v) = dForm ν Q2 M2 lam v)
      (_hph : ∀ v, dForm ν Q2 M2 lam (phase v) = dForm ν Q2 M2 lam v)
      (_hc01 : ∀ v, cForm ν Q₁V a F χ (sflip s01 v) = cForm ν Q₁V a F χ v)
      (_hc02 : ∀ v, cForm ν Q₁V a F χ (sflip s02 v) = cForm ν Q₁V a F χ v)
      (_hca : ∀ v, cForm ν Q₁V a F χ (anti v) = cForm ν Q₁V a F χ v)
      (_hcr : ∀ v, cForm ν Q₁V a F χ (rot ε ε' v) = cForm ν Q₁V a F χ v)
      (_hτ : ((∑ k, dForm ν Q2 M2 lam (e k, 0)) - Hfr ν Q₁V a F χ) / 9 ≤ τ)
      (_hα : (∑ k, dForm ν Q2 M2 lam (e k, 0)) / 9 ≤ α)
      (_hQ2 : ∀ i, Qb (F i) (F i) = Q2 i (ν q) (ν q))
      (_hM2 : ∀ i, Mm (F i) (F i) - 2 * Mψ (F i) (F i) = -M2 i (ν q) (ν q))
      (_hDpos : ∀ f, 0 ≤ D0 f f) (_hMpos : ∀ f, 0 ≤ M f f)
      (_hZ : 0 ≤ I.Z) (_he : 0 ≤ I.e) (_he1 : I.e ^ 2 < 1)
      (_hQc : ∀ f g, |Qc f g| ≤ 2 * (I.S * t) ^ 3 *
          (Real.sqrt (D0 f f) * Real.sqrt (D0 g g)))
      (_hDtrial : ∑ i, D0 (trial i) (trial i) ≤ I.Rphi)
      (_hMtrial : ∑ i, M (trial i) (trial i) ≤ 3)
      (_hDproj : ∑ i, D0 (FormTrialProjection.proj M basis (trial i))
          (FormTrialProjection.proj M basis (trial i)) ≤ I.Rphi)
      (_hMproj : ∑ i, M (FormTrialProjection.proj M basis (trial i))
          (FormTrialProjection.proj M basis (trial i)) ≤ 3)
      (_hDrem : ∑ i, D0 (r i) (r i) ≤ I.Z ^ 2)
      (_hMrem : ∑ i, M (r i) (r i) ≤ I.e ^ 2)
      (_hu : ∑ i, D0 (u i) (u i) ≤ I.Du * t ^ 2)
      (_hframe : Real.sqrt (∑ i, D0 (F i - trial i) (F i - trial i)) ≤ I.dPhi)
      (_hRl : ∀ f g, |Rl f g| ≤ 2 * (I.S * t) ^ 4 *
          (Real.sqrt (D0 f f) * Real.sqrt (D0 g g)))
      (_hRr : ∀ f, |Rr f f| ≤ 2 * (I.S * t) ^ 5 / (1 - I.S * t) * D0 f f)
      (_hmφ : 0 < mφ) (_hnormalize : ∀ i, trial i = (1 / Real.sqrt mφ) • φ0 i)
      (_hδ : |1 / mφ - 1| ≤ I.dm) (_hδsqrt : |1 / Real.sqrt mφ - 1| ≤ I.dm)
      (_hP0 : 0 ≤ I.P0)
      (_hEraw : ∑ i, D0 (φ0 i) (φ0 i) ≤ (1 + I.dm) * I.Rphi)
      (_hQraw : |(∑ i, Rl (φ0 i) (φ0 i)) + 2 * lam * ∑ i, Mmψbar (φ0 i) (φ0 i)| ≤
        t ^ 4 * (2 * I.S ^ 4 * (∑ i, D0 (φ0 i) (φ0 i)) +
          6 * I.Lam * (I.S ^ 2 / 2 + I.dpsi) * I.P0))
      (_hPφ : 0 ≤ I.Pphi) (_hmi : Integrable m μ) (_hmint : ∫ x, m x ∂μ = t ^ 2)
      (_hbarrier : ∀ᵐ x ∂μ, |psiF x - ψbar x| ≤ I.dpsi * t ^ 2)
      (_hu2 : ∀ i, Integrable (fun x => value (u i) x ^ 2) μ)
      (_htrial2 : ∀ i, Integrable (fun x => value (trial i) x ^ 2) μ)
      (_htrialSup : ∀ i, ∀ᵐ x ∂μ, value (trial i) x ^ 2 ≤ I.Pphi)
      (_huMass : ∑ i, ∫ x, value (u i) x ^ 2 ∂μ ≤ I.Mu * t ^ 2)
      (_htrialMass : ∑ i, ∫ x, value (trial i) x ^ 2 ∂μ ≤ 3)
      (_hbarrierU : ∑ i, (Mψ (u i) (u i) - Mψbar (u i) (u i)) =
        ∑ i, ∫ x, value (u i) x ^ 2 * (psiF x - ψbar x) ∂μ)
      (_hbarrierTrial : ∑ i, (Mmψ (trial i) (trial i) - Mmψbar (trial i) (trial i)) =
        ∑ i, ∫ x, m x * value (trial i) x ^ 2 * (psiF x - ψbar x) ∂μ)
      (_hMmψCross : ∑ i, Mmψ (trial i) (u i) =
        ∫ x, m x * (∑ i, value (trial i) x * value (u i) x) * psiF x ∂μ)
      (_hMmψU : ∑ i, Mmψ (u i) (u i) = ∑ i, ∫ x, m x * value (u i) x ^ 2 * psiF x ∂μ)
      (_h1 : (∑ i, (Qb (u i) (u i) + 2 * Qc (φ0 i) (u i) + Rl (φ0 i) (φ0 i))) +
          lam * (∑ i, (Mm (u i) (u i) - 2 * Mψbar (u i) (u i))) +
          2 * lam * (∑ i, Mmψbar (φ0 i) (φ0 i)) ≤ t ^ 4 * I.P4),
    (∑ i, (D0 (F i + u i) (F i + u i) + P (F i + u i) (F i + u i))) -
        lam * ((∑ i, (M (F i + u i) (F i + u i) - Mm (F i + u i) (F i + u i) +
            2 * (Mψ + Mg) (F i + u i) (F i + u i))) -
          ∑ i, (M one (F i + u i) - Mm one (F i + u i) + 2 * (Mψ + Mg) one (F i + u i)) ^ 2 /
            (M one one - Mm one one + 2 * (Mψ + Mg) one one)) ≤
      (3 * (τ * X ^ 2 + α * Y ^ 2) + I.eps2 t) * t ^ 2 + (b3 * Y + I.eps3 t) * t ^ 3 +
        I.Q t * t ^ 4 := by
  intro q r F u Qa Qc Q1 ψt psiF chiF ψbar a C A Bc X Y
  intro hQ1 hQh hpsi hd hchi hm hpsiF hchiF hchii hmass hD0 hM hMg heig hnorm horth
    hNK hJ hB hdpsi hrchi hR hψ hχW hψt hχt hg0 hrW hrψ h16 he2 he3 h17 h18
    hP ha hb hc hl hmS hψS hmψS hQa hcross hq2 hInv hb3 hBc hA hBb
    hε hε' hd01 hd02 hda hdr hph hc01 hc02 hca hcr hτ hα hQ2 hM2
    hDpos hMpos hZ he he1 hQc hDtrial hMtrial hDproj hMproj hDrem hMrem hu hframe hRl hRr
    hmφ hnormalize hδ hδsqrt hP0 hEraw hQraw hPφ hmi hmint hbarrier hu2 htrial2 htrialSup
    huMass htrialMass hbarrierU hbarrierTrial hMmψCross hMmψU h1
  have hXsq : X ^ 2 = TraceQuadSlot.sq xh :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (xh i))
  have hYsq : Y ^ 2 = TraceQuadSlot.sq yh :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (yh i))
  have hsq (x : Fin 3 → ℝ) :
      TraceQuadSlot.sq (fun i => t * x i) = t ^ 2 * TraceQuadSlot.sq x := by
    unfold TraceQuadSlot.sq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have hxq : TraceQuadSlot.sq q.1 = t ^ 2 * TraceQuadSlot.sq xh := hsq xh
  have hyq : TraceQuadSlot.sq q.2 = t ^ 2 * TraceQuadSlot.sq yh := hsq yh
  have hW : (0 : ℝ) < 1 / 2 := by norm_num
  have hWp : t ^ 2 = 2 * (1 / 2 : ℝ) * (TraceQuadSlot.sq q.1 + TraceQuadSlot.sq q.2) := by
    rw [hxq, hyq, ← mul_add, hunit]
    ring
  have hslotX : 2 * (1 / 2 : ℝ) * TraceQuadSlot.sq q.1 / t ^ 2 = X ^ 2 := by
    rw [hxq, hXsq]
    field_simp [ht.ne'] <;> ring
  have hslotY : 2 * (1 / 2 : ℝ) * TraceQuadSlot.sq q.2 / t ^ 2 = Y ^ 2 := by
    rw [hyq, hYsq]
    field_simp [ht.ne'] <;> ring
  have hden : 18 * (1 / 2 : ℝ) = 9 := by norm_num
  have hadef (x y : V) : a x y = D0 x y - lam * M x y := by
    simp only [a, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have hquad := TraceOrderTwo.second_from_quad ν Q2 M2 lam Q₁V a F χ
    ε ε' hε hε' hd01 hd02 hda hdr hph hc01 hc02 hca hcr
    (1 / 2) t τ α q hW hWp (sq_pos_of_pos ht)
    (by rw [hden]; exact hτ) (by rw [hden]; exact hα)
    Qa Qb Mm Mψ D0 M u hQ2 hM2 (fun _ => rfl) (fun _ => rfl) hadef
  rw [hslotX, hslotY] at hquad
  have hsecond := hquad.trans (le_of_eq
    (show 3 * t ^ 2 * (τ * X ^ 2 + α * Y ^ 2) = 3 * (τ * X ^ 2 + α * Y ^ 2) * t ^ 2 by ring))
  have hcubic := TraceCubicRealize.hcub ν Q₃ Q₁V Q₁E Pψ trial χ χt lam hInv
    t xh yh q rfl Qa Qc Q1 u ψt rfl rfl rfl rfl rfl
  have h3d := TraceProjectionInputs.cubic_trial_error D0 M Qc basis trial I t ht hS
    hDpos hMpos hZ he he1 hQc I.Rphi le_rfl hDtrial hMtrial hDproj hMproj hDrem hMrem
  have hproj (i : Fin 3) : trial i - r i = FormTrialProjection.proj M basis (trial i) :=
    (eq_sub_of_add_eq (FormTrialProjection.proj_add_rem M basis (trial i))).symm
  have halign := TraceProjectionInputs.halign M basis trial
  have hDorth (i : Fin 3) : D0 (F i) (u i) = 0 := by rw [heig, horth, mul_zero]
  have hDF (i : Fin 3) : D0 (F i) (F i) = lam := by rw [heig, hnorm, mul_one]
  have hFbound : ∑ i, D0 (F i) (F i) ≤ 3 * I.Lam := by
    simp only [hDF, Fin.sum_univ_three]
    linarith only [hlam]
  have h4 := TraceRowsLow.quartic_remainder_le μ D0 M I t lam ht hS hk1 hlam0 hlam hDu hMu
    Qb Qc Rl Rr Mm Mψ Mmψ Mψbar Mmψbar F trial u φ0 r hDpos hD0 hMpos hDorth hFbound hu hframe
    hQc hRl hRr hZ he he1 hDtrial hMtrial (by simpa only [hproj] using hDproj)
    (by simpa only [hproj] using hMproj) hDrem hMrem halign
    mφ hmφ hnormalize hδ hδsqrt hP0 hEraw hQraw value m psiF ψbar hdpsi hPφ hm hmi hmint hpsiF
    hbarrier hu2 htrial2 htrialSup huMass htrialMass hbarrierU hbarrierTrial hMmψCross hMmψU h1
  exact TraceSourceForm.trace_source_form B μ D0 P M Mm Mψ Mg Mmψ I t lam ht hS hk1 hlam0 hlam
    hMu Q1 Qh hQ1 hQh psi chi chiW hpsi hd hchi m psiF chiF (hm.mono fun _ hx => hx.1)
    hpsiF hchiF hchii hmass F trial u one hD0 hM hMg heig hnorm horth Jψ Bψχ E hNK hJ hB
    hdpsi hrchi R L2 hR mE WhatE Lψ Lχ ψt χt hψ hχW hψt hχt hg0 hrW hrψ h16 he2 he3 h17 h18
    Qa Qb Qc Rl Rr hP ha hb hc hl hmS hψS hmψS τ α X Y hsecond β ys hQa hcross hq2 A Bc b3 xh yh
    hBc hA hb3 hBb (Real.sqrt_nonneg _) (by simpa only [TraceQuadSlot.sq, Fin.sum_univ_three] using hYsq)
    (by simpa only [TraceQuadSlot.sq, Fin.sum_univ_three] using hunit) hcubic h3d h4

run_cmd do
  let n := ``trace_source_form_assembled
  let info ← Lean.getConstInfo n
  if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some value := info.value? then
    if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print axioms trace_source_form_assembled

end Bolza.TraceSourceAssembled
