/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.FormTrialProjection
public import Bolza.FormRow3
public import Bolza.TraceSourceForm

/-! The alignment and cubic trial error on the frame of
`NativeSplittingMargin.native_splitting_margin`. Specialize the forms to `D0n`
and `M0n` and use its normalized trials and eigenbasis. The native projection
and energy-split results supply inputs through the bounds in this interface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.TraceProjectionInputs
open MeasureTheory QuarticBudgetMonotone TraceCubicSlope

/-- Scalar Gram normalization of the projected trial frame. -/
def alignedFrame {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : LinearMap.BilinForm ℝ V) (basis trial : Fin 3 → V) : Fin 3 → V :=
  let r := fun i => FormTrialProjection.rem M basis (trial i)
  let sR := ∑ i, M (r i) (r i)
  fun i => (Real.sqrt (1 - sR / 3))⁻¹ • FormTrialProjection.proj M basis (trial i)

/-- The alignment identity for the quartic remainder on the projected frame. -/
theorem halign {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : LinearMap.BilinForm ℝ V) (basis trial : Fin 3 → V) :
    let r := fun i => FormTrialProjection.rem M basis (trial i)
    ∀ i, alignedFrame M basis trial i =
      (Real.sqrt (1 - (∑ j, M (r j) (r j)) / 3))⁻¹ • (trial i - r i) := by
  intro r i
  have hp : FormTrialProjection.proj M basis (trial i) = trial i - r i :=
    eq_sub_of_add_eq (FormTrialProjection.proj_add_rem M basis (trial i))
  change (Real.sqrt (1 - (∑ j, M (r j) (r j)) / 3))⁻¹ •
    FormTrialProjection.proj M basis (trial i) = _
  rw [hp]

/-- The `h3d` bound on the projected frame. -/
theorem cubic_trial_error {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D0 M Qc : LinearMap.BilinForm ℝ V) (basis trial : Fin 3 → V)
    (I : Inputs) (t : ℝ) (ht : 0 < t) (hS : 0 < I.S)
    (hDpos : ∀ f, 0 ≤ D0 f f) (hMpos : ∀ f, 0 ≤ M f f)
    (hZ : 0 ≤ I.Z) (he : 0 ≤ I.e) (he1 : I.e ^ 2 < 1)
    (hQc : ∀ f g, |Qc f g| ≤ 2 * (I.S * t) ^ 3 *
      (Real.sqrt (D0 f f) * Real.sqrt (D0 g g)))
    (Rp : ℝ) (hRp : Rp ≤ I.Rphi)
    (hDtrial : ∑ i, D0 (trial i) (trial i) ≤ Rp)
    (hMtrial : ∑ i, M (trial i) (trial i) ≤ 3)
    (hDproj : ∑ i, D0 (FormTrialProjection.proj M basis (trial i))
      (FormTrialProjection.proj M basis (trial i)) ≤ I.Rphi)
    (hMproj : ∑ i, M (FormTrialProjection.proj M basis (trial i))
      (FormTrialProjection.proj M basis (trial i)) ≤ 3) :
    let r := fun i => FormTrialProjection.rem M basis (trial i)
    (∑ i, D0 (r i) (r i) ≤ I.Z ^ 2) →
    (∑ i, M (r i) (r i) ≤ I.e ^ 2) →
    (∑ i, (Qc (alignedFrame M basis trial i) (alignedFrame M basis trial i) -
      Qc (trial i) (trial i))) ≤ t ^ 3 * I.F (2 * I.S ^ 3) 0 := by
  intro r hDrem hMrem
  have hp (i : Fin 3) : trial i - r i = FormTrialProjection.proj M basis (trial i) :=
    (eq_sub_of_add_eq (FormTrialProjection.proj_add_rem M basis (trial i))).symm
  have ha : 0 ≤ 2 * (I.S * t) ^ 3 := by positivity
  have hQc' (f g : V) :
      |Qc f g| ≤ 2 * (I.S * t) ^ 3 * (Real.sqrt (D0 f f) * Real.sqrt (D0 g g)) +
        0 * (Real.sqrt (M f f) * Real.sqrt (M g g)) := by
    simpa only [zero_mul, add_zero] using hQc f g
  have h := FormRow3.gram_form_err D0 M Qc hDpos hMpos ha le_rfl hZ he he1 hQc'
    trial r (hDtrial.trans hRp) hMtrial
    (by simpa only [hp] using hDproj) (by simpa only [hp] using hMproj) hDrem hMrem
  simp only [Finset.sum_sub_distrib, halign]
  refine (le_abs_self _).trans (h.trans (le_of_eq ?_))
  unfold Inputs.F
  ring

-- The dependent consumer elaborates the full source trace interface.
set_option maxHeartbeats 1600000 in
/-- The source-form trace bound on the same frame, with the cubic trial error
proved from the form and projection bounds. -/
theorem trace_source_form_projected {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Ev : Type*} [AddCommGroup Ev] [Module ℝ Ev]
    {Ef : Type*} [AddCommGroup Ef] [Module ℝ Ef] (B : Ev →ₗ[ℝ] Ev →ₗ[ℝ] ℝ)
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D0 P M Mm Mψ Mg Mmψ : LinearMap.BilinForm ℝ V)
    (I : Inputs) (t lam : ℝ) (ht : 0 < t) (hS : 0 < I.S) (hk1 : I.S * t < 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (hMu : 0 ≤ I.Mu)
    (Q1 : Ev →ₗ[ℝ] Ev →ₗ[ℝ] ℝ) (Qh : Ev → Ev → ℝ)
    (hQ1 : ∀ f g, |Q1 f g| ≤ 2 * (I.S * t) * (Real.sqrt (B f f) * Real.sqrt (B g g)))
    (hQh : ∀ f g, |Qh f g| ≤
      2 * (I.S * t) ^ 2 / (1 - I.S * t) * (Real.sqrt (B f f) * Real.sqrt (B g g)))
    (psi chi chiW : Ev) (hpsi : Real.sqrt (B psi psi) ≤ I.gpsi * t ^ 2)
    (hd : Real.sqrt (B (chi - chiW) (chi - chiW)) ≤ t * I.dW t / Real.sqrt 8)
    (hchi : Real.sqrt (B chi chi) ≤ I.gchi t)
    (m psiF chiF : X → ℝ) (hm : ∀ᵐ x ∂μ, 0 ≤ m x)
    (hpsiF : ∀ᵐ x ∂μ, 0 ≤ psiF x ∧ psiF x ≤ I.S ^ 2 * t ^ 2 / 2)
    (hchiF : ∀ᵐ x ∂μ, 0 ≤ chiF x) (hchii : Integrable chiF μ)
    (hmass : ∫ x, chiF x ∂μ ≤ (3 + t ^ 2 * I.Mu) / 2)
    (basis trial u : Fin 3 → V) :
    let r := fun i => FormTrialProjection.rem M basis (trial i)
    let F := alignedFrame M basis trial
    ∀ (one : V) (hD0 : ∀ x y, D0 x y = D0 y x) (hM : ∀ x y, M x y = M y x)
      (hMg : ∀ x y, Mg x y = Mg y x) (heig : ∀ i v, D0 (F i) v = lam * M (F i) v)
      (hnorm : ∀ i, M (F i) (F i) = 1) (horth : ∀ i, M (F i) (u i) = 0)
      (Jψ Bψχ E : ℝ) (hNK : ∑ i, (Mψ + Mg) (trial i + u i) (trial i + u i) = Jψ - Bψχ + E)
      (hJ : Jψ = ∑ i, (Mψ (trial i + u i) (trial i + u i) - Mmψ (trial i + u i) (trial i + u i)))
      (hB : Bψχ = Q1 psi chi + Qh psi chi +
        ∫ x, (I.csT t * (1 - m x) - 2) * psiF x * chiF x ∂μ)
      (hdpsi : 0 ≤ I.dpsi) (hrchi : 0 ≤ I.rchi)
      (R : Ef →ₗ[ℝ] Ev) (L2 : Ef → ℝ) (hR : ∀ v, Real.sqrt (B (R v) (R v)) ≤ L2 v / Real.sqrt 8)
      (mE WhatE Lψ Lχ : Ef) (ψt χt : Ev)
      (hψ : psi = R mE) (hχW : chiW = R WhatE) (hψt : R Lψ = ψt) (hχt : R Lχ = χt)
      (hg0 : Real.sqrt (B χt χt) ≤ I.g0)
      (hrW : L2 (WhatE - Lχ) ≤ I.rchi * Real.sqrt (4 * Real.pi))
      (hrψ : L2 (mE - Lψ) ≤ 2 * I.dpsi * t ^ 2 * Real.sqrt (4 * Real.pi))
      (h16 : -(2 * lam * E) ≤ t ^ 4 * Inputs.q I 15 t)
      (he2 : -(2 * lam * ∑ i, Mg (F i - trial i) (F i - trial i)) ≤ t ^ 2 * I.eps2 t)
      (he3 : -(4 * lam * ∑ i, Mg (F i - trial i) (trial i)) ≤
        t ^ 3 * (4 * I.Lam * I.etap * Real.sqrt (3 * I.Pphi) * (I.p t / Real.sqrt (I.alpha t * I.beta t) + I.S ^ 3 * t / 2)))
      (h17 : -(4 * lam * ∑ i, Mg (F i - trial i) (u i)) ≤ t ^ 4 * Inputs.q I 16 t)
      (h18 : lam * ∑ i, (M one (F i + u i) - Mm one (F i + u i) + 2 * (Mψ + Mg) one (F i + u i)) ^ 2 /
          (M one one - Mm one one + 2 * (Mψ + Mg) one one) ≤ t ^ 4 * Inputs.q I 17 t)
      (Qa Qb Qc Rl Rr : LinearMap.BilinForm ℝ V) (hP : P = Qa + Qb + Qc + Rl + Rr)
      (ha : ∀ x y, Qa x y = Qa y x) (hb : ∀ x y, Qb x y = Qb y x)
      (hc : ∀ x y, Qc x y = Qc y x) (hl : ∀ x y, Rl x y = Rl y x)
      (hmS : ∀ x y, Mm x y = Mm y x) (hψS : ∀ x y, Mψ x y = Mψ y x)
      (hmψS : ∀ x y, Mmψ x y = Mmψ y x)
      (τ α X Y : ℝ) (hsecond : (∑ i, (Qb (F i) (F i) + 2 * Qa (F i) (u i))) +
          lam * (∑ i, (Mm (F i) (F i) - 2 * Mψ (F i) (F i))) +
          (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i))) ≤
          3 * (τ * X ^ 2 + α * Y ^ 2) * t ^ 2)
      (β : ℝ) (ys : Octahedral.Triple)
      (hQa : ∀ i j, Qa (F i) (F j) = Octahedral.splitting β ys i j)
      (hcross : ∑ i, (Mm - 2 • Mψ) (F i) (u i) = 0)
      (hq2 : ∑ i, Qb (F i) (u i) = 0)
      (A Bc b3 : ℝ) (xh yh : Fin 3 → ℝ) (hBc : 0 ≤ Bc) (hA : |A| ≤ 3 * Bc) (hb3 : 0 ≤ b3)
      (hBb : Bc ^ 2 ≤ 3 * b3 ^ 2) (hY : 0 ≤ Y) (hYy : Y ^ 2 = yh 0 ^ 2 + yh 1 ^ 2 + yh 2 ^ 2)
      (hunit : xh 0 ^ 2 + xh 1 ^ 2 + xh 2 ^ 2 + (yh 0 ^ 2 + yh 1 ^ 2 + yh 2 ^ 2) = 1)
      (hcub : (∑ i, Qc (trial i) (trial i)) + (∑ i, Qa (u i) (u i)) + 2 * lam * Q1 ψt χt =
        t ^ 3 * twoInv A Bc xh yh)
      (hDpos : ∀ f, 0 ≤ D0 f f) (hMpos : ∀ f, 0 ≤ M f f)
      (hZ : 0 ≤ I.Z) (he : 0 ≤ I.e) (he1 : I.e ^ 2 < 1)
      (hQc : ∀ f g, |Qc f g| ≤ 2 * (I.S * t) ^ 3 *
        (Real.sqrt (D0 f f) * Real.sqrt (D0 g g)))
      (Rp : ℝ) (hRp : Rp ≤ I.Rphi)
      (hDtrial : ∑ i, D0 (trial i) (trial i) ≤ Rp)
      (hMtrial : ∑ i, M (trial i) (trial i) ≤ 3)
      (hDproj : ∑ i, D0 (FormTrialProjection.proj M basis (trial i))
        (FormTrialProjection.proj M basis (trial i)) ≤ I.Rphi)
      (hMproj : ∑ i, M (FormTrialProjection.proj M basis (trial i))
        (FormTrialProjection.proj M basis (trial i)) ≤ 3)
      (hDrem : ∑ i, D0 (r i) (r i) ≤ I.Z ^ 2)
      (hMrem : ∑ i, M (r i) (r i) ≤ I.e ^ 2)
      (h4 : ((∑ i, (Qb (u i) (u i) + 2 * Qc (trial i) (u i) + Rl (trial i) (trial i))) +
            2 * (∑ i, Qc (F i - trial i) (u i)) +
            (∑ i, (Rl (F i) (F i) - Rl (trial i) (trial i))) +
            2 * (∑ i, Rl (F i) (u i)) +
            (∑ i, Rl (u i) (u i)) +
            (∑ i, Rr (F i + u i) (F i + u i)) +
            (∑ i, Qc (u i) (u i))) +
          lam * (∑ i, (Mm (u i) (u i) - 2 * Mψ (u i) (u i))) +
          (2 * lam * (∑ i, Mmψ (trial i) (trial i)) + 4 * lam * (∑ i, Mmψ (trial i) (u i)) +
            2 * lam * (∑ i, Mmψ (u i) (u i))) ≤
        t ^ 4 * (I.q 0 t + I.q 1 t + I.q 2 t + I.q 3 t + I.q 4 t + I.q 5 t + I.q 6 t + I.q 7 t +
          I.q 8 t + I.q 9 t + I.q 10 t + I.q 11 t)),
      (∑ i, (D0 (F i + u i) (F i + u i) + P (F i + u i) (F i + u i))) -
          lam * ((∑ i, (M (F i + u i) (F i + u i) - Mm (F i + u i) (F i + u i) +
              2 * (Mψ + Mg) (F i + u i) (F i + u i))) -
            ∑ i, (M one (F i + u i) - Mm one (F i + u i) + 2 * (Mψ + Mg) one (F i + u i)) ^ 2 /
              (M one one - Mm one one + 2 * (Mψ + Mg) one one)) ≤
        (3 * (τ * X ^ 2 + α * Y ^ 2) + I.eps2 t) * t ^ 2 + (b3 * Y + I.eps3 t) * t ^ 3 +
          I.Q t * t ^ 4 := by
  intro r F one hD0 hM hMg heig hnorm horth Jψ Bψχ E hNK hJ hB
    hdpsi hrchi R L2 hR mE WhatE Lψ Lχ ψt χt hψ hχW hψt hχt hg0 hrW hrψ h16 he2 he3 h17 h18
    Qa Qb Qc Rl Rr hP ha hb hc hl hmS hψS hmψS τ α X Y hsecond β ys hQa hcross hq2
    A Bc b3 xh yh hBc hA hb3 hBb hY hYy hunit hcub hDpos hMpos hZ he he1 hQc Rp hRp
    hDtrial hMtrial hDproj hMproj hDrem hMrem h4
  have h3d := cubic_trial_error D0 M Qc basis trial I t ht hS hDpos hMpos hZ he he1 hQc
    Rp hRp hDtrial hMtrial hDproj hMproj hDrem hMrem
  exact TraceSourceForm.trace_source_form B μ D0 P M Mm Mψ Mg Mmψ I t lam ht hS hk1 hlam0 hlam
    hMu Q1 Qh hQ1 hQh psi chi chiW hpsi hd hchi m psiF chiF hm hpsiF hchiF hchii hmass F trial u one
    hD0 hM hMg heig hnorm horth Jψ Bψχ E hNK hJ hB hdpsi hrchi R L2 hR mE WhatE Lψ Lχ ψt χt hψ hχW
    hψt hχt hg0 hrW hrψ h16 he2 he3 h17 h18 Qa Qb Qc Rl Rr hP ha hb hc hl hmS hψS hmψS τ α X Y
    hsecond β ys hQa hcross hq2 A Bc b3 xh yh hBc hA hb3 hBb hY hYy hunit hcub h3d h4

end Bolza.TraceProjectionInputs

run_cmd do
  for n in [``Bolza.TraceProjectionInputs.alignedFrame, ``Bolza.TraceProjectionInputs.halign,
      ``Bolza.TraceProjectionInputs.cubic_trial_error,
      ``Bolza.TraceProjectionInputs.trace_source_form_projected] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TraceProjectionInputs.alignedFrame
#print axioms Bolza.TraceProjectionInputs.halign
#print axioms Bolza.TraceProjectionInputs.cubic_trial_error
#print axioms Bolza.TraceProjectionInputs.trace_source_form_projected
