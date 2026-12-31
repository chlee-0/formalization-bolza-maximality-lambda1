/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.CenteredTrace

/-! The Region II trace bound in the native size `t` (algebraic level).

`TraceSourceForm.trace_source_form` is stated at the source (WP-normalized) size `s`. The native
consumers (`NativeFamilyAssembly.MemberKernel`, `NativeTempleSourceScaled.temple_source_scaled`) use
the NU-column size `t` with `s = √w t`, `w = T3NativeWPUnits.weight G`, and the rescaled majorants
`e2s w I t = w ε₂'(√w t)`, `e3s w I t = √w³ ε₃'(√w t)`, `Qs w I t = w² Q(√w t)`.

* `scale_identity`: for `w ≥ 0`, `s = √w t`,
  `(3(τX² + αY²) + e₂)s² + (b₃Y + e₃)s³ + Q s⁴ =
   (3((wτ)X² + (wα)Y²) + w e₂)t² + ((√w³ b₃)Y + √w³ e₃)t³ + (w² Q)t⁴`.
* `region_two_scaled`: all premises of `trace_source_form` at the source size `t_src = √w t`,
  plus `K = D₀ + P` and `W₂ = M − Mm + 2(Mψ + Mg)` on the same space, give the physical `W₂` Schur
  trace on `fᵢ = φᵢ + uᵢ` at most the native form with coefficients `wτ`, `wα`, `√w³ b₃` and
  `w ε₂'(√w t)`, `√w³ ε₃'(√w t)`, `w² Q(√w t)` — the kernel-region premise of
  `CenteredTrace`/`NativeCenteredTrace.member_kernel_centered` with the `NativeTempleSourceScaled`
  majorants.

Not here: every premise of `trace_source_form` (physical row, cubic and quadratic inputs), the
identification of the abstract forms and columns with the actual member's `K`, `W₂` and
correctors, and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.TraceScaled
open TraceQuadSlot MeasureTheory QuarticBudgetMonotone TraceCubicSlot TraceCubicSlope Set
open TraceSourceForm CenteredTrace

/-- The source kernel form at `s = √w t` equals the native form in `t`. -/
theorem scale_identity (w τ α b3 X Y e2 e3 Q t : ℝ) (hw : 0 ≤ w) :
    (3 * (τ * X ^ 2 + α * Y ^ 2) + e2) * (Real.sqrt w * t) ^ 2 +
        (b3 * Y + e3) * (Real.sqrt w * t) ^ 3 + Q * (Real.sqrt w * t) ^ 4 =
      (3 * ((w * τ) * X ^ 2 + (w * α) * Y ^ 2) + w * e2) * t ^ 2 +
        ((Real.sqrt w ^ 3 * b3) * Y + Real.sqrt w ^ 3 * e3) * t ^ 3 + (w ^ 2 * Q) * t ^ 4 := by
  obtain ⟨r, hr0, rfl⟩ : ∃ r, 0 ≤ r ∧ w = r ^ 2 := ⟨Real.sqrt w, Real.sqrt_nonneg _,
    (Real.sq_sqrt hw).symm⟩
  rw [Real.sqrt_sq hr0]
  ring

/-- `trace_source_form` at the source size `√w t`, with `K = D₀ + P` and `W₂` its mass form,
in the native size `t`: the physical `W₂` Schur trace on `fᵢ = φᵢ + uᵢ` is at most the native
kernel form with the rescaled source majorants. -/
theorem region_two_scaled {V : Type*} [AddCommGroup V] [Module ℝ V]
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
    (φ φh u : Fin 3 → V) (one : V) (hD0 : ∀ x y, D0 x y = D0 y x) (hM : ∀ x y, M x y = M y x)
    (hMg : ∀ x y, Mg x y = Mg y x) (heig : ∀ i v, D0 (φ i) v = lam * M (φ i) v)
    (hnorm : ∀ i, M (φ i) (φ i) = 1) (horth : ∀ i, M (φ i) (u i) = 0)
    (Jψ Bψχ E : ℝ) (hNK : ∑ i, (Mψ + Mg) (φh i + u i) (φh i + u i) = Jψ - Bψχ + E)
    (hJ : Jψ = ∑ i, (Mψ (φh i + u i) (φh i + u i) - Mmψ (φh i + u i) (φh i + u i)))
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
    (he2 : -(2 * lam * ∑ i, Mg (φ i - φh i) (φ i - φh i)) ≤ t ^ 2 * I.eps2 t)
    (he3 : -(4 * lam * ∑ i, Mg (φ i - φh i) (φh i)) ≤
      t ^ 3 * (4 * I.Lam * I.etap * Real.sqrt (3 * I.Pphi) * (I.p t / Real.sqrt (I.alpha t * I.beta t) + I.S ^ 3 * t / 2)))
    (h17 : -(4 * lam * ∑ i, Mg (φ i - φh i) (u i)) ≤ t ^ 4 * Inputs.q I 16 t)
    (h18 : lam * ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
        (M one one - Mm one one + 2 * (Mψ + Mg) one one) ≤ t ^ 4 * Inputs.q I 17 t)
    (Qa Qb Qc Rl Rr : LinearMap.BilinForm ℝ V) (hP : P = Qa + Qb + Qc + Rl + Rr)
    (ha : ∀ x y, Qa x y = Qa y x) (hb : ∀ x y, Qb x y = Qb y x)
    (hc : ∀ x y, Qc x y = Qc y x) (hl : ∀ x y, Rl x y = Rl y x)
    (hmS : ∀ x y, Mm x y = Mm y x) (hψS : ∀ x y, Mψ x y = Mψ y x)
    (hmψS : ∀ x y, Mmψ x y = Mmψ y x)
    (τ α X Y : ℝ) (hsecond : (∑ i, (Qb (φ i) (φ i) + 2 * Qa (φ i) (u i))) +
        lam * (∑ i, (Mm (φ i) (φ i) - 2 * Mψ (φ i) (φ i))) +
        (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i))) ≤
        3 * (τ * X ^ 2 + α * Y ^ 2) * t ^ 2)
    (β : ℝ) (ys : Octahedral.Triple)
    (hQa : ∀ i j, Qa (φ i) (φ j) = Octahedral.splitting β ys i j)
    (hcross : ∑ i, (Mm - 2 • Mψ) (φ i) (u i) = 0)
    (hq2 : ∑ i, Qb (φ i) (u i) = 0)
    (A Bc b3 : ℝ) (xh yh : Fin 3 → ℝ) (hBc : 0 ≤ Bc) (hA : |A| ≤ 3 * Bc) (hb3 : 0 ≤ b3)
    (hBb : Bc ^ 2 ≤ 3 * b3 ^ 2) (hY : 0 ≤ Y) (hYy : Y ^ 2 = yh 0 ^ 2 + yh 1 ^ 2 + yh 2 ^ 2)
    (hunit : xh 0 ^ 2 + xh 1 ^ 2 + xh 2 ^ 2 + (yh 0 ^ 2 + yh 1 ^ 2 + yh 2 ^ 2) = 1)
    (hcub : (∑ i, Qc (φh i) (φh i)) + (∑ i, Qa (u i) (u i)) + 2 * lam * Q1 ψt χt =
      t ^ 3 * twoInv A Bc xh yh)
    (h3d : (∑ i, (Qc (φ i) (φ i) - Qc (φh i) (φh i))) ≤ t ^ 3 * I.F (2 * I.S ^ 3) 0)
    (h4 : ((∑ i, (Qb (u i) (u i) + 2 * Qc (φh i) (u i) + Rl (φh i) (φh i))) +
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
        I.q 8 t + I.q 9 t + I.q 10 t + I.q 11 t))
    (w tn : ℝ) (hw : 0 ≤ w) (hst : t = Real.sqrt w * tn)
    (K W2 : LinearMap.BilinForm ℝ V) (hKs : ∀ x y, K x y = D0 x y + P x y)
    (hW2s : ∀ x y, W2 x y = M x y - Mm x y + 2 * (Mψ + Mg) x y) :
    ∑ i, (K (φ i + u i) (φ i + u i) - lam * (W2 (φ i + u i) (φ i + u i) -
        W2 one (φ i + u i) * W2 one (φ i + u i) / W2 one one)) ≤
      (3 * ((w * τ) * X ^ 2 + (w * α) * Y ^ 2) + w * I.eps2 (Real.sqrt w * tn)) * tn ^ 2 +
        ((Real.sqrt w ^ 3 * b3) * Y + Real.sqrt w ^ 3 * I.eps3 (Real.sqrt w * tn)) * tn ^ 3 +
        (w ^ 2 * I.Q (Real.sqrt w * tn)) * tn ^ 4 := by
  have e := source_lhs_eq K W2 D0 P M Mm Mψ Mg one (fun i => φ i + u i) lam hKs hW2s
  rw [e]
  have h := trace_source_form B μ D0 P M Mm Mψ Mg Mmψ I t lam ht hS hk1 hlam0 hlam
    hMu Q1 Qh hQ1 hQh psi chi chiW hpsi hd hchi m psiF chiF hm hpsiF hchiF hchii hmass φ φh u one
    hD0 hM hMg heig hnorm horth Jψ Bψχ E hNK hJ hB hdpsi hrchi R L2 hR mE WhatE Lψ Lχ ψt χt hψ hχW
    hψt hχt hg0 hrW hrψ h16 he2 he3 h17 h18 Qa Qb Qc Rl Rr hP ha hb hc hl hmS hψS hmψS τ α X Y hsecond
    β ys hQa hcross hq2 A Bc b3 xh yh hBc hA hb3 hBb hY hYy hunit hcub h3d h4
  rw [hst] at h
  rw [← scale_identity w τ α b3 X Y (I.eps2 (Real.sqrt w * tn)) (I.eps3 (Real.sqrt w * tn))
    (I.Q (Real.sqrt w * tn)) tn hw]
  exact h

end Bolza.TraceScaled

run_cmd do
  for n in [``Bolza.TraceScaled.scale_identity, ``Bolza.TraceScaled.region_two_scaled] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TraceScaled.scale_identity
#print axioms Bolza.TraceScaled.region_two_scaled
