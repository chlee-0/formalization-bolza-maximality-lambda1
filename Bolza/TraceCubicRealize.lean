/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.TraceSourceForm

/-! The three retained Region II terms form a single homogeneous cubic.

The source polarizes the fixed-frame third-order energy, the first variation
on two linear correctors, and the first variation on the quadratic barrier
and a fixed auxiliary weight.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TraceCubicRealize

open MeasureTheory QuarticBudgetMonotone TraceQuadSlot TraceCubicSlot TraceCubicSlope
open scoped BigOperators

variable {Dir V Ev : Type*}
variable [AddCommGroup Dir] [Module ℝ Dir]
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup Ev] [Module ℝ Ev]

/-- The frozen cubic with one direction in each slot. The barrier is
polarized over the real coordinates of `K`. -/
def cubicTri (ν : K →ₗ[ℝ] Dir)
    (Q₃ : Dir →ₗ[ℝ] Dir →ₗ[ℝ] Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V)
    (Q₁V : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V)
    (Q₁E : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ Ev)
    (Pψ : K →ₗ[ℝ] K →ₗ[ℝ] Ev) (φh : Fin 3 → V) (χ : Fin 3 → Fin 3 → V)
    (χt : Ev) (lam : ℝ) (p q r : K) : ℝ :=
  (∑ i, Q₃ (ν p) (ν q) (ν r) (φh i) (φh i)) +
    (∑ i, Q₁V (ν p) (uL χ i q) (uL χ i r)) +
    2 * lam * Q₁E (ν p) (Pψ q r) χt

theorem cubicTri_isTri (ν : K →ₗ[ℝ] Dir)
    (Q₃ : Dir →ₗ[ℝ] Dir →ₗ[ℝ] Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V)
    (Q₁V : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V)
    (Q₁E : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ Ev)
    (Pψ : K →ₗ[ℝ] K →ₗ[ℝ] Ev) (φh : Fin 3 → V) (χ : Fin 3 → Fin 3 → V)
    (χt : Ev) (lam : ℝ) : IsTri (cubicTri ν Q₃ Q₁V Q₁E Pψ φh χ χt lam) := by
  constructor <;> intros <;>
    simp only [cubicTri, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] <;> ring

/-- Covariance inputs for the signed coordinate actions. The first two
mixed sign products suffice to identify all three mixed coefficients. -/
structure CubicInvariant (C : K → ℝ) (ε ε' : Fin 3 → ℝ) : Prop where
  flip01 : ∀ v, C (sflip s01 v) = C v
  flip02 : ∀ v, C (sflip s02 v) = C v
  antipode : ∀ v, C (anti v) = C v
  cycle : ∀ v, C (rot ε ε' v) = C v
  sign0 : ε 0 * ε 1 * ε' 2 = 1
  sign1 : ε' 0 * ε 1 * ε 2 = 1

theorem invariant_cubic_scaled {T : K → K → K → ℝ} (hT : IsTri T)
    {ε ε' : Fin 3 → ℝ} (h : CubicInvariant (cub T) ε ε')
    (t : ℝ) (xh yh : Fin 3 → ℝ) :
    cub T (t • ((xh, yh) : K)) =
      t ^ 3 * twoInv (cub T (0, fun _ => 1)) (cub T (e 1 + e 2, e 0)) xh yh := by
  obtain ⟨h0, h1, -⟩ := cubic_cycle hT h.flip01 h.flip02 h.antipode ε ε' h.cycle
  rw [h.sign0, one_mul] at h0
  rw [h.sign1, one_mul] at h1
  change cub T ((fun i => t * xh i), fun i => t * yh i) = _
  rw [twoInv_of_form hT h.flip01 h.flip02 h.antipode _ rfl h1 h0.symm, twoInv_smul]

/-- Discharge the cubic premise at the same direction and for the same
trial frame, correctors, barrier, and auxiliary weight as the trace bound. -/
theorem hcub (ν : K →ₗ[ℝ] Dir)
    (Q₃ : Dir →ₗ[ℝ] Dir →ₗ[ℝ] Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V)
    (Q₁V : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V)
    (Q₁E : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ Ev)
    (Pψ : K →ₗ[ℝ] K →ₗ[ℝ] Ev) (φh : Fin 3 → V) (χ : Fin 3 → Fin 3 → V)
    (χt : Ev) (lam : ℝ) {ε ε' : Fin 3 → ℝ}
    (hInv : CubicInvariant (cub (cubicTri ν Q₃ Q₁V Q₁E Pψ φh χ χt lam)) ε ε')
    (t : ℝ) (xh yh : Fin 3 → ℝ) (q : K) (hq : q = t • ((xh, yh) : K))
    (Qa Qc : LinearMap.BilinForm ℝ V) (Q1 : LinearMap.BilinForm ℝ Ev)
    (u : Fin 3 → V) (ψt : Ev)
    (hQaDir : Qa = Q₁V (ν q)) (hQcDir : Qc = Q₃ (ν q) (ν q) (ν q))
    (hQ1Dir : Q1 = Q₁E (ν q)) (huDir : u = fun i => uL χ i q)
    (hψDir : ψt = Pψ q q) :
    let C := cub (cubicTri ν Q₃ Q₁V Q₁E Pψ φh χ χt lam)
    (∑ i, Qc (φh i) (φh i)) + (∑ i, Qa (u i) (u i)) + 2 * lam * Q1 ψt χt =
      t ^ 3 * twoInv (C (0, fun _ => 1)) (C (e 1 + e 2, e 0)) xh yh := by
  dsimp only
  rw [hQaDir, hQcDir, hQ1Dir, huDir, hψDir]
  change cub (cubicTri ν Q₃ Q₁V Q₁E Pψ φh χ χt lam) q = _
  rw [hq]
  exact invariant_cubic_scaled (cubicTri_isTri ν Q₃ Q₁V Q₁E Pψ φh χ χt lam) hInv t xh yh

/-- The source-form bound with the cubic premise supplied by the
polarized terms and their signed-action invariance. -/
theorem trace_source_form_from_cubic {V : Type*} [AddCommGroup V] [Module ℝ V]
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
    (b3 : ℝ) (xh yh : Fin 3 → ℝ) (hb3 : 0 ≤ b3)
    (hY : 0 ≤ Y) (hYy : Y ^ 2 = yh 0 ^ 2 + yh 1 ^ 2 + yh 2 ^ 2)
    (hunit : xh 0 ^ 2 + xh 1 ^ 2 + xh 2 ^ 2 + (yh 0 ^ 2 + yh 1 ^ 2 + yh 2 ^ 2) = 1)
    (ν : K →ₗ[ℝ] Dir) (q : K) (hq : q = t • ((xh, yh) : K))
    (Q₃ : Dir →ₗ[ℝ] Dir →ₗ[ℝ] Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V)
    (Q₁V : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V)
    (Q₁E : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ Ev)
    (Pψ : K →ₗ[ℝ] K →ₗ[ℝ] Ev) (χ : Fin 3 → Fin 3 → V)
    (hQaDir : Qa = Q₁V (ν q)) (hQcDir : Qc = Q₃ (ν q) (ν q) (ν q))
    (hQ1Dir : Q1 = Q₁E (ν q)) (huDir : u = fun i => uL χ i q)
    (hψDir : ψt = Pψ q q) {ε ε' : Fin 3 → ℝ}
    (hInv : CubicInvariant (cub (cubicTri ν Q₃ Q₁V Q₁E Pψ φh χ χt lam)) ε ε') :
    let C := cub (cubicTri ν Q₃ Q₁V Q₁E Pψ φh χ χt lam)
    let A := C (0, fun _ => 1)
    let Bc := C (e 1 + e 2, e 0)
    ∀ (_hBc : 0 ≤ Bc) (_hA : |A| ≤ 3 * Bc) (_hBb : Bc ^ 2 ≤ 3 * b3 ^ 2)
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
          I.q 8 t + I.q 9 t + I.q 10 t + I.q 11 t)),
      (∑ i, (D0 (φ i + u i) (φ i + u i) + P (φ i + u i) (φ i + u i))) -
          lam * ((∑ i, (M (φ i + u i) (φ i + u i) - Mm (φ i + u i) (φ i + u i) +
              2 * (Mψ + Mg) (φ i + u i) (φ i + u i))) -
            ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
              (M one one - Mm one one + 2 * (Mψ + Mg) one one)) ≤
        (3 * (τ * X ^ 2 + α * Y ^ 2) + I.eps2 t) * t ^ 2 + (b3 * Y + I.eps3 t) * t ^ 3 +
          I.Q t * t ^ 4 := by
  dsimp only
  intro hBc hA hBb h3d h4
  have hC := hcub ν Q₃ Q₁V Q₁E Pψ φh χ χt lam hInv t xh yh q hq Qa Qc Q1 u ψt
    hQaDir hQcDir hQ1Dir huDir hψDir
  exact TraceSourceForm.trace_source_form B μ D0 P M Mm Mψ Mg Mmψ I t lam ht hS hk1
    hlam0 hlam hMu Q1 Qh hQ1 hQh psi chi chiW hpsi hd hchi m psiF chiF hm hpsiF hchiF hchii hmass
    φ φh u one hD0 hM hMg heig hnorm horth Jψ Bψχ E hNK hJ hB hdpsi hrchi R L2 hR mE WhatE Lψ Lχ
    ψt χt hψ hχW hψt hχt hg0 hrW hrψ h16 he2 he3 h17 h18 Qa Qb Qc Rl Rr hP ha hb hc hl hmS
    hψS hmψS τ α X Y hsecond β ys hQa hcross hq2 _ _ b3 xh yh hBc hA hb3 hBb hY hYy hunit hC
    h3d h4

run_cmd do
  for n in [``cubicTri, ``cubicTri_isTri, ``CubicInvariant, ``invariant_cubic_scaled, ``hcub,
      ``trace_source_form_from_cubic] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print axioms cubicTri
#print axioms cubicTri_isTri
#print axioms CubicInvariant
#print axioms invariant_cubic_scaled
#print axioms hcub
#print axioms trace_source_form_from_cubic

end Bolza.TraceCubicRealize
