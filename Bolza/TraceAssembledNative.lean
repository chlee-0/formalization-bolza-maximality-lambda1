/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.TraceSourceAssembled
public import Bolza.TraceScaled

/-! Region II trace in raw coordinates and at the native size. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TraceAssembledNative

open MeasureTheory QuarticBudgetMonotone TraceQuadSlot TraceCubicSlot TraceCubicRealize
open scoped BigOperators

section Scaling

variable {V Dir Ev : Type*}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup Dir] [Module ℝ Dir]
  [AddCommGroup Ev] [Module ℝ Ev]

theorem uL_scale (c : ℝ) (χ : Fin 3 → Fin 3 → V) (i : Fin 3) (q : K) :
    uL (fun v j => c • χ v j) i q = c • uL χ i q := by
  change (-(∑ v, q.1 v • (c • χ v i))) = c • (-(∑ v, q.1 v • χ v i))
  rw [smul_neg, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun v _ => smul_comm (q.1 v) c (χ v i)

theorem dForm_scale (c : ℝ) (ν : K →ₗ[ℝ] Dir)
    (Q2 M2 : Fin 3 → Dir →ₗ[ℝ] Dir →ₗ[ℝ] ℝ) (lam : ℝ) (q : K) :
    dForm (c • ν) Q2 M2 lam q = c ^ 2 * dForm ν Q2 M2 lam q := by
  simp only [dForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  ring

theorem cForm_scale (c : ℝ) (ν : K →ₗ[ℝ] Dir)
    (Q1 : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V) (a : LinearMap.BilinForm ℝ V)
    (F : Fin 3 → V) (χ : Fin 3 → Fin 3 → V) (q : K) :
    cForm (c • ν) Q1 a F (fun v j => c • χ v j) q = c ^ 2 * cForm ν Q1 a F χ q := by
  simp only [cForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [uL_scale, LinearMap.smul_apply, map_smul, smul_eq_mul]
  ring

theorem Hfr_scale (c : ℝ) (ν : K →ₗ[ℝ] Dir)
    (Q1 : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V) (a : LinearMap.BilinForm ℝ V)
    (F : Fin 3 → V) (χ : Fin 3 → Fin 3 → V) :
    Hfr (c • ν) Q1 a F (fun v j => c • χ v j) = c ^ 2 * Hfr ν Q1 a F χ := by
  simp only [Hfr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  ring

theorem cubic_scale (c : ℝ) (ν : K →ₗ[ℝ] Dir)
    (Q₃ : Dir →ₗ[ℝ] Dir →ₗ[ℝ] Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V)
    (Q₁V : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V)
    (Q₁E : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ Ev)
    (Pψ : K →ₗ[ℝ] K →ₗ[ℝ] Ev) (trial : Fin 3 → V)
    (χ : Fin 3 → Fin 3 → V) (χt : Ev) (lam : ℝ) (q : K) :
    cub (cubicTri (c • ν) Q₃ Q₁V Q₁E (c ^ 2 • Pψ) trial
      (fun v j => c • χ v j) χt lam) q =
      c ^ 3 * cub (cubicTri ν Q₃ Q₁V Q₁E Pψ trial χ χt lam) q := by
  simp only [cub, cubicTri]
  rw [mul_add, mul_add]
  congr 1
  · congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [uL_scale, LinearMap.smul_apply, map_smul, smul_eq_mul]
      ring
  · simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    ring

end Scaling

/-- Changing the quadratic coefficients by the inverse square of the
coordinate scale changes the slope denominator from 9 to `18 * Wraw`. -/
theorem slope_scale (Wraw n : ℝ) (hW : 0 < Wraw) :
    (Real.sqrt (2 * Wraw))⁻¹ ^ 2 * n / 9 = n / (18 * Wraw) := by
  rw [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Wraw)]
  field_simp [hW.ne']
  ring

variable {V Ev Ef Dir Space : Type*}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup Ev] [Module ℝ Ev]
  [AddCommGroup Ef] [Module ℝ Ef] [AddCommGroup Dir] [Module ℝ Dir]
  [MeasurableSpace Space]

/-- Raw coordinate and physical data shared by the source and native trace. -/
structure RawData (V Ev Ef Dir Space : Type*)
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Ev] [Module ℝ Ev]
    [AddCommGroup Ef] [Module ℝ Ef] [AddCommGroup Dir] [Module ℝ Dir]
    [MeasurableSpace Space] where
  μ : Measure Space
  B : LinearMap.BilinForm ℝ Ev
  D0 : LinearMap.BilinForm ℝ V
  P : LinearMap.BilinForm ℝ V
  M : LinearMap.BilinForm ℝ V
  Mm : LinearMap.BilinForm ℝ V
  Mψ : LinearMap.BilinForm ℝ V
  Mg : LinearMap.BilinForm ℝ V
  Mmψ : LinearMap.BilinForm ℝ V
  Mψbar : LinearMap.BilinForm ℝ V
  Mmψbar : LinearMap.BilinForm ℝ V
  Qb : LinearMap.BilinForm ℝ V
  Rl : LinearMap.BilinForm ℝ V
  Rr : LinearMap.BilinForm ℝ V
  I : Inputs
  t : ℝ
  lam : ℝ
  Wraw : ℝ
  basis : Fin 3 → V
  trial : Fin 3 → V
  φ0 : Fin 3 → V
  one : V
  ν : K →ₗ[ℝ] Dir
  χ : Fin 3 → Fin 3 → V
  xh : Fin 3 → ℝ
  yh : Fin 3 → ℝ
  Q2 : Fin 3 → Dir →ₗ[ℝ] Dir →ₗ[ℝ] ℝ
  M2 : Fin 3 → Dir →ₗ[ℝ] Dir →ₗ[ℝ] ℝ
  Q₃ : Dir →ₗ[ℝ] Dir →ₗ[ℝ] Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V
  Q₁V : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ V
  Q₁E : Dir →ₗ[ℝ] LinearMap.BilinForm ℝ Ev
  Pψ : K →ₗ[ℝ] K →ₗ[ℝ] Ev
  χt : Ev
  value : V → Space → ℝ
  valueE : Ev → Space → ℝ
  psi : Ev
  chi : Ev
  chiW : Ev
  m : Space → ℝ
  Qh : Ev → Ev → ℝ
  R : Ef →ₗ[ℝ] Ev
  L2 : Ef → ℝ
  mE : Ef
  WhatE : Ef
  Lψ : Ef
  Lχ : Ef
  Jψ : ℝ
  Bψχ : ℝ
  E : ℝ
  τ : ℝ
  α : ℝ
  b3 : ℝ
  β : ℝ
  mφ : ℝ
  ys : Octahedral.Triple
  ε : Fin 3 → ℝ
  ε' : Fin 3 → ℝ

namespace RawData

variable (D : RawData V Ev Ef Dir Space)

def κ : ℝ := Real.sqrt (2 * D.Wraw)
def qRaw : K := (D.t / D.κ) • ((D.xh, D.yh) : K)
def r (i : Fin 3) : V := FormTrialProjection.rem D.M D.basis (D.trial i)
def F (i : Fin 3) : V := TraceProjectionInputs.alignedFrame D.M D.basis D.trial i
def u (i : Fin 3) : V := uL D.χ i D.qRaw
def f (i : Fin 3) : V := D.F i + D.u i
def Qa : LinearMap.BilinForm ℝ V := D.Q₁V (D.ν D.qRaw)
def Qc : LinearMap.BilinForm ℝ V := D.Q₃ (D.ν D.qRaw) (D.ν D.qRaw) (D.ν D.qRaw)
def Q1 : LinearMap.BilinForm ℝ Ev := D.Q₁E (D.ν D.qRaw)
def ψt : Ev := D.Pψ D.qRaw D.qRaw
def psiF : Space → ℝ := D.valueE D.psi
def chiF : Space → ℝ := D.valueE D.chi
def ψbar : Space → ℝ := D.valueE D.ψt
def a : LinearMap.BilinForm ℝ V := D.D0 - D.lam • D.M
def C : K → ℝ := cub (cubicTri D.ν D.Q₃ D.Q₁V D.Q₁E D.Pψ D.trial D.χ D.χt D.lam)
def A : ℝ := D.C (0, fun _ => 1)
def Bc : ℝ := D.C (e 1 + e 2, e 0)
def X : ℝ := Real.sqrt (TraceQuadSlot.sq D.xh)
def Y : ℝ := Real.sqrt (TraceQuadSlot.sq D.yh)

end RawData

/-- The named source premises on one raw projected frame. All physical
estimates are measured at the source WP radius `D.t`. -/
structure RawPremises (D : RawData V Ev Ef Dir Space) : Prop where
  hW : 0 < D.Wraw
  ht : 0 < D.t
  hS : 0 < D.I.S
  hk1 : D.I.S * D.t < 1
  hlam0 : 0 ≤ D.lam
  hlam : D.lam ≤ D.I.Lam
  hMu : 0 ≤ D.I.Mu
  hDu : 0 ≤ D.I.Du
  hunit : TraceQuadSlot.sq D.xh + TraceQuadSlot.sq D.yh = 1
  hQ1 : ∀ f g, |D.Q1 f g| ≤ 2 * (D.I.S * D.t) *
      (Real.sqrt (D.B f f) * Real.sqrt (D.B g g))
  hQh : ∀ f g, |D.Qh f g| ≤ 2 * (D.I.S * D.t) ^ 2 / (1 - D.I.S * D.t) *
      (Real.sqrt (D.B f f) * Real.sqrt (D.B g g))
  hpsi : Real.sqrt (D.B D.psi D.psi) ≤ D.I.gpsi * D.t ^ 2
  hd : Real.sqrt (D.B (D.chi - D.chiW) (D.chi - D.chiW)) ≤ D.t * D.I.dW D.t / Real.sqrt 8
  hchi : Real.sqrt (D.B D.chi D.chi) ≤ D.I.gchi D.t
  hm : ∀ᵐ x ∂D.μ, 0 ≤ D.m x ∧ D.m x ≤ D.I.S ^ 2 * D.t ^ 2
  hpsiF : ∀ᵐ x ∂D.μ, 0 ≤ D.psiF x ∧ D.psiF x ≤ D.I.S ^ 2 * D.t ^ 2 / 2
  hchiF : ∀ᵐ x ∂D.μ, 0 ≤ D.chiF x
  hchii : Integrable D.chiF D.μ
  hmass : ∫ x, D.chiF x ∂D.μ ≤ (3 + D.t ^ 2 * D.I.Mu) / 2
  hD0 : ∀ x y, D.D0 x y = D.D0 y x
  hM : ∀ x y, D.M x y = D.M y x
  hMg : ∀ x y, D.Mg x y = D.Mg y x
  heig : ∀ i v, D.D0 (D.F i) v = D.lam * D.M (D.F i) v
  hnorm : ∀ i, D.M (D.F i) (D.F i) = 1
  horth : ∀ i, D.M (D.F i) (D.u i) = 0
  hNK : ∑ i, (D.Mψ + D.Mg) (D.trial i + D.u i) (D.trial i + D.u i) = D.Jψ - D.Bψχ + D.E
  hJ : D.Jψ = ∑ i, (D.Mψ (D.trial i + D.u i) (D.trial i + D.u i) -
    D.Mmψ (D.trial i + D.u i) (D.trial i + D.u i))
  hB : D.Bψχ = D.Q1 D.psi D.chi + D.Qh D.psi D.chi +
    ∫ x, (D.I.csT D.t * (1 - D.m x) - 2) * D.psiF x * D.chiF x ∂D.μ
  hdpsi : 0 ≤ D.I.dpsi
  hrchi : 0 ≤ D.I.rchi
  hR : ∀ v, Real.sqrt (D.B (D.R v) (D.R v)) ≤ D.L2 v / Real.sqrt 8
  hψ : D.psi = D.R D.mE
  hχW : D.chiW = D.R D.WhatE
  hψt : D.R D.Lψ = D.ψt
  hχt : D.R D.Lχ = D.χt
  hg0 : Real.sqrt (D.B D.χt D.χt) ≤ D.I.g0
  hrW : D.L2 (D.WhatE - D.Lχ) ≤ D.I.rchi * Real.sqrt (4 * Real.pi)
  hrψ : D.L2 (D.mE - D.Lψ) ≤ 2 * D.I.dpsi * D.t ^ 2 * Real.sqrt (4 * Real.pi)
  h16 : -(2 * D.lam * D.E) ≤ D.t ^ 4 * Inputs.q D.I 15 D.t
  he2 : -(2 * D.lam * ∑ i, D.Mg (D.F i - D.trial i) (D.F i - D.trial i)) ≤ D.t ^ 2 * D.I.eps2 D.t
  he3 : -(4 * D.lam * ∑ i, D.Mg (D.F i - D.trial i) (D.trial i)) ≤
    D.t ^ 3 * (4 * D.I.Lam * D.I.etap * Real.sqrt (3 * D.I.Pphi) *
      (D.I.p D.t / Real.sqrt (D.I.alpha D.t * D.I.beta D.t) + D.I.S ^ 3 * D.t / 2))
  h17 : -(4 * D.lam * ∑ i, D.Mg (D.F i - D.trial i) (D.u i)) ≤ D.t ^ 4 * Inputs.q D.I 16 D.t
  h18 : D.lam * ∑ i, (D.M D.one (D.F i + D.u i) - D.Mm D.one (D.F i + D.u i) +
        2 * (D.Mψ + D.Mg) D.one (D.F i + D.u i)) ^ 2 /
      (D.M D.one D.one - D.Mm D.one D.one + 2 * (D.Mψ + D.Mg) D.one D.one) ≤ D.t ^ 4 * Inputs.q D.I 17 D.t
  hP : D.P = D.Qa + D.Qb + D.Qc + D.Rl + D.Rr
  ha : ∀ x y, D.Qa x y = D.Qa y x
  hb : ∀ x y, D.Qb x y = D.Qb y x
  hc : ∀ x y, D.Qc x y = D.Qc y x
  hl : ∀ x y, D.Rl x y = D.Rl y x
  hmS : ∀ x y, D.Mm x y = D.Mm y x
  hψS : ∀ x y, D.Mψ x y = D.Mψ y x
  hmψS : ∀ x y, D.Mmψ x y = D.Mmψ y x
  hQa : ∀ i j, D.Qa (D.F i) (D.F j) = Octahedral.splitting D.β D.ys i j
  hcross : ∑ i, (D.Mm - 2 • D.Mψ) (D.F i) (D.u i) = 0
  hq2 : ∑ i, D.Qb (D.F i) (D.u i) = 0
  hInv : CubicInvariant D.C D.ε D.ε'
  hb3 : 0 ≤ D.b3
  hBc : 0 ≤ D.Bc
  hA : |D.A| ≤ 3 * D.Bc
  hBb : D.Bc ^ 2 ≤ 3 * (D.κ ^ 3 * D.b3) ^ 2
  hε : ∀ i, D.ε i ^ 2 = 1
  hε' : ∀ i, D.ε' i ^ 2 = 1
  hd01 : ∀ v, dForm D.ν D.Q2 D.M2 D.lam (sflip s01 v) = dForm D.ν D.Q2 D.M2 D.lam v
  hd02 : ∀ v, dForm D.ν D.Q2 D.M2 D.lam (sflip s02 v) = dForm D.ν D.Q2 D.M2 D.lam v
  hda : ∀ v, dForm D.ν D.Q2 D.M2 D.lam (anti v) = dForm D.ν D.Q2 D.M2 D.lam v
  hdr : ∀ v, dForm D.ν D.Q2 D.M2 D.lam (rot D.ε D.ε' v) = dForm D.ν D.Q2 D.M2 D.lam v
  hph : ∀ v, dForm D.ν D.Q2 D.M2 D.lam (phase v) = dForm D.ν D.Q2 D.M2 D.lam v
  hc01 : ∀ v, cForm D.ν D.Q₁V D.a D.F D.χ (sflip s01 v) = cForm D.ν D.Q₁V D.a D.F D.χ v
  hc02 : ∀ v, cForm D.ν D.Q₁V D.a D.F D.χ (sflip s02 v) = cForm D.ν D.Q₁V D.a D.F D.χ v
  hca : ∀ v, cForm D.ν D.Q₁V D.a D.F D.χ (anti v) = cForm D.ν D.Q₁V D.a D.F D.χ v
  hcr : ∀ v, cForm D.ν D.Q₁V D.a D.F D.χ (rot D.ε D.ε' v) = cForm D.ν D.Q₁V D.a D.F D.χ v
  hτ : ((∑ k, dForm D.ν D.Q2 D.M2 D.lam (e k, 0)) - Hfr D.ν D.Q₁V D.a D.F D.χ) / (18 * D.Wraw) ≤ D.τ
  hα : (∑ k, dForm D.ν D.Q2 D.M2 D.lam (e k, 0)) / (18 * D.Wraw) ≤ D.α
  hQ2 : ∀ i, D.Qb (D.F i) (D.F i) = D.Q2 i (D.ν D.qRaw) (D.ν D.qRaw)
  hM2 : ∀ i, D.Mm (D.F i) (D.F i) - 2 * D.Mψ (D.F i) (D.F i) = -D.M2 i (D.ν D.qRaw) (D.ν D.qRaw)
  hDpos : ∀ f, 0 ≤ D.D0 f f
  hMpos : ∀ f, 0 ≤ D.M f f
  hZ : 0 ≤ D.I.Z
  he : 0 ≤ D.I.e
  he1 : D.I.e ^ 2 < 1
  hQc : ∀ f g, |D.Qc f g| ≤ 2 * (D.I.S * D.t) ^ 3 *
      (Real.sqrt (D.D0 f f) * Real.sqrt (D.D0 g g))
  hDtrial : ∑ i, D.D0 (D.trial i) (D.trial i) ≤ D.I.Rphi
  hMtrial : ∑ i, D.M (D.trial i) (D.trial i) ≤ 3
  hDproj : ∑ i, D.D0 (FormTrialProjection.proj D.M D.basis (D.trial i))
      (FormTrialProjection.proj D.M D.basis (D.trial i)) ≤ D.I.Rphi
  hMproj : ∑ i, D.M (FormTrialProjection.proj D.M D.basis (D.trial i))
      (FormTrialProjection.proj D.M D.basis (D.trial i)) ≤ 3
  hDrem : ∑ i, D.D0 (D.r i) (D.r i) ≤ D.I.Z ^ 2
  hMrem : ∑ i, D.M (D.r i) (D.r i) ≤ D.I.e ^ 2
  hu : ∑ i, D.D0 (D.u i) (D.u i) ≤ D.I.Du * D.t ^ 2
  hframe : Real.sqrt (∑ i, D.D0 (D.F i - D.trial i) (D.F i - D.trial i)) ≤ D.I.dPhi
  hRl : ∀ f g, |D.Rl f g| ≤ 2 * (D.I.S * D.t) ^ 4 *
      (Real.sqrt (D.D0 f f) * Real.sqrt (D.D0 g g))
  hRr : ∀ f, |D.Rr f f| ≤ 2 * (D.I.S * D.t) ^ 5 / (1 - D.I.S * D.t) * D.D0 f f
  hmφ : 0 < D.mφ
  hnormalize : ∀ i, D.trial i = (1 / Real.sqrt D.mφ) • D.φ0 i
  hδ : |1 / D.mφ - 1| ≤ D.I.dm
  hδsqrt : |1 / Real.sqrt D.mφ - 1| ≤ D.I.dm
  hP0 : 0 ≤ D.I.P0
  hEraw : ∑ i, D.D0 (D.φ0 i) (D.φ0 i) ≤ (1 + D.I.dm) * D.I.Rphi
  hQraw : |(∑ i, D.Rl (D.φ0 i) (D.φ0 i)) + 2 * D.lam * ∑ i, D.Mmψbar (D.φ0 i) (D.φ0 i)| ≤
    D.t ^ 4 * (2 * D.I.S ^ 4 * (∑ i, D.D0 (D.φ0 i) (D.φ0 i)) +
      6 * D.I.Lam * (D.I.S ^ 2 / 2 + D.I.dpsi) * D.I.P0)
  hPφ : 0 ≤ D.I.Pphi
  hmi : Integrable D.m D.μ
  hmint : ∫ x, D.m x ∂D.μ = D.t ^ 2
  hbarrier : ∀ᵐ x ∂D.μ, |D.psiF x - D.ψbar x| ≤ D.I.dpsi * D.t ^ 2
  hu2 : ∀ i, Integrable (fun x => D.value (D.u i) x ^ 2) D.μ
  htrial2 : ∀ i, Integrable (fun x => D.value (D.trial i) x ^ 2) D.μ
  htrialSup : ∀ i, ∀ᵐ x ∂D.μ, D.value (D.trial i) x ^ 2 ≤ D.I.Pphi
  huMass : ∑ i, ∫ x, D.value (D.u i) x ^ 2 ∂D.μ ≤ D.I.Mu * D.t ^ 2
  htrialMass : ∑ i, ∫ x, D.value (D.trial i) x ^ 2 ∂D.μ ≤ 3
  hbarrierU : ∑ i, (D.Mψ (D.u i) (D.u i) - D.Mψbar (D.u i) (D.u i)) =
    ∑ i, ∫ x, D.value (D.u i) x ^ 2 * (D.psiF x - D.ψbar x) ∂D.μ
  hbarrierTrial : ∑ i, (D.Mmψ (D.trial i) (D.trial i) - D.Mmψbar (D.trial i) (D.trial i)) =
    ∑ i, ∫ x, D.m x * D.value (D.trial i) x ^ 2 * (D.psiF x - D.ψbar x) ∂D.μ
  hMmψCross : ∑ i, D.Mmψ (D.trial i) (D.u i) =
    ∫ x, D.m x * (∑ i, D.value (D.trial i) x * D.value (D.u i) x) * D.psiF x ∂D.μ
  hMmψU : ∑ i, D.Mmψ (D.u i) (D.u i) = ∑ i, ∫ x, D.m x * D.value (D.u i) x ^ 2 * D.psiF x ∂D.μ
  h1 : (∑ i, (D.Qb (D.u i) (D.u i) + 2 * D.Qc (D.φ0 i) (D.u i) + D.Rl (D.φ0 i) (D.φ0 i))) +
      D.lam * (∑ i, (D.Mm (D.u i) (D.u i) - 2 * D.Mψbar (D.u i) (D.u i))) +
      2 * D.lam * (∑ i, D.Mmψbar (D.φ0 i) (D.φ0 i)) ≤ D.t ^ 4 * D.I.P4

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8192 in
/-- Apply the assembled source trace to the raw maps at
`qRaw = (t / κ) • (xh, yh)`. The quadratic slopes are bounded using
`18 * Wraw`, and the cubic coefficients use the inverse cube of `κ`. -/
theorem assembled_raw (D : RawData V Ev Ef Dir Space) (h : RawPremises D) :
    (∑ i, (D.D0 (D.f i) (D.f i) + D.P (D.f i) (D.f i))) -
      D.lam * ((∑ i, (D.M (D.f i) (D.f i) - D.Mm (D.f i) (D.f i) +
          2 * (D.Mψ + D.Mg) (D.f i) (D.f i))) -
        ∑ i, (D.M D.one (D.f i) - D.Mm D.one (D.f i) + 2 * (D.Mψ + D.Mg) D.one (D.f i)) ^ 2 /
          (D.M D.one D.one - D.Mm D.one D.one + 2 * (D.Mψ + D.Mg) D.one D.one)) ≤
      (3 * (D.τ * D.X ^ 2 + D.α * D.Y ^ 2) + D.I.eps2 D.t) * D.t ^ 2 +
        (D.b3 * D.Y + D.I.eps3 D.t) * D.t ^ 3 + D.I.Q D.t * D.t ^ 4 := by
  let c := D.κ⁻¹
  let q : K := D.t • ((D.xh, D.yh) : K)
  have hκ : 0 < D.κ := Real.sqrt_pos.2 (mul_pos (by norm_num) h.hW)
  have hq : q = D.κ • D.qRaw := by
    rw [RawData.qRaw, smul_smul]
    dsimp only [q]
    congr 1
    field_simp [hκ.ne']
  have hν : (c • D.ν) q = D.ν D.qRaw := by
    rw [hq, LinearMap.smul_apply, map_smul, smul_smul]
    simp [c, hκ.ne']
  have hu (i : Fin 3) : uL (fun v j => c • D.χ v j) i q = D.u i := by
    rw [hq, uL_scale, map_smul, smul_smul]
    simp [c, hκ.ne', RawData.u]
  have hψ : (c ^ 2 • D.Pψ) q q = D.ψt := by
    have hs : D.κ * (D.κ * c ^ 2) = 1 := by
      dsimp only [c]
      field_simp [hκ.ne'] <;> ring
    rw [hq]
    simp only [LinearMap.smul_apply, map_smul, smul_smul, mul_assoc, hs, one_smul, RawData.ψt]
  have hC : cub (cubicTri (c • D.ν) D.Q₃ D.Q₁V D.Q₁E (c ^ 2 • D.Pψ) D.trial
      (fun v j => c • D.χ v j) D.χt D.lam) = fun v => c ^ 3 * D.C v :=
    funext (cubic_scale c D.ν D.Q₃ D.Q₁V D.Q₁E D.Pψ D.trial D.χ D.χt D.lam)
  have hInv : CubicInvariant (fun v => c ^ 3 * D.C v) D.ε D.ε' :=
    ⟨fun v => by rw [h.hInv.flip01], fun v => by rw [h.hInv.flip02],
      fun v => by rw [h.hInv.antipode], fun v => by rw [h.hInv.cycle], h.hInv.sign0, h.hInv.sign1⟩
  have hc : 0 ≤ c := inv_nonneg.2 hκ.le
  have hA : |c ^ 3 * D.A| ≤ 3 * (c ^ 3 * D.Bc) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hc 3)]
    calc
      c ^ 3 * |D.A| ≤ c ^ 3 * (3 * D.Bc) := mul_le_mul_of_nonneg_left h.hA (pow_nonneg hc 3)
      _ = _ := by ring
  have hBb : (c ^ 3 * D.Bc) ^ 2 ≤ 3 * D.b3 ^ 2 := calc
    (c ^ 3 * D.Bc) ^ 2 = c ^ 6 * D.Bc ^ 2 := by ring
    _ ≤ c ^ 6 * (3 * (D.κ ^ 3 * D.b3) ^ 2) := mul_le_mul_of_nonneg_left h.hBb (pow_nonneg hc 6)
    _ = _ := by
      dsimp only [c]
      field_simp [hκ.ne'] <;> ring
  have hs (n : ℝ) : c ^ 2 * n / 9 = n / (18 * D.Wraw) := slope_scale D.Wraw n h.hW
  have hτ : ((∑ k, c ^ 2 * dForm D.ν D.Q2 D.M2 D.lam (e k, 0)) -
      c ^ 2 * Hfr D.ν D.Q₁V D.a D.F D.χ) / 9 ≤ D.τ := by
    rw [← Finset.mul_sum, ← mul_sub, hs]
    exact h.hτ
  have hα : (∑ k, c ^ 2 * dForm D.ν D.Q2 D.M2 D.lam (e k, 0)) / 9 ≤ D.α := by
    rw [← Finset.mul_sum, hs]
    exact h.hα
  have htrace := TraceSourceAssembled.trace_source_form_assembled
    D.μ D.B D.D0 D.P D.M D.Mm D.Mψ D.Mg D.Mmψ D.Mψbar D.Mmψbar D.Qb D.Rl D.Rr
    D.I D.t D.lam h.ht h.hS h.hk1 h.hlam0 h.hlam h.hMu h.hDu D.basis D.trial D.φ0 D.one
    (c • D.ν) (fun v j => c • D.χ v j) D.xh D.yh h.hunit
    D.Q2 D.M2 D.Q₃ D.Q₁V D.Q₁E (c ^ 2 • D.Pψ) D.χt D.value D.valueE D.psi D.chi D.chiW D.m
    D.Qh D.R D.L2 D.mE D.WhatE D.Lψ D.Lχ D.Jψ D.Bψχ D.E D.τ D.α D.b3 D.β D.mφ D.ys D.ε D.ε'
  dsimp only [q] at hν hu hψ
  simp only [hν, hu, hψ, hC, dForm_scale, cForm_scale, Hfr_scale] at htrace
  exact htrace h.hQ1 h.hQh h.hpsi h.hd h.hchi h.hm h.hpsiF h.hchiF h.hchii h.hmass
    h.hD0 h.hM h.hMg h.heig h.hnorm h.horth h.hNK h.hJ h.hB h.hdpsi h.hrchi h.hR h.hψ h.hχW
    h.hψt h.hχt h.hg0 h.hrW h.hrψ h.h16 h.he2 h.he3 h.h17 h.h18 h.hP h.ha h.hb h.hc h.hl
    h.hmS h.hψS h.hmψS h.hQa h.hcross h.hq2 hInv h.hb3 (mul_nonneg (pow_nonneg hc 3) h.hBc) hA hBb
    h.hε h.hε'
    (fun v => congrArg (c ^ 2 * ·) (h.hd01 v)) (fun v => congrArg (c ^ 2 * ·) (h.hd02 v))
    (fun v => congrArg (c ^ 2 * ·) (h.hda v)) (fun v => congrArg (c ^ 2 * ·) (h.hdr v))
    (fun v => congrArg (c ^ 2 * ·) (h.hph v)) (fun v => congrArg (c ^ 2 * ·) (h.hc01 v))
    (fun v => congrArg (c ^ 2 * ·) (h.hc02 v)) (fun v => congrArg (c ^ 2 * ·) (h.hca v))
    (fun v => congrArg (c ^ 2 * ·) (h.hcr v)) hτ hα h.hQ2 h.hM2
    h.hDpos h.hMpos h.hZ h.he h.he1 h.hQc h.hDtrial h.hMtrial h.hDproj h.hMproj h.hDrem h.hMrem h.hu
    h.hframe h.hRl h.hRr h.hmφ h.hnormalize h.hδ h.hδsqrt h.hP0 h.hEraw h.hQraw h.hPφ h.hmi
    h.hmint h.hbarrier h.hu2 h.htrial2 h.htrialSup h.huMass h.htrialMass h.hbarrierU h.hbarrierTrial
    h.hMmψCross h.hMmψU h.h1

/-- Physical Schur trace on the same columns at the native size `tn`.
The source radius is `Real.sqrt w * tn`. -/
theorem assembled_scaled (D : RawData V Ev Ef Dir Space) (h : RawPremises D)
    (w tn : ℝ) (hw : 0 ≤ w) (ht : D.t = Real.sqrt w * tn)
    (K W₂ : LinearMap.BilinForm ℝ V) (hKs : ∀ x y, K x y = D.D0 x y + D.P x y)
    (hW₂s : ∀ x y, W₂ x y = D.M x y - D.Mm x y + 2 * (D.Mψ + D.Mg) x y) :
    ∑ i, (K (D.f i) (D.f i) - D.lam * (W₂ (D.f i) (D.f i) -
        W₂ D.one (D.f i) * W₂ D.one (D.f i) / W₂ D.one D.one)) ≤
      (3 * ((w * D.τ) * D.X ^ 2 + (w * D.α) * D.Y ^ 2) + w * D.I.eps2 (Real.sqrt w * tn)) * tn ^ 2 +
        ((Real.sqrt w ^ 3 * D.b3) * D.Y + Real.sqrt w ^ 3 * D.I.eps3 (Real.sqrt w * tn)) * tn ^ 3 +
        (w ^ 2 * D.I.Q (Real.sqrt w * tn)) * tn ^ 4 := by
  rw [CenteredTrace.source_lhs_eq K W₂ D.D0 D.P D.M D.Mm D.Mψ D.Mg D.one D.f D.lam hKs hW₂s,
    ← TraceScaled.scale_identity w D.τ D.α D.b3 D.X D.Y (D.I.eps2 (Real.sqrt w * tn))
      (D.I.eps3 (Real.sqrt w * tn)) (D.I.Q (Real.sqrt w * tn)) tn hw, ← ht]
  exact assembled_raw D h

run_cmd do
  for n in [``uL_scale, ``dForm_scale, ``cForm_scale, ``Hfr_scale, ``cubic_scale, ``slope_scale,
    ``assembled_raw, ``assembled_scaled] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print axioms uL_scale
#print axioms dForm_scale
#print axioms cForm_scale
#print axioms Hfr_scale
#print axioms cubic_scale
#print axioms slope_scale
#print axioms assembled_raw
#print axioms assembled_scaled

end Bolza.TraceAssembledNative
