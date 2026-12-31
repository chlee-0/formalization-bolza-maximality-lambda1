/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.TraceS23Subst
public import Bolza.TracePSplit
public import Bolza.TraceQuadLink

/-! The second-order slot in the trace bound (algebraic level, then one inequality).

`TraceS23Subst.trace_s23_eps3` bounds `N = tr K − λ tr G` by
`∑(D₀ − λM)(uᵢ) + ∑P(fᵢ) + λ∑(Mm − 2Mψ)(fᵢ) + 2λ∑Mmψ(f̂ᵢ) + 2λQ₁(ψ̃,χ̃) + t⁴(q₁₃ + … + q₁₈)
+ t²ε₂′ + t³(ε₃′ − F(2S³,0))`. This module regroups the first four terms by order on ONE frame
(`TracePSplit.p_split`, `TraceJGroup.group_split`) and puts the second-order part into one slot.

* `rhs_regroup` (exact, symmetric forms, `P = Q₁ + Q₂ + Q₃ + R₄^lead + R_rest`): the four terms
  equal `Second + O₁ + O₃ + 2λ∑(Mm − 2Mψ)(φᵢ,uᵢ) + O₄ + λ∑(Mm − 2Mψ)(uᵢ) + Trial`, where
  `Second = ∑[Q₂(φᵢ) + 2Q₁(φᵢ,uᵢ)] + λ∑(Mm − 2Mψ)(φᵢ) + ∑(D₀ − λM)(uᵢ)` is literally the left
  side of `TraceQuadLink.quad_link_bound` (with `Q2f = Q₂`, `Q1f = Q₁`), and
  `Trial = 2λ∑Mmψ(φ̂ᵢ) + 4λ∑Mmψ(φ̂ᵢ,uᵢ) + 2λ∑Mmψ(uᵢ)`.
* `trace_order_two`: with every hypothesis of `trace_s23_eps3` and ONE second-order premise
  `Second ≤ B₂` (supplied by `quad_link_bound` with `B₂ = 3t²(τX + αY)`),

      N ≤ B₂ + O₁ + O₃ + 2λ∑(Mm − 2Mψ)(φᵢ,uᵢ) + O₄ + λ∑(Mm − 2Mψ)(uᵢ) + Trial
          + 2λQ₁(ψ̃,χ̃) + t⁴(q₁₃ + … + q₁₈) + t²ε₂′ + t³(ε₃′ − F(2S³,0)).

* `second_from_quad`: `quad_link_bound` concludes exactly that premise.

Not here: the first-order cancellation `∑Q₁(φᵢ) = 0`, the cubic routing (O₃, the true mass cross
term, `2λQ₁(ψ̃,χ̃)`) to `b₃|ŷ|` and `F(2S³,0)`, the quartic routing of O₄, `λ∑(Mm − 2Mψ)(uᵢ)` and
Trial to `P₄` and rows 7–9, 11, 12, the surface identification of the forms, and all numerical
values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Bolza.TraceOrderTwo
open MeasureTheory QuarticBudgetMonotone
open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The four direct trace terms regrouped by order on one frame. -/
theorem rhs_regroup (D0 P M Mm Mψ Mmψ : LinearMap.BilinForm ℝ V) (lam : ℝ)
    (Qa Qb Qc Rl Rr : LinearMap.BilinForm ℝ V) (hP : P = Qa + Qb + Qc + Rl + Rr)
    (ha : ∀ x y, Qa x y = Qa y x) (hb : ∀ x y, Qb x y = Qb y x)
    (hc : ∀ x y, Qc x y = Qc y x) (hl : ∀ x y, Rl x y = Rl y x)
    (hmS : ∀ x y, Mm x y = Mm y x) (hψS : ∀ x y, Mψ x y = Mψ y x)
    (hmψS : ∀ x y, Mmψ x y = Mmψ y x)
    (φ φh u : Fin 3 → V) :
    (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i))) + (∑ i, P (φ i + u i) (φ i + u i)) +
        lam * (∑ i, (Mm (φ i + u i) (φ i + u i) - 2 * Mψ (φ i + u i) (φ i + u i))) +
        2 * lam * (∑ i, Mmψ (φh i + u i) (φh i + u i)) =
      ((∑ i, (Qb (φ i) (φ i) + 2 * Qa (φ i) (u i))) +
        lam * (∑ i, (Mm (φ i) (φ i) - 2 * Mψ (φ i) (φ i))) +
        (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i)))) +
        (∑ i, Qa (φ i) (φ i)) +
        ((∑ i, Qc (φh i) (φh i)) + (∑ i, (Qc (φ i) (φ i) - Qc (φh i) (φh i))) +
          (∑ i, (2 * Qb (φ i) (u i) + Qa (u i) (u i)))) +
        2 * lam * (∑ i, (Mm (φ i) (u i) - 2 * Mψ (φ i) (u i))) +
        ((∑ i, (Qb (u i) (u i) + 2 * Qc (φh i) (u i) + Rl (φh i) (φh i))) +
          2 * (∑ i, Qc (φ i - φh i) (u i)) +
          (∑ i, (Rl (φ i) (φ i) - Rl (φh i) (φh i))) +
          2 * (∑ i, Rl (φ i) (u i)) +
          (∑ i, Rl (u i) (u i)) +
          (∑ i, Rr (φ i + u i) (φ i + u i)) +
          (∑ i, Qc (u i) (u i))) +
        lam * (∑ i, (Mm (u i) (u i) - 2 * Mψ (u i) (u i))) +
        (2 * lam * (∑ i, Mmψ (φh i) (φh i)) + 4 * lam * (∑ i, Mmψ (φh i) (u i)) +
          2 * lam * (∑ i, Mmψ (u i) (u i))) := by
  have h1 := TracePSplit.p_split P Qa Qb Qc Rl Rr hP ha hb hc hl φ φh u
  have h2 := TraceJGroup.group_split Mm Mψ Mmψ hmS hψS hmψS lam φ φh u
  linear_combination h1 + h2

/-- `trace_s23_eps3` with the second-order part in one slot. -/
theorem trace_order_two {Ev : Type*} [AddCommGroup Ev] [Module ℝ Ev]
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
    (B2 : ℝ) (hsecond : (∑ i, (Qb (φ i) (φ i) + 2 * Qa (φ i) (u i))) +
        lam * (∑ i, (Mm (φ i) (φ i) - 2 * Mψ (φ i) (φ i))) +
        (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i))) ≤ B2) :
    (∑ i, (D0 (φ i + u i) (φ i + u i) + P (φ i + u i) (φ i + u i))) -
        lam * ((∑ i, (M (φ i + u i) (φ i + u i) - Mm (φ i + u i) (φ i + u i) +
            2 * (Mψ + Mg) (φ i + u i) (φ i + u i))) -
          ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
            (M one one - Mm one one + 2 * (Mψ + Mg) one one)) ≤
      B2 +
        (∑ i, Qa (φ i) (φ i)) +
        ((∑ i, Qc (φh i) (φh i)) + (∑ i, (Qc (φ i) (φ i) - Qc (φh i) (φh i))) +
          (∑ i, (2 * Qb (φ i) (u i) + Qa (u i) (u i)))) +
        2 * lam * (∑ i, (Mm (φ i) (u i) - 2 * Mψ (φ i) (u i))) +
        ((∑ i, (Qb (u i) (u i) + 2 * Qc (φh i) (u i) + Rl (φh i) (φh i))) +
          2 * (∑ i, Qc (φ i - φh i) (u i)) +
          (∑ i, (Rl (φ i) (φ i) - Rl (φh i) (φh i))) +
          2 * (∑ i, Rl (φ i) (u i)) +
          (∑ i, Rl (u i) (u i)) +
          (∑ i, Rr (φ i + u i) (φ i + u i)) +
          (∑ i, Qc (u i) (u i))) +
        lam * (∑ i, (Mm (u i) (u i) - 2 * Mψ (u i) (u i))) +
        (2 * lam * (∑ i, Mmψ (φh i) (φh i)) + 4 * lam * (∑ i, Mmψ (φh i) (u i)) +
          2 * lam * (∑ i, Mmψ (u i) (u i))) +
        2 * lam * Q1 ψt χt +
        t ^ 4 * (Inputs.q I 12 t + Inputs.q I 13 t + Inputs.q I 14 t + Inputs.q I 15 t +
          Inputs.q I 16 t + Inputs.q I 17 t) +
        t ^ 2 * I.eps2 t + t ^ 3 * (I.eps3 t - I.F (2 * I.S ^ 3) 0) := by
  have h := TraceS23Subst.trace_s23_eps3 B μ D0 P M Mm Mψ Mg Mmψ I t lam ht hS hk1 hlam0 hlam hMu Q1 Qh hQ1 hQh psi chi chiW hpsi hd hchi m psiF chiF hm hpsiF hchiF hchii hmass φ φh u one hD0 hM hMg heig hnorm horth Jψ Bψχ E hNK hJ hB hdpsi hrchi R L2 hR mE WhatE Lψ Lχ ψt χt hψ hχW hψt hχt hg0 hrW hrψ h16 he2 he3 h17 h18
  have e := rhs_regroup D0 P M Mm Mψ Mmψ lam Qa Qb Qc Rl Rr hP ha hb hc hl hmS hψS hmψS φ φh u
  linarith

/-- The premise `hsecond` is exactly the conclusion of `TraceQuadLink.quad_link_bound`. -/
theorem second_from_quad {Dir : Type*} [AddCommGroup Dir] [Module ℝ Dir]
    (ν : TraceQuadSlot.K →ₗ[ℝ] Dir) (Q2 M2 : Fin 3 → Dir →ₗ[ℝ] Dir →ₗ[ℝ] ℝ) (lam : ℝ)
    (Q1 : Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a : LinearMap.BilinForm ℝ V)
    (φ : Fin 3 → V) (χ : Fin 3 → Fin 3 → V)
    (ε ε' : Fin 3 → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (hε' : ∀ i, ε' i ^ 2 = 1)
    (hd01 : ∀ v, TraceQuadSlot.dForm ν Q2 M2 lam (TraceQuadSlot.sflip TraceQuadSlot.s01 v) =
      TraceQuadSlot.dForm ν Q2 M2 lam v)
    (hd02 : ∀ v, TraceQuadSlot.dForm ν Q2 M2 lam (TraceQuadSlot.sflip TraceQuadSlot.s02 v) =
      TraceQuadSlot.dForm ν Q2 M2 lam v)
    (hda : ∀ v, TraceQuadSlot.dForm ν Q2 M2 lam (TraceQuadSlot.anti v) =
      TraceQuadSlot.dForm ν Q2 M2 lam v)
    (hdr : ∀ v, TraceQuadSlot.dForm ν Q2 M2 lam (TraceQuadSlot.rot ε ε' v) =
      TraceQuadSlot.dForm ν Q2 M2 lam v)
    (hph : ∀ v, TraceQuadSlot.dForm ν Q2 M2 lam (TraceQuadSlot.phase v) =
      TraceQuadSlot.dForm ν Q2 M2 lam v)
    (hc01 : ∀ v, TraceQuadSlot.cForm ν Q1 a φ χ (TraceQuadSlot.sflip TraceQuadSlot.s01 v) =
      TraceQuadSlot.cForm ν Q1 a φ χ v)
    (hc02 : ∀ v, TraceQuadSlot.cForm ν Q1 a φ χ (TraceQuadSlot.sflip TraceQuadSlot.s02 v) =
      TraceQuadSlot.cForm ν Q1 a φ χ v)
    (hca : ∀ v, TraceQuadSlot.cForm ν Q1 a φ χ (TraceQuadSlot.anti v) =
      TraceQuadSlot.cForm ν Q1 a φ χ v)
    (hcr : ∀ v, TraceQuadSlot.cForm ν Q1 a φ χ (TraceQuadSlot.rot ε ε' v) =
      TraceQuadSlot.cForm ν Q1 a φ χ v)
    (W t τ α : ℝ) (q : TraceQuadSlot.K) (hW : 0 < W)
    (ht : t ^ 2 = 2 * W * (TraceQuadSlot.sq q.1 + TraceQuadSlot.sq q.2)) (htp : 0 < t ^ 2)
    (hτ : ((∑ k, TraceQuadSlot.dForm ν Q2 M2 lam (TraceQuadSlot.e k, 0)) -
      TraceQuadSlot.Hfr ν Q1 a φ χ) / (18 * W) ≤ τ)
    (hα : (∑ k, TraceQuadSlot.dForm ν Q2 M2 lam (TraceQuadSlot.e k, 0)) / (18 * W) ≤ α)
    (Qa Qb Mm Mψ D0 M : LinearMap.BilinForm ℝ V) (u : Fin 3 → V)
    (hQ2 : ∀ i, Qb (φ i) (φ i) = Q2 i (ν q) (ν q))
    (hM2 : ∀ i, Mm (φ i) (φ i) - 2 * Mψ (φ i) (φ i) = -M2 i (ν q) (ν q))
    (hQ1 : ∀ i, Qa (φ i) (u i) = Q1 (ν q) (φ i) (u i))
    (hu : ∀ i, u i = TraceQuadSlot.uL χ i q)
    (hadef : ∀ x y, a x y = D0 x y - lam * M x y) :
    (∑ i, (Qb (φ i) (φ i) + 2 * Qa (φ i) (u i))) +
        lam * (∑ i, (Mm (φ i) (φ i) - 2 * Mψ (φ i) (φ i))) +
        (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i))) ≤
      3 * t ^ 2 * (τ * (2 * W * TraceQuadSlot.sq q.1 / t ^ 2) +
        α * (2 * W * TraceQuadSlot.sq q.2 / t ^ 2)) :=
  TraceQuadLink.quad_link_bound ν Q2 M2 lam Q1 a φ χ ε ε' hε hε' hd01 hd02 hda hdr hph hc01 hc02
    hca hcr W t τ α q hW ht htp hτ hα Qa Qb Mm Mψ D0 M u hQ2 hM2 hQ1 hu hadef

end Bolza.TraceOrderTwo

run_cmd do
  for n in [``Bolza.TraceOrderTwo.rhs_regroup, ``Bolza.TraceOrderTwo.trace_order_two,
      ``Bolza.TraceOrderTwo.second_from_quad] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TraceOrderTwo.rhs_regroup
#print axioms Bolza.TraceOrderTwo.trace_order_two
#print axioms Bolza.TraceOrderTwo.second_from_quad
