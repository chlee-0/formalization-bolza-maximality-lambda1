/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.TraceQuadSlot

/-! The quadratic slot on the trace terms (algebraic level).

The second-order part of the trace on ONE frame is the O₂ group of `TracePSplit.p_split`,
`∑[Q₂(φᵢ) + 2Q₁(φᵢ,uᵢ)]`, plus the true M₂ slot `λ∑(Mm − 2Mψ)(φᵢ)` of
`TraceJGroup.group_split`, plus the base-corrector term `∑(D₀ − λM)(uᵢ)` of `trace_grouped`.
The mass weight of
the trace is `M − Mm + 2Mψ`, so its second-order coefficient is `M₂ = 2Mψ − Mm`.

* `quad_link`: with the realization equations `Q₂(φᵢ,φᵢ) = Q2ᵢ(ν q, ν q)`,
  `(Mm − 2Mψ)(φᵢ,φᵢ) = −M2ᵢ(ν q, ν q)`, `Q₁(φᵢ,uᵢ) = Q1(ν q)(φᵢ,uᵢ)`, `uᵢ = uL χ i q`
  (`uᵢ = −∑_v x_v χ_{vi}`) and `a = D₀ − λM`, that sum equals `dForm(q) + cForm(q)` exactly.
* `quad_link_bound`: the statement of `TraceQuadSlot.n2_physical` with these equations added:
  the second-order trace terms are `≤ 3t²(τX + αY)` with the FIXED gain `H_fr`.

The realization equations, the B.6 covariance (invariance hypotheses), the phase invariance and the
frozen-scale coefficient bounds stay hypotheses. Not here: their proof on the surface, the
substitution into the full trace bound, the cubic routing, and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.TraceQuadLink
open Bolza.TraceQuadSlot

variable {V Dir : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Dir] [Module ℝ Dir]

/-- The second-order trace terms on one frame are `dForm + cForm`. -/
theorem quad_link (ν : K →ₗ[ℝ] Dir) (Q2 M2 : Fin 3 → Dir →ₗ[ℝ] Dir →ₗ[ℝ] ℝ) (lam : ℝ)
    (Q1 : Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a : LinearMap.BilinForm ℝ V)
    (φ : Fin 3 → V) (χ : Fin 3 → Fin 3 → V) (q : K)
    (Q1f Q2f Mm Mψ D0 M : LinearMap.BilinForm ℝ V) (u : Fin 3 → V)
    (hQ2 : ∀ i, Q2f (φ i) (φ i) = Q2 i (ν q) (ν q))
    (hM2 : ∀ i, Mm (φ i) (φ i) - 2 * Mψ (φ i) (φ i) = -M2 i (ν q) (ν q))
    (hQ1 : ∀ i, Q1f (φ i) (u i) = Q1 (ν q) (φ i) (u i))
    (hu : ∀ i, u i = uL χ i q)
    (ha : ∀ x y, a x y = D0 x y - lam * M x y) :
    (∑ i, (Q2f (φ i) (φ i) + 2 * Q1f (φ i) (u i))) +
        lam * (∑ i, (Mm (φ i) (φ i) - 2 * Mψ (φ i) (φ i))) +
        (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i))) =
      dForm ν Q2 M2 lam q + cForm ν Q1 a φ χ q := by
  unfold dForm cForm
  simp only [hQ2, hM2, hQ1, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha, ← hu i]
  ring

/-- `n2_physical` on the trace terms: the second-order part is `≤ 3t²(τX + αY)`. -/
theorem quad_link_bound (ν : K →ₗ[ℝ] Dir) (Q2 M2 : Fin 3 → Dir →ₗ[ℝ] Dir →ₗ[ℝ] ℝ) (lam : ℝ)
    (Q1 : Dir →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a : LinearMap.BilinForm ℝ V)
    (φ : Fin 3 → V) (χ : Fin 3 → Fin 3 → V)
    (ε ε' : Fin 3 → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (hε' : ∀ i, ε' i ^ 2 = 1)
    (hd01 : ∀ v, dForm ν Q2 M2 lam (sflip s01 v) = dForm ν Q2 M2 lam v)
    (hd02 : ∀ v, dForm ν Q2 M2 lam (sflip s02 v) = dForm ν Q2 M2 lam v)
    (hda : ∀ v, dForm ν Q2 M2 lam (anti v) = dForm ν Q2 M2 lam v)
    (hdr : ∀ v, dForm ν Q2 M2 lam (rot ε ε' v) = dForm ν Q2 M2 lam v)
    (hph : ∀ v, dForm ν Q2 M2 lam (phase v) = dForm ν Q2 M2 lam v)
    (hc01 : ∀ v, cForm ν Q1 a φ χ (sflip s01 v) = cForm ν Q1 a φ χ v)
    (hc02 : ∀ v, cForm ν Q1 a φ χ (sflip s02 v) = cForm ν Q1 a φ χ v)
    (hca : ∀ v, cForm ν Q1 a φ χ (anti v) = cForm ν Q1 a φ χ v)
    (hcr : ∀ v, cForm ν Q1 a φ χ (rot ε ε' v) = cForm ν Q1 a φ χ v)
    (W t τ α : ℝ) (q : K) (hW : 0 < W) (ht : t ^ 2 = 2 * W * (TraceQuadSlot.sq q.1 + TraceQuadSlot.sq q.2)) (htp : 0 < t ^ 2)
    (hτ : ((∑ k, dForm ν Q2 M2 lam (e k, 0)) - Hfr ν Q1 a φ χ) / (18 * W) ≤ τ)
    (hα : (∑ k, dForm ν Q2 M2 lam (e k, 0)) / (18 * W) ≤ α) 
    (Q1f Q2f Mm Mψ D0 M : LinearMap.BilinForm ℝ V) (u : Fin 3 → V)
    (hQ2 : ∀ i, Q2f (φ i) (φ i) = Q2 i (ν q) (ν q))
    (hM2 : ∀ i, Mm (φ i) (φ i) - 2 * Mψ (φ i) (φ i) = -M2 i (ν q) (ν q))
    (hQ1 : ∀ i, Q1f (φ i) (u i) = Q1 (ν q) (φ i) (u i))
    (hu : ∀ i, u i = uL χ i q)
    (ha : ∀ x y, a x y = D0 x y - lam * M x y) :
    (∑ i, (Q2f (φ i) (φ i) + 2 * Q1f (φ i) (u i))) +
        lam * (∑ i, (Mm (φ i) (φ i) - 2 * Mψ (φ i) (φ i))) +
        (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i))) ≤
      3 * t ^ 2 * (τ * (2 * W * TraceQuadSlot.sq q.1 / t ^ 2) + α * (2 * W * TraceQuadSlot.sq q.2 / t ^ 2))
    := by
  rw [quad_link ν Q2 M2 lam Q1 a φ χ q Q1f Q2f Mm Mψ D0 M u hQ2 hM2 hQ1 hu ha]
  exact n2_physical ν Q2 M2 lam Q1 a φ χ ε ε' hε hε' hd01 hd02 hda hdr hph hc01 hc02 hca hcr W t τ α q hW ht htp hτ hα
end Bolza.TraceQuadLink

run_cmd do
  for n in [``Bolza.TraceQuadLink.quad_link, ``Bolza.TraceQuadLink.quad_link_bound] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TraceQuadLink.quad_link
#print axioms Bolza.TraceQuadLink.quad_link_bound
