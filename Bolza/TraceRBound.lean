/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.TraceBSplit
public import Bolza.FormRow16
public import Bolza.FormEpsTerms
public import Bolza.FormSchurMean

/-! The remainder terms of the trace numerator: rows 16–18, `ε₂'` and the `ε₃'` frame-weight term.

`TraceBSplit.trace_b_bound` leaves five remainder terms on the right side of `N ≤ …`. The term map
of `TraceSplit` sends them to accepted source-form bounds:

* `−2λE` (near-kernel remainder) → row 16, `FormRow16.row16_source`;
* `−2λ∑Mg(aᵢ)` (quadratic frame error in the mass) → `ε₂'`, `FormEpsTerms.eps2_term`;
* `−4λ∑Mg(aᵢ,φ̂ᵢ)` (`J_W_minus_What`) → second summand of `ε₃'`, `FormEpsTerms.eps3_second`;
* `−4λ∑Mg(aᵢ,uᵢ)` (corrector cross term) → row 17, `FormRow17.row17_source`;
* `λS` (Schur correction) → row 18, `FormSchurMean.row18_source`;

with `aᵢ = φᵢ − φ̂ᵢ`. Each link lemma states the trace term in the bilinear-form notation of
`TraceSplit` and takes the realization of that term in the setting of the row theorem as an
explicit equation (`hE`, `hreal`, `hnum`, `hden`). The row theorems keep all their hypotheses.

* `e_link`, `eps2_link`, `eps3_link`, `row17_link`, `row18_link`: one term each (upper bound).
* `trace_r_bound`: `trace_b_bound` with the five terms replaced by these bounds:
  `N ≤ ∑(D₀ − λM)(uᵢ) + ∑P(fᵢ) + λ∑(Mm − 2Mψ)(fᵢ) + 2λ∑Mmψ(f̂ᵢ) + 2λQ₁(ψ,χ_W)
       + t⁴(q₁₃ + … + q₁₈) + t²ε₂' + t³·e₃`, where `e₃` is the second summand of `ε₃'`.
  The five term bounds are hypotheses in exactly the conclusion forms of the link lemmas.

Not here: that the abstract forms, `E`, `g = wh − ψ`, the frame error and the Schur pairing are the
actual surface objects (the realization equations and the hypotheses of the row theorems); the
routing of the remaining lower-order terms (the grouped mass terms, `∑P(fᵢ)`, `∑(D₀ − λM)(uᵢ)`,
`2λQ₁(ψ,χ_W)`, the first summand of `ε₃'`) to the second- and third-order cancellations, the S22
quadratic slot and row 1; and all numerical values. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.TraceRBound
open MeasureTheory QuarticBudgetMonotone
open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Row 16: `−2λE ≤ t⁴ q₁₆(t)` for the near-kernel remainder
`E = ⟪χ, 𝒜⁻¹ψ⟫ − (⟪χ,ψ⟫ − ℬ(ψ,χ))`. -/
theorem e_link {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (I : Inputs) (t lam : ℝ) (ht : 0 < t) (hα : 0 < I.alpha t) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ I.Lam) (hS : 0 ≤ I.S)
    (D0 N : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hD : ∀ u, 0 ≤ D0 u u) (hN : ∀ u, 0 ≤ N u u)
    (ha0 : ∀ u, ⟪u, u⟫_ℝ = D0 u u + 2 * N u u)
    (B : W →L[ℝ] W →L[ℝ] ℝ) (hcoer : ∀ v, I.alpha t * ‖v‖ * ‖v‖ ≤ ⟪v, v⟫_ℝ + B v v)
    (hsym : ∀ v w, B v w = B w v) (hak : 0 ≤ I.ak t) (hCk : 0 ≤ I.Ck t)
    (hB : ∀ u v, |B u v| ≤ I.ak t * Real.sqrt (D0 u u) * Real.sqrt (D0 v v) +
      I.Ck t * Real.sqrt (N u u) * Real.sqrt (N v v))
    (χ ψ : W) (hload : ∀ v, |⟪ψ, v⟫_ℝ| ≤ (I.S * t ^ 2) * Real.sqrt (N v v))
    (hg : Real.sqrt (D0 χ χ) ≤ I.gchi t) (hn : Real.sqrt (N χ χ) ≤ I.nchi t) (E : ℝ)
    (hE : E = ⟪χ, (perturbedForm B (I.alpha t) hα hcoer).inverse ψ⟫_ℝ - (⟪χ, ψ⟫_ℝ - B ψ χ)) :
    -(2 * lam * E) ≤ t ^ 4 * Inputs.q I 15 t := by
  have h := FormRow16.row16_source I t ht hα (hlam0.trans hlam) hS D0 N hD hN ha0 B hcoer hsym
    hak hCk hB χ ψ hload hg hn
  rw [← hE] at h
  calc -(2 * lam * E) = 2 * lam * (-E) := by ring
    _ ≤ 2 * lam * |E| := mul_le_mul_of_nonneg_left (neg_le_abs E) (by positivity)
    _ ≤ 2 * I.Lam * |E| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ t ^ 4 * Inputs.q I 15 t := h

/-- `ε₂'`: `−2λ∑Mg(aᵢ) ≤ t² ε₂'(t)` with `Mg(aᵢ,aᵢ) = ∫ g aᵢ²`. -/
theorem eps2_link {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : Inputs) (t lam : ℝ) (ht : 0 < t) (hS : 0 < I.S) (hk1 : I.k t < 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam)
    (Mg : LinearMap.BilinForm ℝ V) (φ φh : Fin 3 → V) (a : Fin 3 → X → ℝ) (g : X → ℝ)
    (hreal : ∀ i, Mg (φ i - φh i) (φ i - φh i) = ∫ x, g x * a i x ^ 2 ∂μ)
    (hg : ∀ᵐ x ∂μ, |g x| ≤ I.bLog t + I.k t ^ 4 / 2)
    (ha : ∀ i, Integrable (fun x => a i x ^ 2) μ)
    (hA : ∑ i, ∫ x, a i x ^ 2 ∂μ ≤ I.etap ^ 2) :
    -(2 * lam * ∑ i, Mg (φ i - φh i) (φ i - φh i)) ≤ t ^ 2 * I.eps2 t := by
  have h := FormEpsTerms.eps2_term μ I t lam ht hS hk1 hlam0 hlam a g hg ha hA
  simp only [hreal]
  exact (neg_le_abs _).trans h

/-- `∫ (2s) g = 2 ∫ s g` (no integrability needed). -/
theorem integral_two_mul {X : Type*} [MeasurableSpace X] (μ : Measure X) (s g : X → ℝ) :
    ∫ x, (2 * s x) * g x ∂μ = 2 * ∫ x, s x * g x ∂μ := by
  have : (fun x => (2 * s x) * g x) = fun x => 2 * (s x * g x) := by
    funext x; ring
  rw [this, integral_const_mul]

/-- `ε₃'` (second summand): `−4λ∑Mg(aᵢ,φ̂ᵢ) ≤ t³ e₃` with `∑Mg(aᵢ,φ̂ᵢ) = ∫ (∑aᵢφ̂ᵢ) g`. -/
theorem eps3_link {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : Inputs) (t lam : ℝ) (ht : 0 < t)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (hP : 0 ≤ I.Pphi) (hη : 0 ≤ I.etap)
    (hJ : 0 ≤ I.p t / Real.sqrt (I.alpha t * I.beta t) + I.S ^ 3 * t / 2)
    (Mg : LinearMap.BilinForm ℝ V) (φ φh : Fin 3 → V)
    (a ph : Fin 3 → X → ℝ) (g : X → ℝ)
    (hreal : ∑ i, Mg (φ i - φh i) (φh i) = ∫ x, (∑ i, a i x * ph i x) * g x ∂μ)
    (hph : ∀ i, ∀ᵐ x ∂μ, ph i x ^ 2 ≤ I.Pphi)
    (ha : ∀ i, Integrable (fun x => a i x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hA : ∑ i, ∫ x, a i x ^ 2 ∂μ ≤ I.etap ^ 2)
    (hB : ∫ x, g x ^ 2 ∂μ ≤
      (t ^ 3 * (I.p t / Real.sqrt (I.alpha t * I.beta t) + I.S ^ 3 * t / 2)) ^ 2) :
    -(4 * lam * ∑ i, Mg (φ i - φh i) (φh i)) ≤
      t ^ 3 * (4 * I.Lam * I.etap * Real.sqrt (3 * I.Pphi) *
        (I.p t / Real.sqrt (I.alpha t * I.beta t) + I.S ^ 3 * t / 2)) := by
  have h := FormEpsTerms.eps3_second μ I t lam ht hlam0 hlam hP hη hJ a ph g hph ha hg hA hB
  rw [integral_two_mul] at h
  rw [hreal]
  have e : -(4 * lam * ∫ x, (∑ i, a i x * ph i x) * g x ∂μ) =
      -(2 * lam * (2 * ∫ x, (∑ i, a i x * ph i x) * g x ∂μ)) := by ring
  rw [e]
  exact (neg_le_abs _).trans h

/-- Row 17: `−4λ∑Mg(aᵢ,uᵢ) ≤ t⁴ q₁₇(t)` with `∑Mg(aᵢ,uᵢ) = ∫ (∑aᵢuᵢ) g`. -/
theorem row17_link {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : Inputs) (t lam : ℝ) (ht : 0 < t) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ I.Lam) (hUu : 0 ≤ I.Uu) (hη : 0 ≤ I.etap) (hJ : 0 ≤ I.J0 t)
    (Mg : LinearMap.BilinForm ℝ V) (φ φh u : Fin 3 → V)
    (a uf : Fin 3 → X → ℝ) (g : X → ℝ)
    (hreal : ∑ i, Mg (φ i - φh i) (u i) = ∫ x, (∑ i, a i x * uf i x) * g x ∂μ)
    (hu : ∀ᵐ x ∂μ, ∑ i, uf i x ^ 2 ≤ I.Uu * t ^ 2)
    (ha : ∀ i, Integrable (fun x => a i x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hA : ∑ i, ∫ x, a i x ^ 2 ∂μ ≤ I.etap ^ 2) (hB : ∫ x, g x ^ 2 ∂μ ≤ (t ^ 3 * I.J0 t) ^ 2) :
    -(4 * lam * ∑ i, Mg (φ i - φh i) (u i)) ≤ t ^ 4 * Inputs.q I 16 t := by
  have h := FormRow17.row17_source μ I t lam ht hlam0 hlam hUu hη hJ a uf g hu ha hg hA hB
  rw [integral_two_mul] at h
  rw [hreal]
  have e : -(4 * lam * ∫ x, (∑ i, a i x * uf i x) * g x ∂μ) =
      -(2 * lam * (2 * ∫ x, (∑ i, a i x * uf i x) * g x ∂μ)) := by ring
  rw [e]
  exact (neg_le_abs _).trans h

/-- Row 18: the Schur term `λ∑ Mρ(1,fᵢ)²/Mρ(1,1) ≤ t⁴ q₁₈(t)`, `Mρ = M − Mm + 2(Mψ + Mg)`, with
the numerators and the denominator realized as the pairings of `FormSchurMean.row18_source`. -/
theorem row18_link {Vh H : Type*} [NormedAddCommGroup Vh] [InnerProductSpace ℝ Vh]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (I : Inputs) (t : ℝ) (ht : 0 < t) (hk1 : I.k t < 1)
    (hS : 0 < I.S) (hell : 0 ≤ I.ell0) (hdpsi : 0 ≤ I.dpsi) (hπ : t ^ 2 < 4 * Real.pi)
    (ι : Vh →L[ℝ] H) (hι : ∀ v, 2 * ‖ι v‖ ^ 2 ≤ ‖v‖ ^ 2) (MmH : H →L[ℝ] H)
    (hK : ∀ x, ‖MmH x‖ ≤ I.k t ^ 2 * ‖x‖) (A : Vh →L[ℝ] Vh →L[ℝ] ℝ)
    (hα : ∀ v, I.alpha t * ‖v‖ ^ 2 ≤ A v v) (hβ : ∀ v, I.beta t * ‖ι v‖ ^ 2 ≤ A v v)
    (hθ : ∀ u v, |A u v - ⟪u, v⟫_ℝ| ≤ I.theta t * ‖u‖ * ‖v‖)
    (oneH m : H) (hone : MmH oneH = m) (hm : ‖m‖ ≤ I.S * t ^ 2) (ψ h : Vh)
    (hψ : ∀ v, ⟪ψ, v⟫_ℝ = ⟪m, ι v⟫_ℝ) (hh : ∀ v, A h v = ⟪m, ι v⟫_ℝ) (ψt : H)
    (hψt : ‖(2 : ℝ) • ψt - m‖ ≤ I.ell0 * t ^ 2)
    (hres : ‖ι ψ - ψt‖ ≤ I.dpsi * t ^ 2 * Real.sqrt (4 * Real.pi))
    (fh : Fin 3 → Vh) (hf : ∀ i, ⟪oneH, ι (fh i)⟫_ℝ = 0)
    (hmass : ∑ i, ‖ι (fh i)‖ ^ 2 ≤ 3 + t ^ 2 * I.Mu) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ I.Lam) (Dρ : ℝ) (hDρ : 4 * Real.pi - t ^ 2 ≤ Dρ)
    (M Mm Mψ Mg : LinearMap.BilinForm ℝ V) (φ u : Fin 3 → V) (one : V)
    (hnum : ∀ i, M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i) =
      ⟪(oneH - MmH oneH) + (2 : ℝ) • (ι h - MmH (ι h)), ι (fh i)⟫_ℝ)
    (hden : M one one - Mm one one + 2 * (Mψ + Mg) one one = Dρ) :
    lam * ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
        (M one one - Mm one one + 2 * (Mψ + Mg) one one) ≤ t ^ 4 * Inputs.q I 17 t := by
  have h := FormSchurMean.row18_source I t ht hk1 hS hell hdpsi hπ ι hι MmH hK A hα hβ hθ oneH m
    hone hm ψ h hψ hh ψt hψt hres fh hf hmass lam hlam0 hlam Dρ hDρ
  rw [hden]
  simp only [hnum]
  rw [← Finset.sum_div, ← mul_div_assoc]
  exact h

/-- `trace_b_bound` with the five remainder terms bounded by rows 16–18, `ε₂'` and the second
summand `e₃` of `ε₃'`. The hypotheses `h16 h17 h18 he2 he3` are exactly the conclusions of
`e_link`, `row17_link`, `row18_link`, `eps2_link` and `eps3_link`. -/
theorem trace_r_bound {Ev : Type*} [AddCommGroup Ev] [Module ℝ Ev] (B : Ev →ₗ[ℝ] Ev →ₗ[ℝ] ℝ)
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D0 P M Mm Mψ Mg Mmψ : LinearMap.BilinForm ℝ V)
    (I : Inputs) (t lam : ℝ) (ht : 0 < t) (hS : 0 < I.S) (hk1 : I.S * t < 1)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ I.Lam) (hMu : 0 ≤ I.Mu)
    (Q1 Qh : Ev → Ev → ℝ)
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
    (hQ1add : Q1 psi chi = Q1 psi chiW + Q1 psi (chi - chiW))
    (hB : Bψχ = Q1 psi chi + Qh psi chi +
      ∫ x, (I.csT t * (1 - m x) - 2) * psiF x * chiF x ∂μ)
    (e3 : ℝ)
    (h16 : -(2 * lam * E) ≤ t ^ 4 * Inputs.q I 15 t)
    (he2 : -(2 * lam * ∑ i, Mg (φ i - φh i) (φ i - φh i)) ≤ t ^ 2 * I.eps2 t)
    (he3 : -(4 * lam * ∑ i, Mg (φ i - φh i) (φh i)) ≤ t ^ 3 * e3)
    (h17 : -(4 * lam * ∑ i, Mg (φ i - φh i) (u i)) ≤ t ^ 4 * Inputs.q I 16 t)
    (h18 : lam * ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
        (M one one - Mm one one + 2 * (Mψ + Mg) one one) ≤ t ^ 4 * Inputs.q I 17 t) :
    (∑ i, (D0 (φ i + u i) (φ i + u i) + P (φ i + u i) (φ i + u i))) -
        lam * ((∑ i, (M (φ i + u i) (φ i + u i) - Mm (φ i + u i) (φ i + u i) +
            2 * (Mψ + Mg) (φ i + u i) (φ i + u i))) -
          ∑ i, (M one (φ i + u i) - Mm one (φ i + u i) + 2 * (Mψ + Mg) one (φ i + u i)) ^ 2 /
            (M one one - Mm one one + 2 * (Mψ + Mg) one one)) ≤
      (∑ i, (D0 (u i) (u i) - lam * M (u i) (u i))) + (∑ i, P (φ i + u i) (φ i + u i)) +
        lam * (∑ i, (Mm (φ i + u i) (φ i + u i) - 2 * Mψ (φ i + u i) (φ i + u i))) +
        2 * lam * (∑ i, Mmψ (φh i + u i) (φh i + u i)) + 2 * lam * Q1 psi chiW +
        t ^ 4 * (Inputs.q I 12 t + Inputs.q I 13 t + Inputs.q I 14 t + Inputs.q I 15 t +
          Inputs.q I 16 t + Inputs.q I 17 t) +
        t ^ 2 * I.eps2 t + t ^ 3 * e3 := by
  have hb := TraceBSplit.trace_b_bound B μ D0 P M Mm Mψ Mg Mmψ I t lam ht hS hk1 hlam0 hlam hMu
    Q1 Qh hQ1 hQh psi chi chiW hpsi hd hchi m psiF chiF hm hpsiF hchiF hchii hmass φ φh u one
    hD0 hM hMg heig hnorm horth Jψ Bψχ E hNK hJ hQ1add hB
  linarith

end Bolza.TraceRBound

run_cmd do
  for n in [``Bolza.TraceRBound.e_link, ``Bolza.TraceRBound.eps2_link,
      ``Bolza.TraceRBound.integral_two_mul, ``Bolza.TraceRBound.eps3_link,
      ``Bolza.TraceRBound.row17_link, ``Bolza.TraceRBound.row18_link,
      ``Bolza.TraceRBound.trace_r_bound] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.TraceRBound.e_link
#print axioms Bolza.TraceRBound.eps2_link
#print axioms Bolza.TraceRBound.integral_two_mul
#print axioms Bolza.TraceRBound.eps3_link
#print axioms Bolza.TraceRBound.row17_link
#print axioms Bolza.TraceRBound.row18_link
#print axioms Bolza.TraceRBound.trace_r_bound
