/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ConeCubicBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The source cone deficit at one trial vector and its radius test.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators

namespace Bolza.ConeAssembly

open ConePatternBounds ConeCubicBounds

/-- The scalar upper bound after division by the positive size. -/
def coneGate (rate : ℝ) (A₂ A₃ A₄ : ℝ → ℝ) (s : ℝ) : ℝ :=
  -rate + A₂ s * s + A₃ s * s ^ 2 + A₄ s * s ^ 3

/-- The endpoint comparison. The cutoff is needed to establish the
coefficient hypotheses for the source gate. -/
theorem cone_scalar (rate s r : ℝ) (A₂ A₃ A₄ : ℝ → ℝ)
    (hs : 0 < s) (hsr : s ≤ r)
    (h₂ : ∀ u ∈ Ioc 0 r, 0 ≤ A₂ u) (h₃ : ∀ u ∈ Ioc 0 r, 0 ≤ A₃ u)
    (h₄ : ∀ u ∈ Ioc 0 r, 0 ≤ A₄ u)
    (hm₂ : MonotoneOn A₂ (Ioc 0 r)) (hm₃ : MonotoneOn A₃ (Ioc 0 r))
    (hm₄ : MonotoneOn A₄ (Ioc 0 r)) (hgate : coneGate rate A₂ A₃ A₄ r < 0) :
    coneGate rate A₂ A₃ A₄ s < 0 := by
  have hsm : s ∈ Ioc 0 r := ⟨hs, hsr⟩
  have hrm : r ∈ Ioc 0 r := ⟨hs.trans_le hsr, le_rfl⟩
  have hstep₂ : A₂ s * s ≤ A₂ r * r := mul_le_mul (hm₂ hsm hrm hsr) hsr hs.le (h₂ r hrm)
  have hstep₃ : A₃ s * s ^ 2 ≤ A₃ r * r ^ 2 :=
    mul_le_mul (hm₃ hsm hrm hsr) (pow_le_pow_left₀ hs.le hsr 2) (sq_nonneg s) (h₃ r hrm)
  have hstep₄ : A₄ s * s ^ 3 ≤ A₄ r * r ^ 3 :=
    mul_le_mul (hm₄ hsm hrm hsr) (pow_le_pow_left₀ hs.le hsr 3)
      (pow_nonneg hs.le 3) (h₄ r hrm)
  exact (add_le_add (add_le_add (add_le_add le_rfl hstep₂) hstep₃) hstep₄).trans_lt hgate

/-- The source cone gate. `A₂` and `A₃` include the uniform frame errors.
The two quartic terms keep their different denominators. -/
def sourceGate (cB η A₂ A₃ S Λplus lam βb : ℝ) : ℝ → ℝ :=
  coneGate (cB * (η / √(1 + η ^ 2))) (fun _ => A₂) (fun _ => A₃)
    (fun u => 2 * S ^ 4 * Λplus / (1 - S * u) + lam * βb ^ 2 / (4 * Real.pi - u ^ 2))

private theorem source_gate_neg (cB η A₂ A₃ S Λplus lam βb s r : ℝ)
    (h₂ : 0 ≤ A₂) (h₃ : 0 ≤ A₃) (hS : 0 < S) (hUp : 0 ≤ Λplus) (hlam : 0 ≤ lam)
    (hs : 0 < s) (hsr : s ≤ r) (hr : r < 1 / S) (hArea : r ^ 2 < 4 * Real.pi)
    (hgate : sourceGate cB η A₂ A₃ S Λplus lam βb r < 0) :
    sourceGate cB η A₂ A₃ S Λplus lam βb s < 0 := by
  have hSr : S * r < 1 := by simpa only [mul_comm] using (lt_div_iff₀ hS).mp hr
  have hsmall (u : ℝ) (hu : u ∈ Ioc 0 r) : 0 < 1 - S * u :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left hu.2 hS.le).trans_lt hSr)
  have harea (u : ℝ) (hu : u ∈ Ioc 0 r) : 0 < 4 * Real.pi - u ^ 2 :=
    sub_pos.mpr ((pow_le_pow_left₀ hu.1.le hu.2 2).trans_lt hArea)
  have hR : 0 ≤ 2 * S ^ 4 * Λplus := by positivity
  have hM : 0 ≤ lam * βb ^ 2 := mul_nonneg hlam (sq_nonneg βb)
  unfold sourceGate at hgate ⊢
  refine cone_scalar _ s r _ _ _ hs hsr (fun _ _ => h₂) (fun _ _ => h₃) ?_
    monotoneOn_const monotoneOn_const ?_ hgate
  · intro u hu
    exact add_nonneg (div_nonneg hR (hsmall u hu).le) (div_nonneg hM (harea u hu).le)
  · intro u hu v hv huv
    exact add_le_add
      (div_le_div_of_nonneg_left hR (hsmall v hv)
        (sub_le_sub_left (mul_le_mul_of_nonneg_left huv hS.le) 1))
      (div_le_div_of_nonneg_left hM (harea v hv)
        (sub_le_sub_left (pow_le_pow_left₀ hu.1.le huv 2) (4 * Real.pi)))

private theorem sqNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

/-- The cone condition supplies the direction-independent first-order rate. -/
private theorem cone_y_lower (x y : Fin 3 → ℝ) (η s : ℝ)
    (hη : 0 ≤ η) (hs : 0 ≤ s) (hsize : s ^ 2 = sqNorm x + sqNorm y)
    (hcone : η * √(sqNorm x) ≤ √(sqNorm y)) :
    (η / √(1 + η ^ 2)) * s ≤ √(sqNorm y) := by
  have h1 : 0 < 1 + η ^ 2 := by positivity
  have hxy := pow_le_pow_left₀ (mul_nonneg hη (Real.sqrt_nonneg _)) hcone 2
  rw [mul_pow, Real.sq_sqrt (sqNorm_nonneg x), Real.sq_sqrt (sqNorm_nonneg y)] at hxy
  have hsq : η ^ 2 * s ^ 2 ≤ sqNorm y * (1 + η ^ 2) := by
    rw [hsize]
    nlinarith only [hxy]
  apply (sq_le_sq₀ (mul_nonneg (div_nonneg hη (Real.sqrt_nonneg _)) hs) (Real.sqrt_nonneg _)).mp
  calc
    _ = η ^ 2 * s ^ 2 / (1 + η ^ 2) := by rw [mul_pow, div_pow, Real.sq_sqrt h1.le]; ring
    _ ≤ sqNorm y := (div_le_iff₀ h1).mpr hsq
    _ = _ := (Real.sq_sqrt (sqNorm_nonneg y)).symm

/-- The cone deficit with an absolute bound on the mean of the same trial column. -/
theorem cone_assembly_of_mean_bound {V : Type*} (Φ : (Fin 3 → ℝ) → V) (x y e : Fin 3 → ℝ)
    (B Q₂m Q₃ : Fin 3 → Fin 3 → ℝ) (remainder mean : V → ℝ)
    (s r S cB η lam Λplus ΛA Λ₃ ε₂ ε₃ βb : ℝ)
    (a₂ b₂ c₂ a₃ b₃ c₃ d₃ h₃ : ℝ) (trial₂ trial₃ : ℝ)
    (hs : 0 < s) (hsr : s ≤ r) (hS : 0 < S) (hr : r < 1 / S)
    (hArea : r ^ 2 < 4 * Real.pi) (hsize : s ^ 2 = sqNorm x + sqNorm y)
    (he : sqNorm e = 1) (hη : 0 ≤ η) (hcone : η * √(sqNorm x) ≤ √(sqNorm y))
    (hcB : 0 ≤ cB) (hlam : 0 ≤ lam) (hUp : 0 ≤ Λplus)
    (hA₂ : 0 ≤ ΛA + ε₂) (hA₃ : 0 ≤ Λ₃ + ε₃)
    (hsplit : quadraticEval B e ≤ -cB * √(sqNorm y))
    (hQuadPattern : trial₂ = quadraticEval (quadraticMatrix a₂ b₂ c₂ (signedCycle x) +
      quadraticMatrix a₂ b₂ c₂ (signedCycle y)) e)
    (hQuadGap : 0 ≤ a₂ - b₂ - 2 * |c₂|) (hQuadCap : a₂ ≤ ΛA)
    (hQuadTransfer : quadraticEval Q₂m e ≤ trial₂ + ε₂ * s ^ 2)
    (hCubPattern : trial₃ = quadraticEval
      (cubicMatrix a₃ b₃ c₃ d₃ h₃ x y + cubicMatrix a₃ b₃ c₃ d₃ h₃ y y) e)
    (hc₃ : 0 < c₃) (hab₃ : 0 < a₃ - b₃ - c₃) (ha₃ : a₃ < 0)
    (hconc : 3 * (-(b₃ + c₃) - (-a₃)) < 2 * -(b₃ + c₃)) (hdh : 0 < d₃ + 2 * h₃)
    (hMixed : (max |d₃| |h₃| + 2 * |b₃|) / √3 ≤ 702 / 1000)
    (hPure : (d₃ + 2 * h₃ + 4 * (-(b₃ + c₃)) + 2 * (-a₃)) / (3 * √3) ≤ 231 / 1000)
    (hCubCap : (331 / 1000 : ℝ) ≤ Λ₃) (hCubTransfer : quadraticEval Q₃ e ≤ trial₃ + ε₃ * s ^ 3)
    (hmAbs : |mean (Φ e)| ≤ βb * s ^ 2)
    (hR₄ : remainder (Φ e) ≤ 2 * S ^ 4 * Λplus * s ^ 4 / (1 - S * s))
    (hgate : sourceGate cB η (ΛA + ε₂) (Λ₃ + ε₃) S Λplus lam βb r < 0) :
    quadraticEval B e + quadraticEval Q₂m e + quadraticEval Q₃ e + remainder (Φ e) +
        lam * (mean (Φ e)) ^ 2 / (4 * Real.pi - s ^ 2) < 0 := by
  have hsplit' : quadraticEval B e ≤ -(cB * (η / √(1 + η ^ 2))) * s :=
    hsplit.trans ((mul_le_mul_of_nonpos_left (cone_y_lower x y η s hη hs.le hsize hcone)
      (neg_nonpos.mpr hcB)).trans_eq (by ring))
  have hqTrial : trial₂ ≤ a₂ * s ^ 2 := by
    rw [hQuadPattern]
    simpa only [← hsize, he, mul_one] using quadratic_full a₂ b₂ c₂ x y e hQuadGap
  have hq : quadraticEval Q₂m e ≤ (ΛA + ε₂) * s ^ 2 := by
    linarith only [hQuadTransfer, hqTrial, mul_le_mul_of_nonneg_right hQuadCap (sq_nonneg s)]
  have hroot : √(sqNorm x + sqNorm y) = s := by rw [← hsize, Real.sqrt_sq hs.le]
  have hcTrial : trial₃ ≤ (331 / 1000) * s ^ 3 := by
    rw [hCubPattern]
    have hc := (le_abs_self _).trans (cone_cubic a₃ b₃ c₃ d₃ h₃ x y e hc₃ hab₃ ha₃ hconc hdh hMixed hPure)
    simpa only [hroot, he, mul_one] using hc
  have hc : quadraticEval Q₃ e ≤ (Λ₃ + ε₃) * s ^ 3 := by
    linarith only [hCubTransfer, hcTrial, mul_le_mul_of_nonneg_right hCubCap (pow_nonneg hs.le 3)]
  have hmSq : (mean (Φ e)) ^ 2 ≤ βb ^ 2 * s ^ 4 := by
    calc
      _ = |mean (Φ e)| ^ 2 := (sq_abs _).symm
      _ ≤ (βb * s ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmAbs 2
      _ = _ := by ring
  have hDen : 0 < 4 * Real.pi - s ^ 2 :=
    sub_pos.mpr ((pow_le_pow_left₀ hs.le hsr 2).trans_lt hArea)
  have hm : lam * (mean (Φ e)) ^ 2 / (4 * Real.pi - s ^ 2) ≤
      (lam * βb ^ 2 / (4 * Real.pi - s ^ 2)) * s ^ 4 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmSq hlam) hDen.le).trans_eq (by ring)
  have hR : remainder (Φ e) ≤ (2 * S ^ 4 * Λplus / (1 - S * s)) * s ^ 4 :=
    hR₄.trans_eq (by ring)
  have hg := source_gate_neg cB η (ΛA + ε₂) (Λ₃ + ε₃) S Λplus lam βb s r
    hA₂ hA₃ hS hUp hlam hs hsr hr hArea hgate
  calc
    _ ≤ -(cB * (η / √(1 + η ^ 2))) * s + (ΛA + ε₂) * s ^ 2 + (Λ₃ + ε₃) * s ^ 3 +
        (2 * S ^ 4 * Λplus / (1 - S * s)) * s ^ 4 + (lam * βb ^ 2 / (4 * Real.pi - s ^ 2)) * s ^ 4 :=
      add_le_add (add_le_add (add_le_add (add_le_add hsplit' hq) hc) hR) hm
    _ = s * sourceGate cB η (ΛA + ε₂) (Λ₃ + ε₃) S Λplus lam βb s := by
      unfold sourceGate coneGate
      ring
    _ < 0 := mul_neg_of_pos_of_neg hs hg

/-- The five source terms at the same `Ψ = Φ e`. The trial identifications
are separate from the transfer to the true frame. -/
theorem cone_assembly {V : Type*} (Φ : (Fin 3 → ℝ) → V) (x y e : Fin 3 → ℝ)
    (B Q₂m Q₃ : Fin 3 → Fin 3 → ℝ) (remainder mean : V → ℝ)
    (s r S cB η lam Λplus ΛA Λ₃ ε₂ ε₃ εmean βb : ℝ)
    (a₂ b₂ c₂ a₃ b₃ c₃ d₃ h₃ hmean : ℝ) (trial₂ trial₃ trialMean : ℝ)
    (hs : 0 < s) (hsr : s ≤ r) (hS : 0 < S) (hr : r < 1 / S)
    (hArea : r ^ 2 < 4 * Real.pi) (hsize : s ^ 2 = sqNorm x + sqNorm y)
    (he : sqNorm e = 1) (hη : 0 ≤ η) (hcone : η * √(sqNorm x) ≤ √(sqNorm y))
    (hcB : 0 ≤ cB) (hlam : 0 ≤ lam) (hUp : 0 ≤ Λplus)
    (hA₂ : 0 ≤ ΛA + ε₂) (hA₃ : 0 ≤ Λ₃ + ε₃)
    (hsplit : quadraticEval B e ≤ -cB * √(sqNorm y))
    (hQuadPattern : trial₂ = quadraticEval (quadraticMatrix a₂ b₂ c₂ (signedCycle x) +
      quadraticMatrix a₂ b₂ c₂ (signedCycle y)) e)
    (hQuadGap : 0 ≤ a₂ - b₂ - 2 * |c₂|) (hQuadCap : a₂ ≤ ΛA)
    (hQuadTransfer : quadraticEval Q₂m e ≤ trial₂ + ε₂ * s ^ 2)
    (hCubPattern : trial₃ = quadraticEval
      (cubicMatrix a₃ b₃ c₃ d₃ h₃ x y + cubicMatrix a₃ b₃ c₃ d₃ h₃ y y) e)
    (hc₃ : 0 < c₃) (hab₃ : 0 < a₃ - b₃ - c₃) (ha₃ : a₃ < 0)
    (hconc : 3 * (-(b₃ + c₃) - (-a₃)) < 2 * -(b₃ + c₃)) (hdh : 0 < d₃ + 2 * h₃)
    (hMixed : (max |d₃| |h₃| + 2 * |b₃|) / √3 ≤ 702 / 1000)
    (hPure : (d₃ + 2 * h₃ + 4 * (-(b₃ + c₃)) + 2 * (-a₃)) / (3 * √3) ≤ 231 / 1000)
    (hCubCap : (331 / 1000 : ℝ) ≤ Λ₃) (hCubTransfer : quadraticEval Q₃ e ≤ trial₃ + ε₃ * s ^ 3)
    (hMeanPattern : trialMean = dot (meanVector hmean x y) e)
    (hMeanCap : |hmean| ≤ 490 / 1000) (hβb : (490 / 1000 : ℝ) / 2 + εmean ≤ βb)
    (hMeanTransfer : |mean (Φ e) - trialMean| ≤ εmean * s ^ 2)
    (hR₄ : remainder (Φ e) ≤ 2 * S ^ 4 * Λplus * s ^ 4 / (1 - S * s))
    (hgate : sourceGate cB η (ΛA + ε₂) (Λ₃ + ε₃) S Λplus lam βb r < 0) :
    quadraticEval B e + quadraticEval Q₂m e + quadraticEval Q₃ e + remainder (Φ e) +
        lam * (mean (Φ e)) ^ 2 / (4 * Real.pi - s ^ 2) < 0 := by
  have hmTrial : |trialMean| ≤ (490 / 1000) / 2 * s ^ 2 := by
    obtain ⟨hp, hxy⟩ := mean_pattern hmean x y e
    rw [he, Real.sqrt_one, mul_one] at hp
    rw [← hsize] at hxy
    rw [hMeanPattern]
    exact hp.trans (hxy.trans (by linarith only [mul_le_mul_of_nonneg_right hMeanCap (sq_nonneg s)]))
  have hmTri : |mean (Φ e)| ≤ |mean (Φ e) - trialMean| + |trialMean| := by
    simpa only [sub_add_cancel] using abs_add_le (mean (Φ e) - trialMean) trialMean
  have hmAbs : |mean (Φ e)| ≤ βb * s ^ 2 := by
    linarith only [hmTri, hMeanTransfer, hmTrial, mul_le_mul_of_nonneg_right hβb (sq_nonneg s)]
  exact cone_assembly_of_mean_bound Φ x y e B Q₂m Q₃ remainder mean
    s r S cB η lam Λplus ΛA Λ₃ ε₂ ε₃ βb a₂ b₂ c₂ a₃ b₃ c₃ d₃ h₃ trial₂ trial₃
    hs hsr hS hr hArea hsize he hη hcone hcB hlam hUp hA₂ hA₃ hsplit
    hQuadPattern hQuadGap hQuadCap hQuadTransfer hCubPattern hc₃ hab₃ ha₃ hconc hdh
    hMixed hPure hCubCap hCubTransfer hmAbs hR₄ hgate

run_cmd do
  for n in [``coneGate, ``cone_scalar, ``sourceGate, ``cone_assembly_of_mean_bound, ``cone_assembly] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print axioms coneGate
#print axioms cone_scalar
#print axioms sourceGate
#print axioms cone_assembly_of_mean_bound
#print axioms cone_assembly

end Bolza.ConeAssembly
