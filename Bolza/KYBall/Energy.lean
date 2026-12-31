/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EnergyMemberIdentity
import Bolza.KYBall.EnergyMemberCubic
import Bolza.KYBall.EnergyMemberForms
import Bolza.KYBall.EnergyDirection

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.Energy

open MeasureTheory GluedCurve WPNativeBolzaEvaluation NativeRegionTwoFamily EnergyIntegral
  EnergyIntegrability EnergySymmetry EnergyMemberIdentity
open scoped BigOperators

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
  {x y e : Fin 3 → ℝ} {t : ℝ} {hS : S_B}
  {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1} {m : MemberCover G x y hS hs}

local notation "vol" => BolzaSpectralInput.nativeVolume G

private theorem length_eq (e : Fin 3 → ℝ) : Weights.length e = Budgets.euclideanNorm e := by
  unfold Budgets.euclideanNorm TraceQuadSlot.sq
  rw [← Weights.length_sq]
  exact (Real.sqrt_sq (show 0 ≤ Weights.length e from norm_nonneg _)).symm

private theorem weight_psd (he : Budgets.euclideanNorm e ≤ 1) : (Budgets.W e).PosSemidef :=
  WeightBounds.W_posSemidef e ((length_eq e).trans_le he)

private theorem height_nonneg (he : Budgets.euclideanNorm e ≤ 1) : 0 ≤ Budgets.h x e := by
  have hq : dotProduct x ((Weights.U e).mulVec x) = Budgets.quad (Budgets.U e) x := by
    change dotProduct x ((Weights.U e).mulVec x) = Budgets.quad (Weights.U e) x
    simp only [Budgets.quad, dotProduct, Matrix.mulVec, Finset.mul_sum, Fin.sum_univ_three]
    ring
  have hx : Weights.length x ^ 2 = TraceQuadSlot.sq x := Weights.length_sq x
  have ub := (abs_le.mp (WeightBounds.abs_U_quadratic_le e x)).2
  rw [hq, length_eq e] at ub
  have hscale := mul_le_mul_of_nonneg_right he (sq_nonneg (Weights.length x))
  rw [one_mul] at hscale
  rw [Budgets.h, ← hx]
  linarith only [ub, hscale, sq_nonneg (Weights.length x)]

private theorem zero_weight : Budgets.W 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Budgets.W, Budgets.U, Budgets.O]

private theorem zero_height (x : Fin 3 → ℝ) : Budgets.h x 0 = TraceQuadSlot.sq x := by
  have hU : Budgets.U 0 = 0 := by
    have h := zero_weight
    unfold Budgets.W at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  simp [Budgets.h, Budgets.quad, hU]

private theorem gradNorm (hS : S_B) (P : Inputs.Frame G A) (hG : Gram P x y)
    (D : Reference.H1 G A →ₗ[ℝ] (Space → ℂ))
    (hB : ∀ f g, Reference.energy G A f g = ∫ p, base (D f p) (D g p) ∂vol)
    (hYa : ∀ i, D (EnergyFrame.corrector P x i) =ᵐ[vol] EnergyFrame.Y P x i)
    (hX : ∀ i, MemLp (EnergyFrame.X P i) 2 vol)
    (hY : ∀ i, MemLp (EnergyFrame.Y P x i) 2 vol) :
    let Z := fun i p => EnergyFrame.Y P x i p + act (ν G x y p) (EnergyFrame.X P i p)
    pairing vol (Budgets.W e) (fun _ => base) Z Z =
      Budgets.energyLeading P x y e / 2 + (Inputs.HZ P 0 - Inputs.bZ P 0) * Budgets.h x e := by
  have hm := (T3NativeAnalyticInputsBoundEq.measurable G x y).aestronglyMeasurable (μ := vol)
  have hk0 : 0 ≤ Statement.k G x y := ENNReal.toReal_nonneg
  dsimp only
  rw [EnergyReduction.corrected_weighted _ _ _ _ _ hk0 hm (Statement.ae_le_k G hS x y) hX hY,
    base_pair _ D hB _ _ _ _ hYa hYa]
  have hsym := lin_swap (G := G) (Budgets.W e) (Weights.W_isHermitian e) (ν G x y)
    (EnergyFrame.Y P x) (EnergyFrame.X P)
  rw [hsym, leading_pair P hk0 hS hX]
  have hEnergy := hG.energy e
  unfold WeightedTrace.pair at hEnergy
  rw [hEnergy]
  linarith only [hG.mixed e]

private theorem leading_zero (P : Inputs.Frame G A) (hC : Cancellation P x y t) :
    Budgets.energyLeading P x y 0 = Inputs.D P * t ^ 2 := by
  unfold Budgets.energyLeading
  rw [zero_weight]
  have h := hC.squared
  change (∫ p, Surface.w G x y p * (∑ i, Inputs.gradPair G (P.phi i) (P.phi i) p) ∂vol) = _ at h
  have hf (p : Space) : (∑ i, ∑ j, (1 : Weight) i j *
      Inputs.gradPair G (P.phi i) (P.phi j) p) =
      ∑ i, Inputs.gradPair G (P.phi i) (P.phi i) p := by
    classical
    exact Finset.sum_congr rfl fun i _ => by simp [Matrix.one_apply, eq_comm]
  simp_rw [hf]
  rw [h]
  ring

/-- Scalar regrouping from the inverse-coefficient bound to the assembled KY energy bound. -/
private theorem assemble_bound {k tr invPair normPair cubic leading H N b lam h floor cost : ℝ}
    (hInv : (1 - k ^ 2) * invPair ≤ normPair + cubic)
    (hNorm : normPair = leading / 2 + (H - b) * h)
    (hHeight : floor * h ≤ (2 * b - H + lam * N - k ^ 2 * (H + lam * N)) * h)
    (hCubic : 2 * cubic ≤ cost) :
    (1 - k ^ 2) * (tr + 2 * invPair - (H + lam * N) * h) ≤
      (1 - k ^ 2) * tr + leading - floor * h + cost := by
  calc
    _ = (1 - k ^ 2) * tr + 2 * ((1 - k ^ 2) * invPair) - (1 - k ^ 2) * (H + lam * N) * h :=
      by ring
    _ ≤ (1 - k ^ 2) * tr + 2 * (normPair + cubic) - (1 - k ^ 2) * (H + lam * N) * h :=
      sub_le_sub_right (add_le_add_right (mul_le_mul_of_nonneg_left hInv (by norm_num)) _) _
    _ = (1 - k ^ 2) * tr + leading -
        (2 * b - H + lam * N - k ^ 2 * (H + lam * N)) * h + 2 * cubic := by
      rw [hNorm]
      ring
    _ ≤ _ := add_le_add (sub_le_sub_left hHeight _) hCubic

private theorem inner_inequality (hS : S_B) (P : Inputs.Frame G A) (hP : Inputs.Bounds P)
    (hC : Cancellation P x y t) (hDir : Direction G x y t)
    (he : Budgets.euclideanNorm e ≤ 1)
    (ht : t ≤ 0.3) (htotal : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2)
    (hkt : Statement.k G x y ≤ 0.535 * t)
    (hX : ∀ i, MemLp (EnergyFrame.X P i) 2 vol)
    (hY : ∀ i, MemLp (EnergyFrame.Y P x i) 2 vol)
    (Q : ℝ)
    (hId : let Z := fun i p => EnergyFrame.Y P x i p + act (ν G x y p) (EnergyFrame.X P i p)
      Q = Budgets.traceB P x y e + 2 * pairing vol (Budgets.W e) (fun p => inv (ν G x y p)) Z Z -
        (Inputs.HZ P 0 + BolzaSpectralInput.lambdaB G A * Inputs.NZ P 0) * Budgets.h x e)
    (hN : ∀ a : Fin 3 → ℝ,
      let Z := fun i p => EnergyFrame.Y P x i p + act (ν G x y p) (EnergyFrame.X P i p)
      pairing vol (Budgets.W a) (fun _ => base) Z Z =
        Budgets.energyLeading P x y a / 2 + (Inputs.HZ P 0 - Inputs.bZ P 0) * Budgets.h x a) :
    Budgets.c G x y * Q ≤ Budgets.c G x y * Budgets.traceB P x y e +
      Budgets.energyLeading P x y e - (2.218 - 1.17 * t ^ 2) * Budgets.h x e +
      (0.35 * Budgets.euclideanNorm y + 0.59 * Budgets.euclideanNorm e) * t ^ 2 := by
  let k := Statement.k G x y
  let δ := Budgets.euclideanNorm e
  let Z := fun i p => EnergyFrame.Y P x i p + act (ν G x y p) (EnergyFrame.X P i p)
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  have hk1 : k < 1 := by linarith only [ht, hkt]
  have hm := (T3NativeAnalyticInputsBoundEq.measurable G x y).aestronglyMeasurable (μ := vol)
  have ha := Statement.ae_le_k G hS x y
  have hZ (i : Fin 3) := corrected_memLp hm ha (hX i) (hY i)
  have hInv := EnergyReduction.inverse_weighted (Budgets.W e) (weight_psd he)
    (ν G x y) Z k hk0 hk1 hm ha hZ
  have hU := EnergyReduction.unweight_cubic e (ν G x y) Z k hm ha hZ
  rw [length_eq] at hU
  have hCubic := EnergyMemberCubic.cubic_bound P hP hS hDir hC hX hY
  have hn := hN 0
  change pairing vol (Budgets.W 0) (fun _ => base) Z Z = _ at hn
  rw [zero_weight, zero_height, leading_zero P hC] at hn
  have hx : 0 ≤ TraceQuadSlot.sq x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hy : 0 ≤ TraceQuadSlot.sq y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnr : pairing vol 1 (fun _ => base) Z Z ≤ 1.82 * t ^ 2 := by
    rw [hn, add_comm]
    exact EnergyMargins.corrected_norm hx (by linarith only [htotal, hy])
      (hP.correctorEnergy 0) (hP.mixed 0) hP.energy
  have hCost := EnergyMargins.removal_cost ht hkt hk0 (show 0 ≤ δ from Real.sqrt_nonneg _) hnr
  have hBracket := EnergyMargins.bracket G A hk0 hkt (hP.correctorEnergy 0)
    (hP.correctorMass 0).1 (hP.correctorMass 0).2 (hP.mixed 0)
  have hHeight := mul_le_mul_of_nonneg_right hBracket.le (height_nonneg (x := x) he)
  let cubicPlain := pairing vol 1 (fun p => lin (ν G x y p)) Z Z
  let cubicWeighted := pairing vol (Budgets.W e) (fun p => lin (ν G x y p)) Z Z
  let normPlain := pairing vol 1 (fun _ => base) Z Z
  change cubicWeighted ≤ cubicPlain + k * δ * normPlain at hU
  change 2 * cubicPlain ≤ 0.35 * Budgets.euclideanNorm y * t ^ 2 at hCubic
  change 2 * (k * δ * normPlain) ≤ 0.59 * δ * t ^ 2 at hCost
  have hCubicWeighted : 2 * cubicWeighted ≤
      (0.35 * Budgets.euclideanNorm y + 0.59 * δ) * t ^ 2 := by
    calc
      _ ≤ 2 * (cubicPlain + k * δ * normPlain) :=
        mul_le_mul_of_nonneg_left hU (by norm_num)
      _ = 2 * cubicPlain + 2 * (k * δ * normPlain) := mul_add _ _ _
      _ ≤ 0.35 * Budgets.euclideanNorm y * t ^ 2 + 0.59 * δ * t ^ 2 :=
        add_le_add hCubic hCost
      _ = _ := by ring
  have hne := hN e
  change pairing vol (Budgets.W e) (fun _ => base) Z Z = _ at hne
  change Q = Budgets.traceB P x y e +
      2 * pairing vol (Budgets.W e) (fun p => inv (ν G x y p)) Z Z -
        (Inputs.HZ P 0 + BolzaSpectralInput.lambdaB G A * Inputs.NZ P 0) * Budgets.h x e at hId
  unfold Budgets.c
  rw [hId]
  exact assemble_bound hInv hne hHeight hCubicWeighted

/-- K5 on the actual native member, with the integral symmetry and harmonic
direction readouts upstream. Its conclusion is the unchanged budget. -/
theorem innerEnergy_of_upstream (forms : Surface.Forms A m) (P : Inputs.Frame G A)
    (hP : Inputs.Bounds P) (ht : t ≤ 0.3)
    (htotal : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2)
    (hkt : Statement.k G x y ≤ 0.535 * t)
    (hG : Gram P x y) (hC : Cancellation P x y t) :
    Budgets.InnerEnergy forms P t := by
  obtain ⟨D, hD, hB, hQ, hSmooth⟩ := EnergyMemberForms.readouts forms
  obtain ⟨hXa, hYa⟩ := EnergyFrame.smooth_readouts P x D hSmooth
  have hX (i : Fin 3) := (memLp_congr_ae (hXa i)).mp (hD (EnergyFrame.phi P i))
  have hY (i : Fin 3) := (memLp_congr_ae (hYa i)).mp (hD (EnergyFrame.corrector P x i))
  intro e he
  exact inner_inequality hS P hP hC (EnergyDirection.direction P hP x y t htotal) he ht htotal hkt hX hY _
    (member_identity forms P hG D hB hQ hXa hYa hX hY)
    (fun a => gradNorm (e := a) hS P hG D hB hYa hX hY)

end Bolza.KYBall.Energy
