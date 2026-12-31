/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinDirection
import Bolza.KYBall.JoinBeta

noncomputable section

namespace Bolza.KYBall.JoinLeading

open GluedCurve MeasureTheory WPNativeBolzaEvaluation Budgets
open scoped BigOperators InnerProductSpace ENNReal

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G

/-- The scalar product of the two literal columns in KY. -/
def columnPair (P : Inputs.Frame G A) (i j : Fin 3) (p : Space) : ℝ :=
  2 * Inputs.gradPair G (P.phi i) (P.phi j) p + 3 * (P.phi i p * P.phi j p)

def unmarkedMoment (P : Inputs.Frame G A) (i j : Fin 3) : ℝ :=
  ∫ p, Inputs.S G p * columnPair P i j p ∂μ

def roundMoment (P : Inputs.Frame G A) (a b i j : Fin 3) : ℝ :=
  ∫ p, Inputs.S G p * round p a * round p b * columnPair P i j p ∂μ

def coordinatePair (x y : Triple) (a b : Fin 3) : ℝ :=
  x a * x b + y a * y b

private theorem integral_weighted (M : Mat) (f : Fin 3 → Fin 3 → Space → ℝ)
    (hf : ∀ i j, Integrable (f i j) μ) :
    (∫ p, ∑ i, ∑ j, M i j * f i j p ∂μ) =
      ∑ i, ∑ j, M i j * (∫ p, f i j p ∂μ) := by
  rw [integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => (hf i j).const_mul (M i j)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hf i j).const_mul (M i j))]
  simp only [integral_const_mul]

private theorem combine_entries (P : Inputs.Frame G A) (x y e : Triple) (t : ℝ)
    (he : ∀ i j, Integrable
      (fun p => Surface.w G x y p * Inputs.gradPair G (P.phi i) (P.phi j) p) μ)
    (hm : ∀ i j, Integrable (fun p => Surface.w G x y p * (P.phi i p * P.phi j p)) μ)
    (hf : ∀ i j, Integrable (fun p => P.phi i p * P.phi j p) μ) :
    energyLeading P x y e + massLeading P x y e t =
      ∑ i, ∑ j, W e i j * ((∫ p, Surface.w G x y p * columnPair P i j p ∂μ) -
        (3 * (t ^ 2 / (4 * Real.pi))) * (∫ p, P.phi i p * P.phi j p ∂μ)) := by
  let a := t ^ 2 / (4 * Real.pi)
  have hEnergy :
      energyLeading P x y e = 2 * ∑ i, ∑ j, W e i j *
        (∫ p, Surface.w G x y p * Inputs.gradPair G (P.phi i) (P.phi j) p ∂μ) := by
    unfold energyLeading
    apply congrArg (fun z : ℝ => 2 * z)
    calc
      _ = ∫ p, ∑ i, ∑ j, W e i j *
          (Surface.w G x y p * Inputs.gradPair G (P.phi i) (P.phi j) p) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun p => by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := integral_weighted _ _ he
  have hMass :
      massLeading P x y e t = 3 * ∑ i, ∑ j, W e i j *
        (∫ p, (Surface.w G x y p - a) * (P.phi i p * P.phi j p) ∂μ) := by
    unfold massLeading phiSquare quad w0
    apply congrArg (fun z : ℝ => 3 * z)
    calc
      _ = ∫ p, ∑ i, ∑ j, W e i j *
          ((Surface.w G x y p - a) * (P.phi i p * P.phi j p)) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun p => by
          simp only [Finset.mul_sum, a]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := integral_weighted _ _ fun i j =>
        ((hm i j).sub ((hf i j).const_mul a)).congr (ae_of_all _ fun p => by
          simp only [Pi.sub_apply]
          ring)
  rw [hEnergy, hMass]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hcenter : (∫ p, (Surface.w G x y p - a) * (P.phi i p * P.phi j p) ∂μ) =
      (∫ p, Surface.w G x y p * (P.phi i p * P.phi j p) ∂μ) -
        a * (∫ p, P.phi i p * P.phi j p ∂μ) := by
    simp_rw [sub_mul]
    rw [integral_sub (hm i j) ((hf i j).const_mul a), integral_const_mul]
  have hcolumn :
      (∫ p, Surface.w G x y p * columnPair P i j p ∂μ) =
        2 * (∫ p, Surface.w G x y p * Inputs.gradPair G (P.phi i) (P.phi j) p ∂μ) +
        3 * (∫ p, Surface.w G x y p * (P.phi i p * P.phi j p) ∂μ) := by
    have hfun : (fun p => Surface.w G x y p * columnPair P i j p) =
        fun p => 2 * (Surface.w G x y p * Inputs.gradPair G (P.phi i) (P.phi j) p) +
          3 * (Surface.w G x y p * (P.phi i p * P.phi j p)) := by
      funext p
      unfold columnPair
      ring
    rw [hfun, integral_add ((he i j).const_mul 2) ((hm i j).const_mul 3)]
    simp only [integral_const_mul]
  rw [hcenter, hcolumn]
  change _ = W e i j * (_ - (3 * a) * _)
  ring

/-- Directional moments attached to the scalar product in KY.
The antipodal reflection, the even sign changes and the coordinate permutations
supply these integrals on the native reference measure. -/
structure DirectionalMoments (P : Inputs.Frame G A) : Prop where
  traceUnmarked : (∑ i, unmarkedMoment P i i) = 3 * leading P
  offUnmarked : ∀ i j, i ≠ j → unmarkedMoment P i j = 0
  traceRound : ∀ a b, (∑ i, roundMoment P a b i i) = if a = b then leading P else 0
  offRound : ∀ i j, i ≠ j → ∀ a b, roundMoment P a b i j =
    if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then -beta P else 0

private theorem sum_at_pair (u : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    (∑ a : Fin 3, ∑ b : Fin 3, if a = i ∧ b = j then u a b else 0) = u i j := by
  calc
    _ = ∑ a : Fin 3, if a = i then u a j else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a = i
      · subst a
        simp [Finset.sum_ite_eq]
      · simp [ha]
    _ = _ := by simp [Finset.sum_ite_eq]

private theorem matching_pairs (x y : Triple) (i j : Fin 3) (hij : i ≠ j) (f : ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, coordinatePair x y a b *
      (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then f else 0)) =
      2 * coordinatePair x y i j * f := by
  have hsym : coordinatePair x y j i = coordinatePair x y i j := by
    unfold coordinatePair
    ring
  calc
    _ = ∑ a : Fin 3, ∑ b : Fin 3,
        ((if a = i ∧ b = j then coordinatePair x y a b * f else 0) +
          (if a = j ∧ b = i then coordinatePair x y a b * f else 0)) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : a = i
      · have haj : a ≠ j := fun h => hij (ha.symm.trans h)
        simp [ha, haj, hij, mul_ite]
      · simp [ha, mul_ite]
    _ = _ := by
      simp only [Finset.sum_add_distrib, sum_at_pair, hsym]
      ring

private theorem subtract_mean (e : Triple) (t : ℝ) :
    (∑ i, ∑ j, W e i j * ((3 * (t ^ 2 / (4 * Real.pi))) *
      (if i = j then 1 else 0))) = (9 / (4 * Real.pi)) * t ^ 2 := by
  let z := 3 * (t ^ 2 / (4 * Real.pi))
  change (∑ i, ∑ j, W e i j * (z * (if i = j then 1 else 0))) = _
  calc
    _ = ∑ i, W e i i * z := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    _ = (W e).trace * z := by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
    _ = _ := by
      rw [JoinWeightCoordinates.trace_eq]
      dsimp only [z]
      ring

private theorem weighted_entries (P : Inputs.Frame G A) (x y e : Triple)
    (m : Mat) (hs : ∀ i j, m i j =
      (TraceQuadSlot.sq x + TraceQuadSlot.sq y) / 2 * unmarkedMoment P i j -
        (∑ a, ∑ b, coordinatePair x y a b * roundMoment P a b i j) / 2)
    (hM : DirectionalMoments P) :
    (∑ i, ∑ j, W e i j * m i j) =
      leading P * (TraceQuadSlot.sq x + TraceQuadSlot.sq y) +
        beta P * (quad (U e) x + quad (U e) y) := by
  have hdiag : ∑ i, m i i = leading P * (TraceQuadSlot.sq x + TraceQuadSlot.sq y) := by
    simp only [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    rw [hM.traceUnmarked, Finset.sum_comm]
    have hswap :
        (∑ a, ∑ i, ∑ b, coordinatePair x y a b * roundMoment P a b i i) =
        ∑ a, ∑ b, coordinatePair x y a b * (∑ i, roundMoment P a b i i) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    rw [hswap]
    simp only [hM.traceRound, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hsumdiag : (∑ a : Fin 3, coordinatePair x y a a * leading P) =
        (TraceQuadSlot.sq x + TraceQuadSlot.sq y) * leading P := by
      rw [← Finset.sum_mul]
      simp only [coordinatePair, TraceQuadSlot.sq, Finset.sum_add_distrib, pow_two]
    rw [hsumdiag]
    ring
  have hoff (i j : Fin 3) (hij : i ≠ j) : m i j = beta P * coordinatePair x y i j := by
    rw [hs, hM.offUnmarked i j hij, mul_zero]
    simp only [hM.offRound i j hij]
    rw [matching_pairs x y i j hij]
    ring
  have hU (i j : Fin 3) : U e i j * m i j =
      U e i j * (beta P * coordinatePair x y i j) := by
    by_cases hij : i = j
    · subst j
      fin_cases i <;> simp [U, O, Matrix.smul_apply]
    · rw [hoff i j hij]
  simp only [W, Matrix.add_apply, add_mul, Finset.sum_add_distrib, hU,
    Matrix.one_apply, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, hdiag]
  congr 1
  simp only [quad, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    unfold coordinatePair
    ring

private theorem weight_average (x y : Triple) (p : Space) :
    (Surface.w G x y p + Surface.w G (-x) y p) / 2 =
      Inputs.S G p * (TraceQuadSlot.sq x + TraceQuadSlot.sq y -
        ∑ a, ∑ b, coordinatePair x y a b * round p a * round p b) / 2 := by
  let a := HarmonicBasis.directionCoefficient G x p
  let b := HarmonicBasis.directionCoefficient G y p
  have hn : HarmonicBasis.directionCoefficient G (-x) p = -a := by
    simp only [HarmonicBasis.directionCoefficient, Pi.neg_apply, Complex.ofReal_neg, neg_mul,
      Finset.sum_neg_distrib, a]
  have hs : -a + Complex.I * b = -(a - Complex.I * b) := by ring
  have hdot : (∑ i, ∑ j, coordinatePair x y i j * round p i * round p j) =
      dot x (round p) ^ 2 + dot y (round p) ^ 2 := by
    simp only [dot, coordinatePair, Fin.sum_univ_three]
    ring
  have hplus := norm_add_sq_real a (Complex.I * b)
  have hminus := norm_sub_sq_real a (Complex.I * b)
  rw [norm_mul, Complex.norm_I, one_mul] at hplus hminus
  have hx := JoinDirection.direction_square G x p
  have hy := JoinDirection.direction_square G y p
  change 2 * ‖a‖ ^ 2 = _ at hx
  change 2 * ‖b‖ ^ 2 = _ at hy
  unfold Surface.w
  rw [JoinDirection.direction_decomposition, JoinDirection.direction_decomposition, hn, hdot]
  change (‖a + Complex.I * b‖ ^ 2 + ‖-a + Complex.I * b‖ ^ 2) / 2 = _
  rw [hs, norm_neg]
  nlinarith only [hplus, hminus, hx, hy]

private theorem unweighted_mass (P : Inputs.Frame G A) (i j : Fin 3) :
    (∫ p, P.phi i p * P.phi j p ∂μ) = if i = j then 1 else 0 := by
  let u := Reference.value G A (Reference.lift G A (P.phi i) (P.smooth i))
  let v := Reference.value G A (Reference.lift G A (P.phi j) (P.smooth j))
  have h : inner ℝ u v = if i = j then 1 else 0 := orthonormal_iff_ite.mp P.ortho i j
  rw [L2.inner_def] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [T3AxialBaseline.liftSmooth_ae G A (P.phi i) (P.smooth i),
    T3AxialBaseline.liftSmooth_ae G A (P.phi j) (P.smooth j)] with p hp hq
  change u p = P.phi i p at hp
  change v p = P.phi j p at hq
  change P.phi i p * P.phi j p = inner ℝ (u p) (v p)
  rw [Real.inner_apply, hp, hq]

private theorem w_top (hS : S_B) (x y : Triple) :
    MemLp (Surface.w G x y) ∞ μ := by
  have hm : Measurable (Surface.w G x y) :=
    ((T3NativeAnalyticInputsBoundEq.measurable G x y).norm).pow_const 2
  apply memLp_top_of_bound hm.aestronglyMeasurable
    (T3NativeAnalyticInputsBoundEq.bound x y ^ 2)
  exact ae_of_all _ fun p => by
    unfold Surface.w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (T3NativeAnalyticInputsBoundEq.pointwise_bound hS G x y p) 2

private theorem weight_integrable {f g : Space → ℝ} (hf : MemLp f ∞ μ) (hg : Integrable g μ) :
    Integrable (fun p => f p * g p) μ :=
  hg.mul_of_top_right hf

private theorem direction_moments (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (hS : S_B) (x y : Triple) (i j : Fin 3)
    (hAntipodal : (∫ p, Surface.w G (-x) y p * columnPair P i j p ∂μ) =
      ∫ p, Surface.w G x y p * columnPair P i j p ∂μ) :
    (∫ p, Surface.w G x y p * columnPair P i j p ∂μ) =
      (TraceQuadSlot.sq x + TraceQuadSlot.sq y) / 2 * unmarkedMoment P i j -
        (∑ a, ∑ b, coordinatePair x y a b * roundMoment P a b i j) / 2 := by
  let f := columnPair P i j
  let M (a b : Fin 3) (p : Space) := Inputs.S G p * round p a * round p b * f p
  let q := TraceQuadSlot.sq x + TraceQuadSlot.sq y
  have hf : Integrable f μ := by
    exact ((JoinBeta.grad_integrable P i j).const_mul 2).add
      ((JoinFrameIntegrability.phi_mul_integrable P i j).const_mul 3)
  have hX := weight_integrable (w_top (G := G) hS x y) hf
  have hN := weight_integrable (w_top (G := G) hS (-x) y) hf
  have hS0 := weight_integrable (JoinBeta.S_top P inp) hf
  have hM (a b : Fin 3) : Integrable (M a b) μ := by
    refine (((hS0.mul_of_top_right (JoinBeta.round_top (G := G) a)).mul_of_top_right
      (JoinBeta.round_top (G := G) b))).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.mul_apply, M]
    ring
  have hSum : Integrable (fun p => ∑ a, ∑ b, coordinatePair x y a b * M a b p) μ :=
    integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => (hM a b).const_mul _
  change (∫ p, Surface.w G x y p * f p ∂μ) = _
  calc
    _ = ∫ p, (1 / 2 : ℝ) * (Surface.w G x y p * f p + Surface.w G (-x) y p * f p) ∂μ := by
      rw [integral_const_mul, integral_add hX hN, hAntipodal]
      ring
    _ = ∫ p, q / 2 * (Inputs.S G p * f p) -
        (1 / 2 : ℝ) * (∑ a, ∑ b, coordinatePair x y a b * M a b p) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        change (1 / 2 : ℝ) * (Surface.w G x y p * f p + Surface.w G (-x) y p * f p) =
          q / 2 * (Inputs.S G p * f p) -
            (1 / 2 : ℝ) * (∑ a, ∑ b, coordinatePair x y a b * M a b p)
        rw [← add_mul, ← mul_assoc]
        rw [show (1 / 2 : ℝ) * (Surface.w G x y p + Surface.w G (-x) y p) =
          (Surface.w G x y p + Surface.w G (-x) y p) / 2 by ring, weight_average]
        have hsum : (∑ a, ∑ b, coordinatePair x y a b * M a b p) =
            (Inputs.S G p * f p) *
              (∑ a, ∑ b, coordinatePair x y a b * round p a * round p b) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          unfold M
          ring
        rw [hsum]
        change _ = q / 2 * _ - _
        dsimp only [q]
        ring
    _ = _ := by
      rw [integral_sub (hS0.const_mul (q / 2)) (hSum.const_mul (1 / 2)),
        integral_const_mul, integral_const_mul, integral_weighted (coordinatePair x y) M hM]
      change q / 2 * unmarkedMoment P i j -
        1 / 2 * (∑ a, ∑ b, coordinatePair x y a b * roundMoment P a b i j) = _
      ring

/-- The KY weighted leading term on the literal trial columns. The directional moment assumptions
are the signed-permutation readouts; the antipodal equality cancels the mixed direction. -/
theorem weightedLeading_of_upstream (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (hS : S_B) (x y : Triple) (t : ℝ)
    (ht : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2)
    (hAntipodal : ∀ i j, (∫ p, Surface.w G (-x) y p * columnPair P i j p ∂μ) =
      ∫ p, Surface.w G x y p * columnPair P i j p ∂μ)
    (hMoments : DirectionalMoments P) :
    WeightedLeading P x y t := by
  intro e _
  have hW := w_top (G := G) hS x y
  have hPhi (i j : Fin 3) : Integrable (fun p => P.phi i p * P.phi j p) μ :=
    JoinFrameIntegrability.phi_mul_integrable P i j
  rw [combine_entries P x y e t
    (fun i j => weight_integrable hW (JoinBeta.grad_integrable P i j))
    (fun i j => weight_integrable hW (hPhi i j)) hPhi]
  simp only [unweighted_mass, mul_sub, Finset.sum_sub_distrib]
  rw [weighted_entries P x y e _ (fun i j =>
    direction_moments P inp hS x y i j (hAntipodal i j)) hMoments, subtract_mean, ht]
  ring

end Bolza.KYBall.JoinLeading
