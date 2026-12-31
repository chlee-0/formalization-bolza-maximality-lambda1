/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EnergySymmetry
import Bolza.KYBall.EnergyReduction
import Bolza.KYBall.EnergyTrialEnergy

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.EnergyMemberIdentity

open MeasureTheory GluedCurve WPNativeBolzaEvaluation NativeRegionTwoFamily
  EnergyIntegral EnergyIntegrability EnergySymmetry
open scoped BigOperators ComplexConjugate InnerProductSpace

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
  {x y e : Fin 3 → ℝ} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
  {m : MemberCover G x y hS hs}

local notation "vol" => BolzaSpectralInput.nativeVolume G

theorem trial_refMass (P : Inputs.Frame G A) (hG : Gram P x y) :
    Budgets.trialRefMass P x e =
      WeightedTrace.pair (Budgets.W e) (Reference.mass G A) (EnergyFrame.phi P) +
        Inputs.NZ P 0 * Budgets.h x e := by
  rw [← hG.mass e]
  unfold Budgets.trialRefMass WeightedTrace.pair
  have hz (i j : Fin 3) : Reference.mass G A (EnergyFrame.corrector P x i)
      (EnergyFrame.phi P j) = 0 := by
    change inner ℝ (Reference.value G A (EnergyFrame.corrector P x i))
      (Reference.value G A (EnergyFrame.phi P j)) = 0
    rw [real_inner_comm]
    exact hG.orthogonal j i
  simp only [EnergyFrame.trial_eq, map_add, LinearMap.add_apply, hG.orthogonal, hz,
    add_zero, zero_add, mul_add, Finset.sum_add_distrib]

theorem trace_pair (P : Inputs.Frame G A) :
    Budgets.traceB P x y e =
      2 * pairing vol (Budgets.W e) (fun p => lin (ν G x y p))
        (EnergyFrame.X P) (EnergyFrame.X P) := by
  unfold Budgets.traceB Budgets.B Inputs.Q1 FormPullback.variation pairing
  simp only [EnergyFrame.X, lin, integral_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem leading_density (P : Inputs.Frame G A) (p : Space) :
    Surface.w G x y p * (∑ i, ∑ j, Budgets.W e i j * Inputs.gradPair G (P.phi i) (P.phi j) p) =
      pairAt (Budgets.W e) (fun a b => ‖ν G x y p‖ ^ 2 * base a b)
        (fun i => EnergyFrame.X P i p) (fun i => EnergyFrame.X P i p) := by
  simp only [pairAt, Surface.w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change ‖ν G x y p‖ ^ 2 * (Budgets.W e i j * base (EnergyFrame.X P i p)
      (EnergyFrame.X P j p)) = Budgets.W e i j * (‖ν G x y p‖ ^ 2 *
        base (EnergyFrame.X P i p) (EnergyFrame.X P j p))
    exact mul_left_comm _ _ _

theorem leading_pair (P : Inputs.Frame G A) (hk0 : 0 ≤ Statement.k G x y)
    (hS : S_B) (hX : ∀ i, MemLp (EnergyFrame.X P i) 2 vol) :
    Budgets.energyLeading P x y e =
      2 * pairing vol (Budgets.W e) (fun p a b => ‖ν G x y p‖ ^ 2 * base a b)
        (EnergyFrame.X P) (EnergyFrame.X P) := by
  have hm : AEStronglyMeasurable (ν G x y) vol :=
    (T3NativeAnalyticInputsBoundEq.measurable G x y).aestronglyMeasurable (μ := vol)
  have hk : ∀ᵐ p ∂vol, ‖ν G x y p‖ ≤ Statement.k G x y := Statement.ae_le_k G hS x y
  have hInt (i j : Fin 3) : Integrable (fun p => ‖ν G x y p‖ ^ 2 *
      base (EnergyFrame.X P i p) (EnergyFrame.X P j p)) vol :=
    square_integrable hm hk0 hk (hX i) (hX j)
  have hReadout := pairing_integral vol (Budgets.W e)
    (fun p a b => ‖ν G x y p‖ ^ 2 * base a b) (EnergyFrame.X P) (EnergyFrame.X P) hInt
  unfold Budgets.energyLeading
  apply congrArg (fun value : ℝ => 2 * value)
  exact (integral_congr_ae (ae_of_all vol (leading_density (x := x) (y := y) (e := e) P))).trans
    hReadout.symm

theorem lin_swap (W : Weight) (hW : W.IsHermitian) (ν₀ : Space → ℂ)
    (a b : Fin 3 → Space → ℂ) :
    pairing vol W (fun p => lin (ν₀ p)) a b = pairing vol W (fun p => lin (ν₀ p)) b a := by
  unfold pairing
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hw : W j i = W i j := by
    have h := congrFun (congrFun hW i) j
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  rw [hw]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun p =>
    congrArg (fun r : ℂ => -4 * r.re) (mul_right_comm (ν₀ p) (a j p) (b i p)))

theorem base_pair (W : Weight) (D : Reference.H1 G A →ₗ[ℝ] (Space → ℂ))
    (hD : ∀ f g, Reference.energy G A f g = ∫ p, base (D f p) (D g p) ∂vol)
    (f g : Fin 3 → Reference.H1 G A) (a b : Fin 3 → Space → ℂ)
    (hf : ∀ i, D (f i) =ᵐ[vol] a i) (hg : ∀ i, D (g i) =ᵐ[vol] b i) :
    pairing vol W (fun _ => base) a b = ∑ i, ∑ j, W i j * Reference.energy G A (f i) (g j) := by
  unfold pairing
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hD]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf i, hg j] with p hi hj
  change base (a i p) (b j p) = base (D (f i) p) (D (g j) p)
  rw [hi, hj]

theorem member_identity (forms : Surface.Forms A m) (P : Inputs.Frame G A)
    (hG : Gram P x y)
    (D : Reference.H1 G A →ₗ[ℝ] (Space → ℂ))
    (hBase : ∀ f g, Reference.energy G A f g = ∫ p, base (D f p) (D g p) ∂vol)
    (hQ : ∀ f g, forms.Q f g = ∫ p, deform (ν G x y p) (D f p) (D g p) ∂vol)
    (hXa : ∀ i, D (EnergyFrame.phi P i) =ᵐ[vol] EnergyFrame.X P i)
    (hYa : ∀ i, D (EnergyFrame.corrector P x i) =ᵐ[vol] EnergyFrame.Y P x i)
    (hX : ∀ i, MemLp (EnergyFrame.X P i) 2 vol) (hY : ∀ i, MemLp (EnergyFrame.Y P x i) 2 vol) :
    let Z := fun i p => EnergyFrame.Y P x i p + act (ν G x y p) (EnergyFrame.X P i p)
    Budgets.trialEnergy forms P e - BolzaSpectralInput.lambdaB G A * Budgets.trialRefMass P x e =
      Budgets.traceB P x y e + 2 * pairing vol (Budgets.W e) (fun p => inv (ν G x y p)) Z Z -
        (Inputs.HZ P 0 + BolzaSpectralInput.lambdaB G A * Inputs.NZ P 0) * Budgets.h x e := by
  let W := Budgets.W e
  let F := EnergyFrame.phi P
  let C := EnergyFrame.corrector P x
  let X := EnergyFrame.X P
  let Y := EnergyFrame.Y P x
  have hk0 : 0 ≤ Statement.k G x y := ENNReal.toReal_nonneg
  have hk1 : Statement.k G x y < 1 := (Statement.k_le_bound G hS x y).trans_lt hs
  have hBaseFF : pairing vol W (fun _ => base) X X =
      BolzaSpectralInput.lambdaB G A * WeightedTrace.pair W (Reference.mass G A) F := by
    rw [base_pair W D hBase F F X X hXa hXa]
    simp only [F, EnergyFrame.eigen_eq, WeightedTrace.pair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hBaseFC : pairing vol W (fun _ => base) X Y = 0 := by
    rw [base_pair W D hBase F C X Y hXa hYa]
    simp only [F, C, EnergyFrame.eigen_eq, hG.orthogonal, mul_zero, Finset.sum_const_zero]
  have hzero (i j : Fin 3) : Reference.energy G A (C i) (F j) = 0 := by
    have hsym : Reference.energy G A (C i) (F j) = Reference.energy G A (F j) (C i) := by
      rw [hBase, hBase]
      exact integral_congr_ae (ae_of_all _ fun p => by
        simp [base, Complex.mul_re] <;> ring)
    rw [hsym]
    exact (EnergyFrame.eigen_eq P j (C i)).trans (by rw [hG.orthogonal j i, mul_zero])
  have hBaseCF : pairing vol W (fun _ => base) Y X = 0 := by
    rw [base_pair W D hBase C F Y X hYa hXa]
    simp only [hzero, mul_zero, Finset.sum_const_zero]
  have hBaseCC : pairing vol W (fun _ => base) Y Y = Inputs.HZ P 0 * Budgets.h x e :=
    (base_pair W D hBase C C Y Y hYa hYa).trans (hG.energy e)
  have hK : Budgets.trialEnergy forms P e =
      pairing vol W (fun p => deform (ν G x y p)) (X + Y) (X + Y) :=
    EnergyTrialEnergy.trial_pair P x e (ν G x y) forms.Q D hQ hXa hYa
  have hSub := EnergyReduction.substitution_weighted W (ν G x y) X Y (Statement.k G x y)
    hk0 hk1 (T3NativeAnalyticInputsBoundEq.measurable G x y).aestronglyMeasurable
    (Statement.ae_le_k G hS x y) hX hY
  dsimp only
  rw [hK, hSub, trial_refMass P hG, trace_pair, hBaseFF, hBaseFC, hBaseCF, hBaseCC]
  ring

end Bolza.KYBall.EnergyMemberIdentity
