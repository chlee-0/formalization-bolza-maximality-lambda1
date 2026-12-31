/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Budgets
import Bolza.KYBall.SurfaceTransport

noncomputable section

namespace Bolza.KYBall.Assembly

open WPNativeBolzaEvaluation NativeRegionTwoFamily Budgets

/-- Real arithmetic at the weights selected in KY.
The upstream algebra can establish this inequality by the polynomial
comparison in KY. -/
def FinalArithmetic : Prop :=
  ∀ (t s k alpha D J beta X ux uy delta ey : ℝ),
    0 < t → t ≤ 3 / 10 → 0 ≤ s → 0 ≤ X → X + s ^ 2 = t ^ 2 →
    0 ≤ k → k ≤ 0.535 * t →
    -2.001 < alpha → alpha < -2 → D < 1.779 → J < 0.2425 →
    -(D + 3 * J) / 2 ≤ beta → beta ≤ (D + 3 * J) / 4 →
    |ux| ≤ delta * X → |uy| ≤ delta * s ^ 2 →
    (if s ≤ 5 * t ^ 2 / 6 then delta = 0 ∧ ey = 0 else delta = 1 ∧ ey = s) →
    3.1 * ((0.1 - t ^ 2) * max s (t ^ 2)) <
      -((1 - k ^ 2) * (Real.sqrt 3 * alpha * ey) +
        ((D + 3 * J - 9 / (4 * Real.pi)) * t ^ 2 + beta * (ux + uy)) -
        (2.218 - 1.17 * t ^ 2) * (X - ux / 2) +
        (0.35 * s + 0.59 * delta) * t ^ 2 +
        (0.081 + 0.38 * t ^ 2 + 0.47 * delta) * t ^ 2)

/-- Geometry and weight readouts at the single KY weight choice. -/
def ChosenGeometry (G : Geometry) (x y : Triple) (t : ℝ) : Prop :=
  let e := chosen t y
  let s := euclideanNorm y
  let delta := euclideanNorm e
  Statement.k G x y ≤ 0.535 * t ∧ delta ≤ 1 ∧
    |quad (U e) x| ≤ delta * TraceQuadSlot.sq x ∧ |quad (U e) y| ≤ delta * s ^ 2 ∧
    (if s ≤ 5 * t ^ 2 / 6 then delta = 0 ∧ dot e y = 0 else delta = 1 ∧ dot e y = s)

private theorem sq_add_at_radius (t : ℝ) (xh yh : Triple)
    (hu : TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1) :
    TraceQuadSlot.sq (t • T3Corrector.DT xh) + euclideanNorm (t • T3Corrector.DT yh) ^ 2 =
      t ^ 2 := by
  have hsq : 0 ≤ TraceQuadSlot.sq (t • T3Corrector.DT yh) :=
    Finset.sum_nonneg fun i _ => sq_nonneg ((t • T3Corrector.DT yh) i)
  rw [euclideanNorm, Real.sq_sqrt hsq]
  calc
    _ = ∑ i : Fin 3, (((t • T3Corrector.DT xh) i) ^ 2 + ((t • T3Corrector.DT yh) i) ^ 2) :=
      (NativeFamilyDirection.split_sum _ _).symm
    _ = t ^ 2 * ∑ i : Fin 3, (xh i ^ 2 + yh i ^ 2) :=
      NativeFamilyDirection.sum_sq_scaled t xh yh
    _ = t ^ 2 := by rw [NativeFamilyDirection.split_sum, ← TraceQuadSlot.sq, ← TraceQuadSlot.sq, hu, mul_one]

private theorem threshold_nonneg {t s : ℝ} (ht : 0 < t) (htR : t ≤ 3 / 10) :
    0 ≤ (0.1 - t ^ 2) * max s (t ^ 2) := by
  have htSq : t ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htR) (show 0 ≤ 3 / 10 + t by linarith)]
  exact mul_nonneg (by linarith) ((sq_nonneg t).trans (le_max_right _ _))

private theorem trace_join {c lambda lambdaB mass Q refMass energy massLoss : ℝ}
    (hc : 0 ≤ c) (hvar : lambda * mass ≤ Q)
    (he : c * (Q - lambdaB * refMass) ≤ energy)
    (hm : c * lambdaB * (refMass - mass) ≤ massLoss) :
    -(energy + massLoss) ≤ c * mass * (lambdaB - lambda) := by
  have h := mul_le_mul_of_nonneg_left hvar hc
  linarith only [h, he, hm]

private theorem finish {a cM Delta : ℝ} (ha : 0 ≤ a) (hM : 0 < cM)
    (hcap : cM ≤ 3.05) (hbudget : 3.1 * a < cM * Delta) : a < Delta := by
  have hprod := mul_le_mul_of_nonneg_right (show cM ≤ 3.1 by linarith) ha
  exact lt_of_mul_lt_mul_left (hprod.trans_lt hbudget) hM.le

/-- The KY member decrease on the actual member, with the wave-2 inputs explicit. -/
theorem member_decrease_of_lemmas (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {hS : S_B} (t : ℝ) (xh yh : Triple) (ht : 0 < t) (htR : t ≤ 3 / 10)
    (hu : TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1)
    {hs : T3NativeAnalyticInputsBoundEq.bound (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) < 1}
    (m : MemberCover G (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) hS hs)
    (forms : Surface.Forms A m) (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (geometry : ChosenGeometry G (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) t)
    (energy : InnerEnergy forms P t) (area : AreaResponse m A t)
    (mass : AreaResponse m A t → InnerMass forms P t)
    (leadingEq : WeightedLeading P (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) t)
    (betaBounds : BetaBounds P)
    (split : SplitTrace P (t • T3Corrector.DT xh) (t • T3Corrector.DT yh))
    (weight : WeightAdmission forms P) (alg : FinalArithmetic) :
    (1 / 10 - t ^ 2) * max (Statement.s t yh) (t ^ 2) <
      BolzaSpectralInput.lambdaB G A - memberLambda m := by
  let x := t • T3Corrector.DT xh
  let y := t • T3Corrector.DT yh
  let e := chosen t y
  let k := Statement.k G x y
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  have hk1 : k < 1 := (Statement.k_le_bound G hS x y).trans_lt hs
  have hc : 0 < c G x y := by
    change 0 < 1 - k ^ 2
    nlinarith [mul_pos (sub_pos.mpr hk1) (show 0 < 1 + k by linarith)]
  obtain ⟨hk, he, hux, huy, hchoice⟩ := geometry
  obtain ⟨hpsd, htrace, hmass, hcap⟩ := weight e he
  have hvar := WeightedTrace.member_rayleigh forms (W e) hpsd htrace (trial P x) hmass
  let energyBudget := c G x y * traceB P x y e + energyLeading P x y e -
    (2.218 - 1.17 * t ^ 2) * h x e +
    (0.35 * euclideanNorm y + 0.59 * euclideanNorm e) * t ^ 2
  let massBudget := massLeading P x y e t + (0.081 + 0.38 * t ^ 2 + 0.47 * euclideanNorm e) * t ^ 2
  have hraw : -(energyBudget + massBudget) ≤
      (c G x y * trialMass forms P e) * (BolzaSpectralInput.lambdaB G A - memberLambda m) :=
    trace_join hc.le hvar (energy e he) (mass area e he)
  have ha := alg t (euclideanNorm y) k (Inputs.alpha P) (Inputs.D P) (Inputs.J P)
    (beta P) (TraceQuadSlot.sq x) (quad (U e) x) (quad (U e) y) (euclideanNorm e) (dot e y)
    ht htR (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg (x i))
    (sq_add_at_radius t xh yh hu) hk0 hk inp.splitting.1 inp.splitting.2 inp.energy inp.mass
    betaBounds.1 betaBounds.2 hux huy hchoice
  have hb :
      -(c G x y * traceB P x y e + (energyLeading P x y e + massLeading P x y e t) -
        (2.218 - 1.17 * t ^ 2) * h x e +
        (0.35 * euclideanNorm y + 0.59 * euclideanNorm e) * t ^ 2 +
        (0.081 + 0.38 * t ^ 2 + 0.47 * euclideanNorm e) * t ^ 2) ≤
      (c G x y * trialMass forms P e) * (BolzaSpectralInput.lambdaB G A - memberLambda m) := by
    calc
      _ = -(energyBudget + massBudget) := by
        dsimp only [energyBudget, massBudget]
        ring
      _ ≤ _ := hraw
  rw [leadingEq e he, split e] at hb
  have hbudget := ha.trans_le hb
  have hout := finish (threshold_nonneg ht htR) (mul_pos hc hmass) hcap hbudget
  simpa only [Statement.s, euclideanNorm, y, show (0.1 : ℝ) = 1 / 10 by norm_num] using hout

/-- Family hypotheses are pointwise obligations on the existing member and the
same corrected trial. Each supplied form packet can be constructed by K1. -/
def MemberLemmas (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hS : S_B) (R : ℝ) (P : Inputs.Frame G A) : Prop :=
  ∀ (t : ℝ) (xh yh : Triple), 0 < t → t ≤ R →
    TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1 →
    let x := t • T3Corrector.DT xh
    let y := t • T3Corrector.DT yh
    ∀ (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1) (m : MemberCover G x y hS hs)
      (forms : Surface.Forms A m),
      ChosenGeometry G x y t ∧ InnerEnergy forms P t ∧ AreaResponse m A t ∧
        (AreaResponse m A t → InnerMass forms P t) ∧ WeightedLeading P x y t ∧
        BetaBounds P ∧ SplitTrace P x y ∧ WeightAdmission forms P

theorem decrease_of_lemmas (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hS : S_B) {R : ℝ} (hR : R ≤ 3 / 10) (inputs : Inputs.KYInputs G A)
    (lemmas : ∀ P : Inputs.Frame G A, Inputs.Bounds P → MemberLemmas G A hS R P)
    (alg : FinalArithmetic) : Statement.KYDecrease G A hS R := by
  obtain ⟨P, inp⟩ := inputs
  intro t xh yh ht htR hu hs m
  obtain ⟨forms⟩ := SurfaceTransport.forms G A m
  obtain ⟨geo, energy, area, mass, lead, beta, split, weight⟩ :=
    lemmas P inp t xh yh ht htR hu hs m forms
  refine ⟨(Statement.k_le_bound G hS _ _).trans_lt hs, ?_⟩
  exact member_decrease_of_lemmas G A t xh yh ht (htR.trans hR) hu m forms P inp
    geo energy area mass lead beta split weight alg

end Bolza.KYBall.Assembly
