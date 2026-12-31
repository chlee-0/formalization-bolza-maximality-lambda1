/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ConformalComparison
public import Bolza.KernelLoads
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace Bolza.KernelMass
open Complex MeasureTheory
open scoped ENNReal InnerProductSpace
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol)
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k)

def areaDensity (phi : V) (x : X) : ℝ := KernelForm.weight mu x * Real.exp (2 * e phi x)

include he hmu in
theorem areaDensity_measurable (phi : V) : AEStronglyMeasurable (areaDensity e mu phi) vol := by
  exact ((aemeasurable_const.fun_sub (hmu.aemeasurable.norm.pow_const (2 : ℕ))).fun_mul
    (Real.continuous_exp.measurable.comp_aemeasurable
      (aemeasurable_const.fun_mul (he phi).aestronglyMeasurable.aemeasurable))).aestronglyMeasurable

include hk1 hm in
theorem areaDensity_bounds (b : ℝ) (phi : V) (hphib : ∀ᵐ x ∂vol, e phi x ≤ b) :
    ∀ᵐ x ∂vol, 0 ≤ areaDensity e mu phi x ∧ areaDensity e mu phi x ≤ Real.exp (2 * b) := by
  filter_upwards [hm, hphib] with x hx ht
  have hn := hx.trans_lt hk1
  have hw : 0 ≤ KernelForm.weight mu x := by
    unfold KernelForm.weight
    nlinarith [norm_nonneg (mu x)]
  have hw1 : KernelForm.weight mu x ≤ 1 := by unfold KernelForm.weight; nlinarith [sq_nonneg ‖mu x‖]
  constructor
  · exact mul_nonneg hw (Real.exp_pos _).le
  · calc
      _ ≤ 1 * Real.exp (2 * e phi x) := mul_le_mul_of_nonneg_right hw1 (Real.exp_pos _).le
      _ ≤ _ := by simpa only [one_mul] using Real.exp_le_exp.mpr (show 2 * e phi x ≤ 2 * b by linarith)

include he hmu hm hk1 in
theorem area_integral (phi : V) (area : Measure X)
    (harea : area = vol.withDensity (fun x => ENNReal.ofReal (areaDensity e mu phi x))) (W : X → ℝ) :
    (∫ x, W x ∂area) = ∫ x, areaDensity e mu phi x * W x ∂vol := by
  rw [harea, integral_withDensity_eq_integral_toReal_smul₀
    (areaDensity_measurable vol e he mu hmu phi).aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hm] with x hx
  have hn := hx.trans_lt hk1
  have hw : 0 ≤ KernelForm.weight mu x := by unfold KernelForm.weight; nlinarith [norm_nonneg (mu x)]
  unfold areaDensity
  rw [ENNReal.toReal_ofReal (mul_nonneg hw (Real.exp_pos _).le)]
  rfl

include he hmu hm hk1 in
theorem weighted_area_memLp [IsFiniteMeasure vol] (b : ℝ) (phi : V)
    (hphib : ∀ᵐ x ∂vol, e phi x ≤ b) (W : X → ℝ) (hW : MemLp W 2 vol) :
    MemLp (fun x => areaDensity e mu phi x * W x) 2 vol := by
  have hp : MemLp (areaDensity e mu phi) ∞ vol := by
    apply MemLp.of_bound (areaDensity_measurable vol e he mu hmu phi) (Real.exp (2 * b))
    filter_upwards [areaDensity_bounds vol e mu k hk1 hm b phi hphib] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  apply MemLp.ae_eq _ (hp.mul hW)
  filter_upwards [] with x
  rfl

include he hk hm hk1 hmu in
/-- An actual nonnegative weight in L² can be integrated against the geometric
volume law. All products needed on the reference measure are proved integrable. -/
theorem integral_minorant [IsFiniteMeasure vol] (b : ℝ) (phi h : V)
    (hphib : ∀ᵐ x ∂vol, e phi x ≤ b) (hh : ∀ᵐ x ∂vol, e h x ≤ e phi x)
    (area : Measure X) (harea : area = vol.withDensity (fun x => ENNReal.ofReal (areaDensity e mu phi x)))
    (W : X → ℝ) (hW : MemLp W 2 vol) (hW0 : ∀ᵐ x ∂vol, 0 ≤ W x) :
    (∫ x, KernelForm.weight mu x * W x ∂vol) +
      2 * (∫ x, (KernelForm.weight mu x * W x) * e h x ∂vol) ≤ ∫ x, W x ∂area := by
  have hf := KernelLoads.weighted_memLp vol mu k hk hk1 hmu hm W hW
  have hi0 := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hiprod : Integrable (fun x => (KernelForm.weight mu x * W x) * e h x) vol := by
    apply (hf.integrable_mul (he h)).congr
    filter_upwards [] with x
    simp only [Pi.mul_apply]
  have hi1 := hiprod.const_mul (2 : ℝ)
  have hiL : Integrable (fun x => (KernelForm.weight mu x * W x) +
      2 * ((KernelForm.weight mu x * W x) * e h x)) vol := by
    apply (hi0.add hi1).congr
    filter_upwards [] with x
    simp only [Pi.add_apply]
  have hiU := (weighted_area_memLp vol e he mu k hk1 hmu hm b phi hphib W hW).integrable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [area_integral vol e he mu k hk1 hmu hm phi area harea W]
  calc
    _ = ∫ x, (KernelForm.weight mu x * W x) +
        2 * ((KernelForm.weight mu x * W x) * e h x) ∂vol := by
      rw [integral_add (f := fun x => KernelForm.weight mu x * W x)
        (g := fun x => 2 * ((KernelForm.weight mu x * W x) * e h x)) hi0 hi1, integral_const_mul]
    _ ≤ _ := by
      apply integral_mono_ae hiL hiU
      filter_upwards [hm, hh, hW0] with x hx hhx hWx
      have hn := hx.trans_lt hk1
      have hm1 : ‖mu x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (mu x)]
      have hp := mul_le_mul_of_nonneg_right (ConformalComparison.density_minorant hm1 hhx) hWx
      change (KernelForm.weight mu x * W x) +
        2 * ((KernelForm.weight mu x * W x) * e h x) ≤
          KernelForm.weight mu x * Real.exp (2 * e phi x) * W x
      calc
        _ = (1 - ‖mu x‖ ^ 2) * (1 + 2 * e h x) * W x := by unfold KernelForm.weight; ring
        _ ≤ _ := hp

variable (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (hN : ∀ u, GradientForm.energy vol (d u) + 2 * MassWeak.mass vol e he u u = ‖u‖ ^ 2)
  (cs : ℝ) (hcs : 0 < cs) [IsFiniteMeasure vol]
  (W : X → ℝ) (hW : MemLp W 2 vol)

local notation "f" => (fun x => KernelForm.weight mu x * W x)
local notation "hf" => KernelLoads.weighted_memLp vol mu k hk hk1 hmu hm W hW
local notation "g" => MassWeak.forcing mu
local notation "hg" => MassWeak.forcing_memLp vol mu k hk hmu hm
local notation "psi" => MassWeak.solution vol d hd e he hN g hg
local notation "chi" => MassWeak.solution vol d hd e he hN f hf
local notation "B" => KernelForm.perturbation vol d hd e he hN mu k hk hk1 hmu hm cs hcs
local notation "S" => KernelForm.solution vol d hd e he hN mu k hk hk1 hmu hm cs hcs g hg

/-- The mass minorant and the actual kernel resolvent give a baseline-plus-
correction lower bound with its derived shifted dual error. -/
theorem resolvent_lower (b : ℝ) (phi : V) (hphib : ∀ᵐ x ∂vol, e phi x ≤ b)
    (hh : ∀ᵐ x ∂vol, e S x ≤ e phi x)
    (area : Measure X) (harea : area = vol.withDensity (fun x => ENNReal.ofReal (areaDensity e mu phi x)))
    (hW0 : ∀ᵐ x ∂vol, 0 ≤ W x) :
    (∫ x, f x ∂vol) + 2 * ((∫ x, f x * e psi x ∂vol) - B psi chi) -
      2 * (‖B chi‖ * ‖B psi‖ / KernelForm.coercivity k cs) ≤ ∫ x, W x ∂area := by
  have hlo := integral_minorant vol e he mu k hk hk1 hmu hm b phi S hphib hh area harea W hW hW0
  have herr := KernelForm.integral_error_dual vol d hd e he hN mu k hk hk1 hmu hm cs hcs f g hf hg
  have helo := (abs_le.mp herr).1
  linarith

variable (neg : V → V)
  (heneg : ∀ u, ∀ᵐ x ∂vol, e (neg u) x = min (e u x) 0)
  (hchain : ∀ u, ∀ᵐ x ∂vol, d (neg u) x = if e u x < 0 then d u x else 0)

include heneg hchain in
theorem conformal_resolvent_lower (b : ℝ) (hb : 0 ≤ b) (hcs_eq : cs = ConformalComparison.secant b)
    (phi : V) (hphib : ∀ᵐ x ∂vol, 0 ≤ e phi x ∧ e phi x ≤ b)
    (hphi : ∀ v, (KernelForm.coerciveForm vol d hd e he hN mu k hk hk1 hmu hm cs hcs).form phi v =
      ∫ x, ConformalComparison.density (‖mu x‖ ^ 2) (e phi x) cs * e v x ∂vol)
    (area : Measure X) (harea : area = vol.withDensity (fun x => ENNReal.ofReal (areaDensity e mu phi x)))
    (hW0 : ∀ᵐ x ∂vol, 0 ≤ W x) :
    (∫ x, f x ∂vol) + 2 * ((∫ x, f x * e psi x ∂vol) - B psi chi) -
      2 * (‖B chi‖ * ‖B psi‖ / KernelForm.coercivity k cs) ≤ ∫ x, W x ∂area := by
  apply resolvent_lower vol e he mu k hk hk1 hmu hm d hd hN cs hcs W hW b phi
    (hphib.mono (fun _ hx => hx.2)) _ area harea hW0
  exact (ConformalComparison.conformal_bounds vol d hd e he hN mu k hk hk1 hmu hm cs hcs
    neg heneg hchain b hb hcs_eq phi hphib hphi).mono (fun _ hx => hx.2)

end Bolza.KernelMass
