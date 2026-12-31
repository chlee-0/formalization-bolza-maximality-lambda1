/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KernelMass
public import Bolza.SchurMass
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section
namespace Bolza.DensityMass
open Complex MeasureTheory
open scoped ENNReal
variable {X V : Type*} [MeasurableSpace X]

def measure (vol : Measure X) (r : X → ℝ) : Measure X :=
  vol.withDensity (fun x => ENNReal.ofReal (r x))

theorem measure_le_smul (vol : Measure X) (r : X → ℝ) (C : ℝ)
    (hr : ∀ᵐ x ∂vol, r x ≤ C) : measure vol r ≤ ENNReal.ofReal C • vol := by
  rw [← withDensity_const]
  apply withDensity_mono
  exact hr.mono (fun _ hx => ENNReal.ofReal_le_ofReal hx)

theorem smul_le_measure (vol : Measure X) (r : X → ℝ) (c : ℝ)
    (hr : ∀ᵐ x ∂vol, c ≤ r x) : ENNReal.ofReal c • vol ≤ measure vol r := by
  rw [← withDensity_const]
  apply withDensity_mono
  exact hr.mono (fun _ hx => ENNReal.ofReal_le_ofReal hx)

theorem memLp (vol : Measure X) (r : X → ℝ) (C : ℝ)
    (hr : ∀ᵐ x ∂vol, r x ≤ C) (f : X → ℝ) (hf : MemLp f 2 vol) :
    MemLp f 2 (measure vol r) :=
  hf.of_measure_le_smul ENNReal.ofReal_ne_top (measure_le_smul vol r C hr)

theorem finite (vol : Measure X) [IsFiniteMeasure vol] (r : X → ℝ) (C : ℝ)
    (hr : ∀ᵐ x ∂vol, r x ≤ C) : IsFiniteMeasure (measure vol r) where
  measure_univ_lt_top := by
    apply ((measure_le_smul vol r C hr) Set.univ).trans_lt
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top vol _)

theorem total_lower (vol : Measure X) [IsFiniteMeasure vol] (r : X → ℝ) (c C : ℝ)
    (hc : 0 ≤ c) (hlo : ∀ᵐ x ∂vol, c ≤ r x) (hhi : ∀ᵐ x ∂vol, r x ≤ C) :
    c * vol.real Set.univ ≤ (measure vol r).real Set.univ := by
  letI := finite vol r C hhi
  have h := ENNReal.toReal_mono (measure_ne_top (measure vol r) Set.univ)
    ((smul_le_measure vol r c hlo) Set.univ)
  simpa only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc, Measure.real] using h

theorem ae_lift (vol : Measure X) (r : X → ℝ) {p : X → Prop} (hp : ∀ᵐ x ∂vol, p x) :
    ∀ᵐ x ∂measure vol r, p x := (withDensity_absolutelyContinuous vol _).ae_le hp

variable [AddCommGroup V] [Module ℝ V]
  (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol)

def form (r : X → ℝ) (C : ℝ) (hhi : ∀ᵐ x ∂vol, r x ≤ C) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  MassWeak.mass (measure vol r) e (fun u => memLp vol r C hhi (e u) (he u))

theorem form_apply (r : X → ℝ) (C : ℝ) (hhi : ∀ᵐ x ∂vol, r x ≤ C)
    (hr : AEStronglyMeasurable r vol) (hr0 : ∀ᵐ x ∂vol, 0 ≤ r x) (u v : V) :
    form vol e he r C hhi u v = ∫ x, r x * e u x * e v x ∂vol := by
  rw [form, MassWeak.mass_apply]
  rw [measure, integral_withDensity_eq_integral_toReal_smul₀ hr.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hr0] with x hx
  rw [ENNReal.toReal_ofReal hx]
  change r x * (e u x * e v x) = _
  ring

theorem constant_lower [IsFiniteMeasure vol] (r : X → ℝ) (c C : ℝ)
    (hc : 0 ≤ c) (hlo : ∀ᵐ x ∂vol, c ≤ r x) (hhi : ∀ᵐ x ∂vol, r x ≤ C)
    (one : V) (hone : ∀ᵐ x ∂vol, e one x = 1) :
    c * vol.real Set.univ ≤ form vol e he r C hhi one one := by
  change _ ≤ MassWeak.mass (measure vol r) e _ one one
  rw [SchurMass.total_mass (measure vol r) e _ one (ae_lift vol r hone)]
  exact total_lower vol r c C hc hlo hhi

theorem constant_pos [IsFiniteMeasure vol] (hvol : 0 < vol.real Set.univ)
    (r : X → ℝ) (c C : ℝ) (hc : 0 < c)
    (hlo : ∀ᵐ x ∂vol, c ≤ r x) (hhi : ∀ᵐ x ∂vol, r x ≤ C)
    (one : V) (hone : ∀ᵐ x ∂vol, e one x = 1) : 0 < form vol e he r C hhi one one :=
  (mul_pos hc hvol).trans_le (constant_lower vol e he r c C hc.le hlo hhi one hone)

theorem centered_mono [IsFiniteMeasure vol] (hvol : 0 < vol.real Set.univ)
    (r p : X → ℝ) (c C D : ℝ) (hc : 0 < c)
    (hlo : ∀ᵐ x ∂vol, c ≤ r x) (hhi : ∀ᵐ x ∂vol, r x ≤ C)
    (hp : ∀ᵐ x ∂vol, p x ≤ D) (hrp : ∀ᵐ x ∂vol, r x ≤ p x)
    (one : V) (hone : ∀ᵐ x ∂vol, e one x = 1) (u : V) :
    SchurMass.form (form vol e he r C hhi) one u u ≤
      SchurMass.form (form vol e he p D hp) one u u := by
  apply SchurMass.measure_mono (measure vol r) e _ (measure vol p) _ _ one _ u
  · exact withDensity_mono (hrp.mono (fun _ hx => ENNReal.ofReal_le_ofReal hx))
  · exact constant_pos vol e he hvol r c C hc hlo hhi one hone

/-- The actual nonlinear minorant coefficient; its h can be the constructed
kernel solution supplied by ConformalComparison.conformal_bounds. -/
def minorDensity (mu : X → ℂ) (h : X → ℝ) (x : X) : ℝ := KernelForm.weight mu x * (1 + 2 * h x)

theorem minor_bounds (mu : X → ℂ) (h : X → ℝ) (k b : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (hh : ∀ᵐ x ∂vol, 0 ≤ h x ∧ h x ≤ b) :
    ∀ᵐ x ∂vol, 1 - k ^ 2 ≤ minorDensity mu h x ∧ minorDensity mu h x ≤ 1 + 2 * b := by
  filter_upwards [hm, hh] with x hx ht
  have hnorm : ‖mu x‖ ^ 2 ≤ k ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hk (norm_nonneg (mu x)))]
  have hk2 : k ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hk1) (by linarith : 0 < 1 + k)]
  have hw : 0 ≤ KernelForm.weight mu x := by unfold KernelForm.weight; linarith
  have hw1 : KernelForm.weight mu x ≤ 1 := by unfold KernelForm.weight; nlinarith [sq_nonneg ‖mu x‖]
  constructor
  · have hp := mul_nonneg hw ht.1
    unfold minorDensity KernelForm.weight at *
    nlinarith
  · calc
      _ ≤ 1 * (1 + 2 * h x) := mul_le_mul_of_nonneg_right hw1 (by linarith)
      _ ≤ _ := by linarith

end Bolza.DensityMass

namespace Bolza.DensityMass
open Complex MeasureTheory
open scoped ENNReal
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol)

include he in
theorem area_memLp (mu : X → ℂ) (k b : ℝ) (hk1 : k < 1)
    (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (phi : V) (hphi : ∀ᵐ x ∂vol, e phi x ≤ b)
    (area : Measure X)
    (harea : area = measure vol (KernelMass.areaDensity e mu phi)) (u : V) : MemLp (e u) 2 area := by
  rw [harea]
  exact memLp vol _ (Real.exp (2 * b))
    ((KernelMass.areaDensity_bounds vol e mu k hk1 hm b phi hphi).mono (fun _ hx => hx.2)) (e u) (he u)

def minorantForm (mu : X → ℂ) (k b : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (h : V) (hh : ∀ᵐ x ∂vol, 0 ≤ e h x ∧ e h x ≤ b) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  form vol e he (minorDensity mu (e h)) (1 + 2 * b)
    ((minor_bounds vol mu (e h) k b hk hk1 hm hh).mono (fun _ hx => hx.2))

def areaForm (mu : X → ℂ) (k b : ℝ) (hk1 : k < 1)
    (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (phi : V) (hphi : ∀ᵐ x ∂vol, e phi x ≤ b) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  form vol e he (KernelMass.areaDensity e mu phi) (Real.exp (2 * b))
    ((KernelMass.areaDensity_bounds vol e mu k hk1 hm b phi hphi).mono (fun _ hx => hx.2))

theorem minorant_total_pos [IsFiniteMeasure vol] (hvol : 0 < vol.real Set.univ)
    (mu : X → ℂ) (k b : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (h : V) (hh : ∀ᵐ x ∂vol, 0 ≤ e h x ∧ e h x ≤ b)
    (one : V) (hone : ∀ᵐ x ∂vol, e one x = 1) :
    0 < minorantForm vol e he mu k b hk hk1 hm h hh one one := by
  apply constant_pos vol e he hvol _ (1 - k ^ 2) (1 + 2 * b) _ _ _ one hone
  · nlinarith [mul_pos (sub_pos.mpr hk1) (by linarith : 0 < 1 + k)]
  · exact (minor_bounds vol mu (e h) k b hk hk1 hm hh).mono (fun _ hx => hx.1)

/-- Derived regularity and positive total mass make the checked conformal
minorant usable by the actual centered mass comparison. -/
theorem minorant_centered_le_area [IsFiniteMeasure vol] (hvol : 0 < vol.real Set.univ)
    (mu : X → ℂ) (k b : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (h phi : V)
    (hh : ∀ᵐ x ∂vol, 0 ≤ e h x ∧ e h x ≤ b) (hphi : ∀ᵐ x ∂vol, e phi x ≤ b)
    (hhphi : ∀ᵐ x ∂vol, e h x ≤ e phi x)
    (one : V) (hone : ∀ᵐ x ∂vol, e one x = 1) (u : V) :
    SchurMass.form (minorantForm vol e he mu k b hk hk1 hm h hh) one u u ≤
      SchurMass.form (areaForm vol e he mu k b hk1 hm phi hphi) one u u := by
  apply centered_mono vol e he hvol _ _ (1 - k ^ 2) (1 + 2 * b) (Real.exp (2 * b))
  · nlinarith [mul_pos (sub_pos.mpr hk1) (by linarith : 0 < 1 + k)]
  · exact (minor_bounds vol mu (e h) k b hk hk1 hm hh).mono (fun _ hx => hx.1)
  · filter_upwards [hm, hhphi] with x hx hhx
    have hn := hx.trans_lt hk1
    have hm1 : ‖mu x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (mu x)]
    exact ConformalComparison.density_minorant hm1 hhx
  · exact hone

theorem areaForm_eq_mass (mu : X → ℂ) (k b : ℝ) (hk1 : k < 1)
    (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (phi : V) (hphi : ∀ᵐ x ∂vol, e phi x ≤ b)
    (area : Measure X) (harea : area = measure vol (KernelMass.areaDensity e mu phi)) :
    areaForm vol e he mu k b hk1 hm phi hphi =
      MassWeak.mass area e (area_memLp vol e he mu k b hk1 hm phi hphi area harea) := by
  subst area
  rfl

variable (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (hN : ∀ u, GradientForm.energy vol (d u) + 2 * MassWeak.mass vol e he u u = ‖u‖ ^ 2)
  (mu : X → ℂ) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) (cs : ℝ) (hcs : 0 < cs)
  (neg : V → V) (heneg : ∀ u, ∀ᵐ x ∂vol, e (neg u) x = min (e u x) 0)
  (hchain : ∀ u, ∀ᵐ x ∂vol, d (neg u) x = if e u x < 0 then d u x else 0)
  [IsFiniteMeasure vol]

local notation "F" => KernelForm.coerciveForm vol d hd e he hN mu k hk hk1 hmu hm cs hcs
local notation "H" => KernelForm.solution vol d hd e he hN mu k hk hk1 hmu hm cs hcs (MassWeak.forcing mu)
  (MassWeak.forcing_memLp vol mu k hk hmu hm)

include heneg hchain in
/-- The actual constructed kernel solve supplies the minorant. Its positivity,
regularity and centered comparison are derived, retaining the geometric PDE
and volume law as explicit inputs. -/
theorem conformal_centered (hvol : 0 < vol.real Set.univ) (b : ℝ) (hb : 0 ≤ b)
    (hcs_eq : cs = ConformalComparison.secant b) (phi : V)
    (hphib : ∀ᵐ x ∂vol, 0 ≤ e phi x ∧ e phi x ≤ b)
    (hphi : ∀ v, (F).form phi v = ∫ x, ConformalComparison.density (‖mu x‖ ^ 2) (e phi x) cs * e v x ∂vol)
    (area : Measure X) (harea : area = measure vol (KernelMass.areaDensity e mu phi))
    (one : V) (hone : ∀ᵐ x ∂vol, e one x = 1) (u : V) :
    let hbounds := ConformalComparison.conformal_bounds vol d hd e he hN mu k hk hk1 hmu hm cs hcs
      neg heneg hchain b hb hcs_eq phi hphib hphi
    let hHb : ∀ᵐ x ∂vol, 0 ≤ e H x ∧ e H x ≤ b := by
      filter_upwards [hbounds, hphib] with x hx hp
      exact ⟨hx.1, hx.2.trans hp.2⟩
    0 < minorantForm vol e he mu k b hk hk1 hm H hHb one one ∧
      SchurMass.form (minorantForm vol e he mu k b hk hk1 hm H hHb) one u u ≤
        SchurMass.form (MassWeak.mass area e
          (area_memLp vol e he mu k b hk1 hm phi (hphib.mono (fun _ hx => hx.2)) area harea)) one u u := by
  dsimp only
  constructor
  · exact minorant_total_pos vol e he hvol mu k b hk hk1 hm H _ one hone
  · rw [← areaForm_eq_mass vol e he mu k b hk1 hm phi _ area harea]
    apply minorant_centered_le_area vol e he hvol mu k b hk hk1 hm H phi _ _ _ one hone u
    · exact hphib.mono (fun _ hx => hx.2)
    · exact (ConformalComparison.conformal_bounds vol d hd e he hN mu k hk hk1 hmu hm cs hcs neg heneg hchain
        b hb hcs_eq phi hphib hphi).mono (fun _ hx => hx.2)

end Bolza.DensityMass
