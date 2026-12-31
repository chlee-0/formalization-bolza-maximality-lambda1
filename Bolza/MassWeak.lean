/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HigherEnergy

@[expose] public section
noncomputable section
namespace Bolza.MassWeak
open Complex MeasureTheory
open scoped ENNReal InnerProductSpace
variable {X V : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℝ V]

/-- Real function values, independently of the normalized complex gradient. -/
def liftValues (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol) :
    V →ₗ[ℝ] Lp ℝ 2 vol where
  toFun u := (he u).toLp (e u)
  map_add' u v := by
    simp only [map_add]
    exact MemLp.toLp_add (he u) (he v)
  map_smul' r u := by
    simp only [map_smul]
    exact MemLp.toLp_const_smul r (he u)

def mass (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => ⟪liftValues vol e he u, liftValues vol e he v⟫_ℝ)
    (by intro u v w; rw [map_add, inner_add_left])
    (by intro r u v; rw [map_smul]; simp [inner_smul_left])
    (by intro u v w; rw [map_add, inner_add_right])
    (by intro r u v; rw [map_smul]; simp [inner_smul_right])

theorem mass_apply (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol) (u v : V) :
    mass vol e he u v = ∫ x, e u x * e v x ∂vol := by
  change ⟪(he u).toLp (e u), (he v).toLp (e v)⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(he u).coeFn_toLp, (he v).coeFn_toLp] with x hx hy
  rw [hx, hy]
  simp [mul_comm]

theorem mass_diag (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol) (u : V) :
    mass vol e he u u = ∫ x, (e u x) ^ 2 ∂vol := by rw [mass_apply]; congr 1; funext x; ring

theorem mass_nonneg (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol) (u : V) :
    0 ≤ mass vol e he u u := by
  change 0 ≤ ⟪liftValues vol e he u, liftValues vol e he u⟫_ℝ
  rw [real_inner_self_eq_norm_sq]
  positivity

theorem mass_symm (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol) (u v : V) :
    mass vol e he u v = mass vol e he v u := by
  change ⟪liftValues vol e he u, liftValues vol e he v⟫_ℝ =
    ⟪liftValues vol e he v, liftValues vol e he u⟫_ℝ
  exact real_inner_comm _ _

def shifted (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
    (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  NonlinearForm.integralForm vol d hd + (2 : ℝ) • mass vol e he

theorem shifted_apply (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
    (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol) (u v : V) :
    shifted vol d hd e he u v = NonlinearForm.integralForm vol d hd u v + 2 * mass vol e he u v := by
  simp [shifted, LinearMap.smul_apply]

theorem shifted_symm (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
    (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol) (u v : V) :
    shifted vol d hd e he u v = shifted vol d hd e he v u := by
  rw [shifted_apply, shifted_apply, NonlinearForm.integralForm_symm, mass_symm vol e he u v]

def loadLinear (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol)
    (f : X → ℝ) (hf : MemLp f 2 vol) : V →ₗ[ℝ] ℝ where
  toFun u := ⟪hf.toLp f, liftValues vol e he u⟫_ℝ
  map_add' u v := by rw [map_add, inner_add_right]
  map_smul' r u := by rw [map_smul]; simp [inner_smul_right]

theorem loadLinear_apply (vol : Measure X) (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol)
    (f : X → ℝ) (hf : MemLp f 2 vol) (v : V) :
    loadLinear vol e he f hf v = ∫ x, f x * e v x ∂vol := by
  change ⟪hf.toLp f, (he v).toLp (e v)⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, (he v).coeFn_toLp] with x hx hy
  rw [hx, hy]
  simp [mul_comm]

end Bolza.MassWeak

namespace Bolza.MassWeak
open Complex MeasureTheory
open scoped ENNReal InnerProductSpace
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (vol : Measure X) (d : V →ₗ[ℝ] (X → ℂ)) (hd : ∀ u, MemLp (d u) 2 vol)
  (e : V →ₗ[ℝ] (X → ℝ)) (he : ∀ u, MemLp (e u) 2 vol)
  (hN : ∀ u, GradientForm.energy vol (d u) + 2 * mass vol e he u u = ‖u‖ ^ 2)

include hN in
/-- This is the full H¹ shifted norm, not the mean-zero Dirichlet norm. -/
theorem shifted_pairing (u v : V) : shifted vol d hd e he u v = ⟪u, v⟫_ℝ := by
  have hdiag (w : V) : shifted vol d hd e he w w = ‖w‖ ^ 2 := by
    rw [shifted_apply, NonlinearForm.integralForm_diag]
    exact hN w
  have h := hdiag (u + v)
  simp only [map_add, LinearMap.add_apply] at h
  rw [hdiag u, hdiag v, shifted_symm vol d hd e he v u, norm_add_sq_real] at h
  linarith

include hN in
theorem values_norm_le (u : V) : ‖liftValues vol e he u‖ ≤ ‖u‖ := by
  have hmass : mass vol e he u u = ‖liftValues vol e he u‖ ^ 2 := by
    change ⟪liftValues vol e he u, liftValues vol e he u⟫_ℝ = _
    exact real_inner_self_eq_norm_sq _
  have h := hN u
  rw [hmass] at h
  nlinarith [GradientForm.energy_nonneg vol (d u), norm_nonneg (liftValues vol e he u), norm_nonneg u]

def shiftedForm : V →L[ℝ] V →L[ℝ] ℝ :=
  (shifted vol d hd e he).mkContinuous₂ 1 (fun u v => by
    rw [shifted_pairing vol d hd e he hN]
    simpa only [Real.norm_eq_abs, one_mul] using abs_real_inner_le_norm u v)

def coerciveForm : CoerciveForm V where
  form := shiftedForm vol d hd e he hN
  c := 1
  c_pos := by norm_num
  coercive u := by
    change 1 * ‖u‖ * ‖u‖ ≤ shifted vol d hd e he u u
    rw [shifted_pairing vol d hd e he hN, real_inner_self_eq_norm_sq]
    nlinarith

def load (f : X → ℝ) (hf : MemLp f 2 vol) : StrongDual ℝ V :=
  (loadLinear vol e he f hf).mkContinuous ‖hf.toLp f‖ (fun u => by
    apply (abs_real_inner_le_norm (hf.toLp f) (liftValues vol e he u)).trans
    exact mul_le_mul_of_nonneg_left (values_norm_le vol d e he hN u) (norm_nonneg _))

theorem load_apply (f : X → ℝ) (hf : MemLp f 2 vol) (v : V) :
    load vol d e he hN f hf v = ∫ x, f x * e v x ∂vol := loadLinear_apply vol e he f hf v

theorem load_norm_le (f : X → ℝ) (hf : MemLp f 2 vol) :
    ‖load vol d e he hN f hf‖ ≤ ‖hf.toLp f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

def solution (f : X → ℝ) (hf : MemLp f 2 vol) : V :=
  (coerciveForm vol d hd e he hN).solve (load vol d e he hN f hf)

theorem solution_weak (f : X → ℝ) (hf : MemLp f 2 vol) (v : V) :
    NonlinearForm.integralForm vol d hd (solution vol d hd e he hN f hf) v +
      2 * ∫ x, e (solution vol d hd e he hN f hf) x * e v x ∂vol = ∫ x, f x * e v x ∂vol := by
  have h := (coerciveForm vol d hd e he hN).solve_weak (load vol d e he hN f hf) v
  change shifted vol d hd e he (solution vol d hd e he hN f hf) v = _ at h
  rw [shifted_apply, mass_apply, load_apply] at h
  exact h

include hN in
theorem solution_unique (f : X → ℝ) (hf : MemLp f 2 vol) :
    ∃! u : V, ∀ v, shifted vol d hd e he u v = ∫ x, f x * e v x ∂vol := by
  have h := (coerciveForm vol d hd e he hN).existsUnique_weak (load vol d e he hN f hf)
  change ∃! u : V, ∀ v, shifted vol d hd e he u v = load vol d e he hN f hf v at h
  simpa only [load_apply] using h

theorem solution_norm_le (f : X → ℝ) (hf : MemLp f 2 vol) :
    ‖solution vol d hd e he hN f hf‖ ≤ ‖hf.toLp f‖ := by
  apply ((coerciveForm vol d hd e he hN).norm_solve_le (load vol d e he hN f hf)).trans
  simpa only [coerciveForm, div_one] using load_norm_le vol d e he hN f hf

end Bolza.MassWeak

namespace Bolza.MassWeak
open Complex MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]

def forcing (mu : X → ℂ) (x : X) : ℝ := ‖mu x‖ ^ 2

theorem forcing_memLp (vol : Measure X) [IsFiniteMeasure vol] (mu : X → ℂ) (k : ℝ)
    (hk : 0 ≤ k) (hmu : AEStronglyMeasurable mu vol) (hm : ∀ᵐ x ∂vol, ‖mu x‖ ≤ k) :
    MemLp (forcing mu) 2 vol := by
  apply MemLp.of_bound (hmu.norm.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable (k ^ 2)
  filter_upwards [hm] with x hx
  change |‖mu x‖ ^ 2| ≤ k ^ 2
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hk (norm_nonneg (mu x)))]

end Bolza.MassWeak

namespace Bolza.MassWeak
open Complex MeasureTheory
open scoped ENNReal

def modelValues : ℝ →ₗ[ℝ] (ℝ → ℝ) where
  toFun u _ := u / Real.sqrt 2
  map_add' u v := by ext x; simp [add_div]
  map_smul' r u := by ext x; simp [smul_eq_mul]; ring

theorem model_values_memLp (u : ℝ) : MemLp (modelValues u) 2 (Measure.dirac (0 : ℝ)) :=
  memLp_const _

theorem model_gradient_memLp (u : ℝ) :
    MemLp ((0 : ℝ →ₗ[ℝ] (ℝ → ℂ)) u) 2 (Measure.dirac (0 : ℝ)) := MemLp.zero

theorem model_norm (u : ℝ) :
    GradientForm.energy (Measure.dirac (0 : ℝ)) ((0 : ℝ →ₗ[ℝ] (ℝ → ℂ)) u) +
      2 * mass (Measure.dirac (0 : ℝ)) modelValues model_values_memLp u u = ‖u‖ ^ 2 := by
  rw [mass_diag]
  simp only [GradientForm.energy, LinearMap.zero_apply, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
    integral_zero, mul_zero, zero_add, integral_dirac, modelValues, LinearMap.coe_mk, AddHom.coe_mk,
    div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs, sq_abs]
  ring

def modelSolution : ℝ := solution (Measure.dirac (0 : ℝ)) 0 model_gradient_memLp
  modelValues model_values_memLp model_norm (forcing (fun _ => (1 / 4 : ℂ)))
  (forcing_memLp _ _ (1 / 4) (by norm_num) aestronglyMeasurable_const GradientForm.quarter_bound)

theorem model_forcing_mean : ∫ x : ℝ, forcing (fun _ => (1 / 4 : ℂ)) x ∂Measure.dirac 0 = 1 / 16 := by
  norm_num [forcing]

theorem model_solution_value : modelValues modelSolution 0 = 1 / 32 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h := solution_weak (Measure.dirac (0 : ℝ)) 0 model_gradient_memLp
    modelValues model_values_memLp model_norm (forcing (fun _ => (1 / 4 : ℂ)))
    (forcing_memLp _ _ (1 / 4) (by norm_num) aestronglyMeasurable_const GradientForm.quarter_bound)
    (Real.sqrt 2)
  have hz : NonlinearForm.integralForm (Measure.dirac (0 : ℝ)) 0 model_gradient_memLp
      modelSolution (Real.sqrt 2) = 0 := by
    apply abs_eq_zero.mp
    apply le_antisymm
    · simpa [GradientForm.energy] using
        NonlinearForm.integralForm_cauchy (Measure.dirac (0 : ℝ)) 0 model_gradient_memLp modelSolution (Real.sqrt 2)
    · exact abs_nonneg _
  change NonlinearForm.integralForm (Measure.dirac (0 : ℝ)) 0 model_gradient_memLp modelSolution (Real.sqrt 2) +
    2 * ∫ x, modelValues modelSolution x * modelValues (Real.sqrt 2) x ∂Measure.dirac 0 =
      ∫ x, forcing (fun _ => (1 / 4 : ℂ)) x * modelValues (Real.sqrt 2) x ∂Measure.dirac 0 at h
  rw [hz] at h
  norm_num [modelValues, forcing, hs] at h ⊢
  linarith

end Bolza.MassWeak
