/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.LocalMaximalitySourceL2
open MeasureTheory Filter
open scoped ENNReal
variable {M : Type*} [MeasurableSpace M] {mu nu : Measure M} {c d : ℝ≥0∞}

/-- The same scalar AE class in two source L2 measures with finite mutual domination. -/
def equiv (hc : c ≠ ∞) (hd : d ≠ ∞) (hmu : mu ≤ c • nu) (hnu : nu ≤ d • mu) :
    Lp ℝ 2 nu ≃L[ℝ] Lp ℝ 2 mu where
  toFun := Lp.LpToLpOfMeasureLeSMul hc hmu
  invFun := Lp.LpToLpOfMeasureLeSMul hd hnu
  map_add' := (Lp.LpToLpOfMeasureLeSMul hc hmu).map_add
  map_smul' := (Lp.LpToLpOfMeasureLeSMul hc hmu).map_smul
  left_inv u := by
    apply Lp.ext
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul hd hnu _).trans
      ((Measure.absolutelyContinuous_of_le_smul hnu).ae_eq
        (Lp.coeFn_LpToLpOfMeasureLeSMul hc hmu u))
  right_inv u := by
    apply Lp.ext
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul hc hmu _).trans
      ((Measure.absolutelyContinuous_of_le_smul hmu).ae_eq
        (Lp.coeFn_LpToLpOfMeasureLeSMul hd hnu u))
  continuous_toFun := (Lp.LpToLpOfMeasureLeSMul hc hmu).continuous
  continuous_invFun := (Lp.LpToLpOfMeasureLeSMul hd hnu).continuous

/-- The canonical map preserves scalar values for the target measure. -/
theorem equiv_ae (hc : c ≠ ∞) (hd : d ≠ ∞) (hmu : mu ≤ c • nu) (hnu : nu ≤ d • mu)
    (u : Lp ℝ 2 nu) : equiv hc hd hmu hnu u =ᵐ[mu] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul hc hmu u

/-- Reverse absolute continuity also preserves values for the original source measure. -/
theorem equiv_ae_source (hc : c ≠ ∞) (hd : d ≠ ∞) (hmu : mu ≤ c • nu) (hnu : nu ≤ d • mu)
    (u : Lp ℝ 2 nu) : equiv hc hd hmu hnu u =ᵐ[nu] u :=
  (Measure.absolutelyContinuous_of_le_smul hnu).ae_eq (equiv_ae hc hd hmu hnu u)

/-- The forward norm bound uses the given finite target-to-source domination factor. -/
theorem equiv_norm (hc : c ≠ ∞) (hd : d ≠ ∞) (hmu : mu ≤ c • nu) (hnu : nu ≤ d • mu) :
    ‖(equiv hc hd hmu hnu).toContinuousLinearMap‖ ≤ c.toReal ^ (1 / 2 : ℝ) := by
  have he : (equiv hc hd hmu hnu).toContinuousLinearMap = Lp.LpToLpOfMeasureLeSMul hc hmu := by
    ext u
    rfl
  rw [he]
  simpa using (Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) hc hmu)

/-- The inverse has the corresponding finite reverse-domination bound. -/
theorem equiv_symm_norm (hc : c ≠ ∞) (hd : d ≠ ∞) (hmu : mu ≤ c • nu) (hnu : nu ≤ d • mu) :
    ‖(equiv hc hd hmu hnu).symm.toContinuousLinearMap‖ ≤ d.toReal ^ (1 / 2 : ℝ) := by
  have he : (equiv hc hd hmu hnu).symm.toContinuousLinearMap = Lp.LpToLpOfMeasureLeSMul hd hnu := by
    ext u
    rfl
  rw [he]
  simpa using (Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) hd hnu)
theorem self_apply (u : Lp ℝ 2 mu) :
    equiv (mu := mu) (nu := mu) (c := 1) (d := 1)
      (by simp) (by simp) (by simp) (by simp) u = u := by
  apply Lp.ext
  exact equiv_ae (by simp) (by simp) (by simp) (by simp) u

/-- A finite positive one-point measure supplies a nonzero actual scalar instance. -/
theorem nonzero_instance : ∃ u : Lp ℝ 2 (Measure.dirac ()), u ≠ 0 ∧
    equiv (mu := Measure.dirac ()) (nu := Measure.dirac ()) (c := 1) (d := 1)
      (by simp) (by simp) (by simp) (by simp) u = u := by
  let u : Lp ℝ 2 (Measure.dirac ()) :=
    (memLp_const (p := 2) (μ := Measure.dirac ()) (1 : ℝ)).toLp (fun _ => 1)
  refine ⟨u,?_,self_apply u⟩
  intro hz
  have hu : u =ᵐ[Measure.dirac ()] (fun _ => (1 : ℝ)) := MemLp.coeFn_toLp _
  rw [hz] at hu
  have H := hu.symm.trans (Lp.coeFn_zero ℝ 2 (Measure.dirac ()))
  have he : (1 : ℝ) = 0 := by
    rw [ae_dirac_eq] at H
    exact Filter.eventually_pure.mp H
  exact one_ne_zero he

end Bolza.LocalMaximalitySourceL2
