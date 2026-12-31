/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermi
public import Bolza.HyperbolicPolygons.Coordinates
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity

open scoped UpperHalfPlane Matrix
open ThinPartFermi (Plane)

/-!
The coordinate densities of the theta deficit, with the literal energy
coefficients, the inverse chart and the pullback.
-/

/-- Defect of the squared Klein radius. The chart is used on `0 < d p`. -/
def d (p : Plane) : ℝ := 1 - p.1 * p.1 - p.2 * p.2

def denominator (p : Plane) : ℝ := 1 - p.2

theorem denominator_pos (p : Plane) (hp : 0 < d p) : 0 < denominator p := by
  by_contra! h
  have hy : 1 ≤ p.2 := by simpa [denominator, sub_nonpos] using h
  have hsq := mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ p.2 + 1 by linarith)
  dsimp [d] at hp
  nlinarith [mul_self_nonneg p.1]

/-- The literal inverse Klein map in real upper-half-plane coordinates. -/
def coordinates (p : Plane) : Plane :=
  (p.1 / denominator p, Real.sqrt (d p) / denominator p)

def lift (p : Plane) (hp : 0 < d p) : ℍ :=
  ⟨⟨(coordinates p).1, (coordinates p).2⟩,
    div_pos (Real.sqrt_pos.mpr hp) (denominator_pos p hp)⟩

theorem lift_re (p : Plane) (hp : 0 < d p) : (lift p hp).re = (coordinates p).1 := rfl
theorem lift_im (p : Plane) (hp : 0 < d p) : (lift p hp).im = (coordinates p).2 := rfl

/-- Projectivization of the existing native hyperboloid coordinates. -/
def project (z : ℍ) : Plane :=
  let v := HyperbolicPolygons.Coordinates.coord z
  (v.1 / v.2.2, v.2.1 / v.2.2)

private def hyperboloidLift (p : Plane) : HyperbolicPolygons.Coordinates.Vec :=
  (p.1 / Real.sqrt (d p), p.2 / Real.sqrt (d p), 1 / Real.sqrt (d p))

private theorem hyperboloidLift_form (p : Plane) (hp : 0 < d p) :
    HyperbolicPolygons.Coordinates.form (hyperboloidLift p) (hyperboloidLift p) = -1 := by
  dsimp only [HyperbolicPolygons.Coordinates.form, hyperboloidLift]
  calc
    _ = (p.1 ^ 2 + p.2 ^ 2 - 1) / (Real.sqrt (d p)) ^ 2 := by
      field_simp [(Real.sqrt_pos.mpr hp).ne'] <;> ring
    _ = _ := by
      rw [Real.sq_sqrt hp.le]
      field_simp [hp.ne']
      unfold d
      ring

/-- Fixes the identification with the projective normalization and time coordinate
of the actual upper-half-plane model. -/
theorem lift_coord (p : Plane) (hp : 0 < d p) :
    HyperbolicPolygons.Coordinates.coord (lift p hp) =
      (p.1 / Real.sqrt (d p), p.2 / Real.sqrt (d p), 1 / Real.sqrt (d p)) := by
  have hs := (Real.sqrt_pos.mpr hp).ne'
  have hk := (denominator_pos p hp).ne'
  have ht : 0 < (hyperboloidLift p).2.2 := one_div_pos.mpr (Real.sqrt_pos.mpr hp)
  have he : (hyperboloidLift p).2.2 - (hyperboloidLift p).2.1 =
      denominator p / Real.sqrt (d p) := by
    dsimp only [hyperboloidLift, denominator]
    ring
  have hl : lift p hp = HyperbolicPolygons.Coordinates.point
      (hyperboloidLift p) (hyperboloidLift_form p hp) ht := by
    apply UpperHalfPlane.ext_re_im
    · rw [lift_re]
      change p.1 / denominator p =
        (p.1 / Real.sqrt (d p)) / ((hyperboloidLift p).2.2 - (hyperboloidLift p).2.1)
      rw [he]
      field_simp [hs, hk] <;> ring
    · rw [lift_im]
      change Real.sqrt (d p) / denominator p =
        1 / ((hyperboloidLift p).2.2 - (hyperboloidLift p).2.1)
      rw [he]
      field_simp [hs, hk] <;> ring
  change HyperbolicPolygons.Coordinates.coord (lift p hp) = hyperboloidLift p
  rw [hl, HyperbolicPolygons.Coordinates.coord_point]

theorem project_lift (p : Plane) (hp : 0 < d p) : project (lift p hp) = p := by
  have hs := (Real.sqrt_pos.mpr hp).ne'
  simp only [project, lift_coord]
  apply Prod.ext <;> dsimp only <;> field_simp [hs] <;> ring

private theorem project_defect (z : ℍ) :
    d (project z) = (((HyperbolicPolygons.Coordinates.coord z).2.2) ^ 2)⁻¹ := by
  let v := HyperbolicPolygons.Coordinates.coord z
  have ht : 0 < v.2.2 := HyperbolicPolygons.Coordinates.coord_time_pos z
  have hf : v.1 * v.1 + v.2.1 * v.2.1 - v.2.2 * v.2.2 = -1 :=
    HyperbolicPolygons.Coordinates.form_coord_self z
  change d (v.1 / v.2.2, v.2.1 / v.2.2) = (v.2.2 ^ 2)⁻¹
  unfold d
  calc
    _ = (v.2.2 ^ 2 - v.1 ^ 2 - v.2.1 ^ 2) / v.2.2 ^ 2 := by
      dsimp only
      field_simp [ht.ne']
      <;> ring
    _ = _ := by
      rw [show v.2.2 ^ 2 - v.1 ^ 2 - v.2.1 ^ 2 = 1 by linear_combination -hf, one_div]

theorem project_d_pos (z : ℍ) : 0 < d (project z) := by
  rw [project_defect]
  exact inv_pos.mpr (sq_pos_of_pos (HyperbolicPolygons.Coordinates.coord_time_pos z))

theorem lift_project (z : ℍ) : lift (project z) (project_d_pos z) = z := by
  apply HyperbolicPolygons.Coordinates.coord_injective
  have ht := HyperbolicPolygons.Coordinates.coord_time_pos z
  rw [lift_coord, project_defect, Real.sqrt_inv, Real.sqrt_sq ht.le]
  dsimp only [project]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> field_simp [ht.ne'] <;> ring

def jacobianMatrix (p : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / denominator p, p.1 / (denominator p) ^ 2;
    -p.1 / (Real.sqrt (d p) * denominator p),
    ((Real.sqrt (d p)) ^ 2 - p.2 * denominator p) /
      (Real.sqrt (d p) * (denominator p) ^ 2)]

def differential (p : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    (jacobianMatrix p)).toContinuousLinearMap

private theorem differential_apply (p v : Plane) :
    differential p v =
      (1 / denominator p * v.1 + p.1 / (denominator p) ^ 2 * v.2,
       -p.1 / (Real.sqrt (d p) * denominator p) * v.1 +
         ((Real.sqrt (d p)) ^ 2 - p.2 * denominator p) /
           (Real.sqrt (d p) * (denominator p) ^ 2) * v.2) :=
  Matrix.toLin_finTwoProd_apply _ _ _ _ v

/-- The displayed matrix gives the actual Fréchet derivative of the inverse chart. -/
theorem coordinates_hasFDerivAt (p : Plane) (hp : 0 < d p) :
    HasFDerivAt coordinates (differential p) p := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have hd : HasFDerivAt d _ p := ((hx.mul hx).const_sub 1).sub (hy.mul hy)
  have hk : HasFDerivAt denominator _ p := hy.const_sub 1
  have hn := (denominator_pos p hp).ne'
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt p hk
  convert (hx.mul hi).prodMk ((hd.sqrt hp.ne').mul hi) using 1
  · funext q
    exact Prod.ext (div_eq_mul_inv _ _) (div_eq_mul_inv _ _)
  · apply ContinuousLinearMap.ext
    intro v
    rw [differential_apply]
    apply Prod.ext <;>
      simp [IsAddApply.add_apply, IsSubApply.sub_apply,
        IsNegApply.neg_apply, IsSMulApply.smul_apply, smul_eq_mul] <;>
      field_simp [hn, (Real.sqrt_pos.mpr hp).ne'] <;> ring

private def dot (v u : Plane) : ℝ := v.1 * u.1 + v.2 * u.2
private def aNumerator (p v : Plane) : ℝ := denominator p * v.1 + p.1 * v.2
private def bNumerator (p v : Plane) : ℝ := d p * v.2 - denominator p * dot p v

private theorem differential_fraction (p v : Plane) (hp : 0 < d p) :
    differential p v =
      (aNumerator p v / (denominator p) ^ 2,
       bNumerator p v / (Real.sqrt (d p) * (denominator p) ^ 2)) := by
  rw [differential_apply, Real.sq_sqrt hp.le]
  apply Prod.ext <;> dsimp only [aNumerator, bNumerator, dot] <;>
    field_simp [(denominator_pos p hp).ne', (Real.sqrt_pos.mpr hp).ne'] <;> ring

private theorem metric_numerator (p v u : Plane) :
    d p * (aNumerator p v * aNumerator p u) + bNumerator p v * bNumerator p u =
      (denominator p) ^ 2 * (d p * dot v u + dot p v * dot p u) := by
  simp only [aNumerator, bNumerator, d, denominator, dot]
  ring

/-- The differential pullback of the actual upper-half-plane metric. -/
theorem pullback_metric (p v u : Plane) (hp : 0 < d p) :
    ThinPartFermi.upperMetric (lift p hp)
      (fderiv ℝ coordinates p v) (fderiv ℝ coordinates p u) =
      (v.1 * u.1 + v.2 * u.2) / d p +
        (p.1 * v.1 + p.2 * v.2) * (p.1 * u.1 + p.2 * u.2) / (d p) ^ 2 := by
  rw [(coordinates_hasFDerivAt p hp).fderiv, ThinPartFermi.upperMetric, lift_im,
    differential_fraction p v hp, differential_fraction p u hp]
  dsimp only [coordinates]
  have hs := (Real.sqrt_pos.mpr hp).ne'
  have hk := (denominator_pos p hp).ne'
  calc
    _ = ((Real.sqrt (d p)) ^ 2 * (aNumerator p v * aNumerator p u) +
        bNumerator p v * bNumerator p u) /
        ((Real.sqrt (d p)) ^ 4 * (denominator p) ^ 2) := by
      field_simp [hs, hk]
      <;> ring
    _ = _ := by
      have hpow : (Real.sqrt (d p)) ^ 4 = (d p) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hp.le]
      rw [hpow, Real.sq_sqrt hp.le, metric_numerator]
      unfold dot
      field_simp [hp.ne', hk]
      <;> ring

/-- The actual inverse chart is orientation preserving with this planar Jacobian. -/
theorem jacobian_det (p : Plane) (hp : 0 < d p) :
    LinearMap.det (fderiv ℝ coordinates p).toLinearMap =
      1 / (Real.sqrt (d p) * (denominator p) ^ 2) := by
  rw [(coordinates_hasFDerivAt p hp).fderiv]
  change LinearMap.det (Matrix.toLin (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ) (jacobianMatrix p)) = _
  rw [LinearMap.det_toLin, Matrix.det_fin_two]
  simp only [jacobianMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.sq_sqrt hp.le]
  field_simp [(denominator_pos p hp).ne', (Real.sqrt_pos.mpr hp).ne'] <;>
    simp only [d, denominator] <;> ring

def outer (p : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.vecMulVec ![p.1, p.2] ![p.1, p.2]

def metric (p : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  (d p)⁻¹ • 1 + ((d p) ^ 2)⁻¹ • outer p

private theorem metric_entries (p : Plane) (hp : 0 < d p) :
    metric p =
      !![(d p + p.1 ^ 2) / (d p) ^ 2, p.1 * p.2 / (d p) ^ 2;
        p.2 * p.1 / (d p) ^ 2, (d p + p.2 ^ 2) / (d p) ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metric, outer, Matrix.one_fin_two, Matrix.vecMulVec_apply, Matrix.smul_apply,
      smul_eq_mul] <;>
    field_simp [hp.ne'] <;> ring

def basisVector (i : Fin 2) : Plane := ![(1, 0), (0, 1)] i

def gram (p : Plane) (hp : 0 < d p) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ThinPartFermi.upperMetric (lift p hp)
    (fderiv ℝ coordinates p (basisVector i)) (fderiv ℝ coordinates p (basisVector j))

/-- The pulled-back Gram matrix is literally `d⁻¹ I + d⁻² xxᵀ`. -/
theorem gram_eq_metric (p : Plane) (hp : 0 < d p) : gram p hp = metric p := by
  rw [metric_entries p hp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, basisVector, pullback_metric] <;> field_simp [hp.ne'] <;> ring

theorem gram_det (p : Plane) (hp : 0 < d p) : (gram p hp).det = ((d p) ^ 3)⁻¹ := by
  rw [gram_eq_metric p hp, metric_entries p hp, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hp.ne'] <;> simp only [d] <;> ring

theorem gram_area (p : Plane) (hp : 0 < d p) :
    Real.sqrt (gram p hp).det = 1 / (d p * Real.sqrt (d p)) := by
  have hpow : Real.sqrt ((d p) ^ 3) = d p * Real.sqrt (d p) := by
    rw [show (d p) ^ 3 = (d p) ^ 2 * d p by ring,
      Real.sqrt_mul (sq_nonneg (d p)), Real.sqrt_sq hp.le]
  rw [gram_det p hp, Real.sqrt_inv, hpow, one_div]

/-- The same area factor comes from the library's conformal volume density and the
ordinary planar Jacobian. -/
theorem pullback_volume_density (p : Plane) (hp : 0 < d p) :
    (ThinPartFermi.volumeDensity (lift p hp)).toReal *
      |LinearMap.det (fderiv ℝ coordinates p).toLinearMap| =
        Real.sqrt (gram p hp).det := by
  have hpos : 0 < 1 / (Real.sqrt (d p) * (denominator p) ^ 2) :=
    one_div_pos.mpr (mul_pos (Real.sqrt_pos.mpr hp) (sq_pos_of_pos (denominator_pos p hp)))
  rw [ThinPartFermi.volumeDensity_real, lift_im, jacobian_det p hp,
    abs_of_pos hpos, gram_area p hp]
  dsimp only [coordinates]
  calc
    _ = 1 / ((Real.sqrt (d p)) ^ 2 * Real.sqrt (d p)) := by
      field_simp [(Real.sqrt_pos.mpr hp).ne', (denominator_pos p hp).ne']
      <;> ring
    _ = _ := by rw [Real.sq_sqrt hp.le]

private theorem complement_entries (p : Plane) :
    1 - outer p = !![1 - p.1 ^ 2, -p.1 * p.2; -p.2 * p.1, 1 - p.2 ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [outer, Matrix.one_fin_two, Matrix.vecMulVec_apply] <;> ring

theorem gram_inv (p : Plane) (hp : 0 < d p) :
    (gram p hp)⁻¹ = d p • (1 - outer p) := by
  apply Matrix.inv_eq_right_inv
  rw [gram_eq_metric p hp, metric_entries p hp, complement_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_fin_two, Matrix.smul_apply,
      smul_eq_mul] <;>
    field_simp [hp.ne'] <;> simp only [d] <;> ring

/-- The literal `_klein_hat` factor `(I - xxᵀ)/sqrt(d)`. -/
theorem gram_weighted_inv (p : Plane) (hp : 0 < d p) :
    Real.sqrt (gram p hp).det • (gram p hp)⁻¹ =
      (Real.sqrt (d p))⁻¹ • (1 - outer p) := by
  rw [gram_area p hp, gram_inv p hp, smul_smul]
  congr 1
  field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne'] <;> ring

/-- The entries used by `_klein_hat` in its symmetric matrix representation. -/
theorem gram_weighted_inv_entries (p : Plane) (hp : 0 < d p) :
    Real.sqrt (gram p hp).det • (gram p hp)⁻¹ =
      !![(1 - p.1 ^ 2) / Real.sqrt (d p), -(p.1 * p.2) / Real.sqrt (d p);
        -(p.1 * p.2) / Real.sqrt (d p), (1 - p.2 ^ 2) / Real.sqrt (d p)] := by
  rw [gram_weighted_inv p hp, complement_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv] <;> ring

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity
