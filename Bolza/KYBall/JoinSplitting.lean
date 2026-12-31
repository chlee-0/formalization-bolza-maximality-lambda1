/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinDirection
import Bolza.KYBall.Splitting
import Bolza.T3NativeH1Coefficient

noncomputable section

namespace Bolza.KYBall.JoinSplitting

open GluedCurve MeasureTheory WPNativeBolzaEvaluation Budgets
open scoped ENNReal

private theorem native_add (G : Geometry) (x y u v : Triple) :
    T3NativeFullEnergy.nativeMu G (x + u) (y + v) =
      T3NativeFullEnergy.nativeMu G x y + T3NativeFullEnergy.nativeMu G u v := by
  funext p
  simp only [Pi.add_apply, JoinDirection.direction_decomposition,
    HarmonicBasis.directionCoefficient, Complex.ofReal_add, add_mul, Finset.sum_add_distrib,
    mul_add]
  ring

private theorem native_smul (G : Geometry) (r : ℝ) (x y : Triple) :
    T3NativeFullEnergy.nativeMu G (r • x) (r • y) = r • T3NativeFullEnergy.nativeMu G x y := by
  funext p
  simp only [Pi.smul_apply, JoinDirection.direction_decomposition, smul_eq_mul,
    HarmonicBasis.directionCoefficient, Complex.ofReal_mul, Complex.real_smul, mul_assoc,
    ← Finset.mul_sum]
  ring

private theorem mixed_integrable {G : Geometry}
    {A : ThinPartAmbientL2.Cover G.group G.disjoint} (hS : S_B)
    (P : Inputs.Frame G A) (x y : Triple) (i j : Fin 3) :
    Integrable (fun p => (T3NativeFullEnergy.nativeMu G x y p *
      Reference.gradient G (P.phi i) p * Reference.gradient G (P.phi j) p).re)
      (BolzaSpectralInput.nativeVolume G) := by
  obtain ⟨_, hg, _, _⟩ := T3NativeH1Coefficient.quotient_admission G A
  have hm (k : Fin 3) :
      MemLp (Reference.gradient G (P.phi k)) 2 (BolzaSpectralInput.nativeVolume G) :=
    MemLp.ae_eq (T3NativeH1Coefficient.smooth_raw_ae G A (P.phi k) (P.smooth k))
      (hg (Reference.lift G A (P.phi k) (P.smooth k)))
  exact GradientForm.variation_integrable
    (T3NativeAnalyticInputsBoundEq.measurable G x y).aestronglyMeasurable
    (ae_of_all _ (T3NativeAnalyticInputsBoundEq.pointwise_bound hS G x y)) (hm i) (hm j)

private theorem form_add {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (hS : S_B) (P : Inputs.Frame G A) (x y u v : Triple) (i j : Fin 3) :
    B P (x + u) (y + v) i j = B P x y i j + B P u v i j := by
  unfold B Inputs.Q1 FormPullback.variation
  rw [native_add]
  simp only [Pi.add_apply, add_mul, Complex.add_re]
  rw [integral_add (mixed_integrable hS P x y i j) (mixed_integrable hS P u v i j)]
  ring

/-- The physical first-variation matrix is linear in the pair of real directions. -/
def splitMatrix {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (hS : S_B) (P : Inputs.Frame G A) : (Triple × Triple) →ₗ[ℝ] Mat where
  toFun v := B P v.1 v.2
  map_add' v w := by
    ext i j
    exact form_add hS P v.1 v.2 w.1 w.2 i j
  map_smul' r v := by
    ext i j
    change B P (r • v.1) (r • v.2) i j = r * B P v.1 v.2 i j
    unfold B Inputs.Q1
    rw [native_smul]
    simpa only [one_smul, mul_one] using
      FormPullback.variation_smul (BolzaSpectralInput.nativeVolume G) r 1 1
        (T3NativeFullEnergy.nativeMu G v.1 v.2) (Reference.gradient G (P.phi i))
        (Reference.gradient G (P.phi j))

/-- The native first variation at the imaginary third axis is the KY coefficient. -/
theorem alpha_eq {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (P : Inputs.Frame G A) : B P 0 (SignedRotation.axis 2) 0 1 = Inputs.alpha P := by
  have hCoefficient : T3NativeFullEnergy.nativeMu G 0 (SignedRotation.axis 2) =
      fun p => Complex.I * Inputs.mu G 2 p :=
    funext (JoinDirection.imaginary_axis G 2)
  exact congrArg (fun ν : Space → ℂ => Inputs.Q1 G ν (P.phi 0) (P.phi 1)) hCoefficient

/-- The KY form of the first-variation matrix,
from native integrated rotation and antipodal covariance. -/
theorem split_matrix_of_upstream {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (hS : S_B) (P : Inputs.Frame G A)
    (hrot : ∀ (g : SignedRotation.Rotation) x y,
      B P (SignedRotation.D g x) (SignedRotation.D g y) = RotationMatrix.rotationMatrix g * B P x y *
        (RotationMatrix.rotationMatrix g).transpose)
    (hanti : ∀ x y, B P (-x) y = B P x y)
    (x y : Triple) : B P x y = Inputs.alpha P • O y := by
  have hsym : ∀ x y, (splitMatrix hS P (x, y)).IsSymm := by
    intro x y
    ext i j
    exact FormPullback.variation_symm (BolzaSpectralInput.nativeVolume G)
      (T3NativeFullEnergy.nativeMu G x y) (Reference.gradient G (P.phi j))
      (Reference.gradient G (P.phi i))
  have hsplit := Splitting.ky_split (splitMatrix hS P) hsym hrot hanti x y
  change B P x y = B P 0 (SignedRotation.axis 2) 0 1 • O y at hsplit
  rw [alpha_eq P] at hsplit
  exact hsplit

end Bolza.KYBall.JoinSplitting
