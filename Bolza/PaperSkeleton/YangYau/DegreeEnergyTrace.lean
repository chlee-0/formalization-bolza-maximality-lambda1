/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.DegreeEnergyBase
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.YangYau.DegreeEnergyTrace

open Bundle TauCeti
open scoped BigOperators ContDiff Manifold
open Model ThinPartFermi DegreeEnergyBase

local notation "P" => 𝓘(ℝ, Plane)

private theorem gradient_coordinate_pair {X : Surface} {f : X.carrier → RoundSphere}
    (hf : ContMDiff P (𝓡 2) ∞ f) (x : X.carrier)
    (v : TangentSpace P x) (i : Fin 3) :
    inner ℝ (TauCeti.Manifold.mgradient P (coordinate f i) x) v =
      (mvfderiv P (Subtype.val ∘ f) x v : EuclideanSpace ℝ (Fin 3)) i := by
  rw [TauCeti.Manifold.inner_mgradient]
  exact (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => ℝ) i).mvfderiv_comp_apply
    ((contMDiff_coe_sphere.comp hf).mdifferentiableAt (by simp)) v

/-- At each point the three scalar gradient squares trace the pullback round metric
in a two-vector orthonormal basis of the installed source metric. -/
theorem coordinate_gradient_trace {X : Surface} {f : X.carrier → RoundSphere}
    (hf : ContMDiff P (𝓡 2) ∞ f) {a : X.carrier → ℝ}
    (ha : ConformalFactor X f a) (x : X.carrier) :
    (∑ i, ‖TauCeti.Manifold.mgradient P (coordinate f i) x‖ ^ 2) = 2 * a x := by
  classical
  have hdim : Module.finrank ℝ (TangentSpace P x) = 2 := plane_finrank
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace P x) :=
    (stdOrthonormalBasis ℝ (TangentSpace P x)).reindex (finCongr hdim)
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 2,
        (inner ℝ (TauCeti.Manifold.mgradient P (coordinate f i) x) (b j)) ^ 2 :=
      Finset.sum_congr rfl fun i _ => (b.sum_sq_inner_left _).symm
    _ = ∑ j : Fin 2, ‖(mvfderiv P (Subtype.val ∘ f) x (b j) :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [gradient_coordinate_pair hf]
      exact (EuclideanSpace.real_norm_sq_eq _).symm
    _ = ∑ _j : Fin 2, a x := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← real_inner_self_eq_norm_sq,
        ← inner_mfderiv_sphere (hf.mdifferentiableAt (by simp)) (b j) (b j),
        ha x, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
    _ = 2 * a x := by simp [Fin.sum_univ_two, two_mul]

theorem coordinate_gradient_sq_continuous {X : Surface} {f : X.carrier → RoundSphere}
    (hf : ContMDiff P (𝓡 2) ∞ f) (i : Fin 3) :
    Continuous (fun x => ‖TauCeti.Manifold.mgradient P (coordinate f i) x‖ ^ 2) := by
  letI := continuousMetric X
  exact TauCeti.Manifold.continuous_norm_sq_mgradient ((coordinate_smooth hf i).of_le (by simp))

/-- Smoothness of the conformal map makes the scalar factor continuous,
including wherever it vanishes. -/
theorem conformalFactor_continuous {X : Surface} {f : X.carrier → RoundSphere}
    (hf : ContMDiff P (𝓡 2) ∞ f) {a : X.carrier → ℝ}
    (ha : ConformalFactor X f a) : Continuous a := by
  have he : a = fun x => (∑ i, ‖TauCeti.Manifold.mgradient P (coordinate f i) x‖ ^ 2) / 2 := by
    funext x
    rw [coordinate_gradient_trace hf ha]
    ring
  rw [he]
  exact (continuous_finsetSum _ fun i _ => coordinate_gradient_sq_continuous hf i).div_const _

end Bolza.PaperSkeleton.YangYau.DegreeEnergyTrace
