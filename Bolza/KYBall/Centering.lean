/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SchurMass

namespace Bolza.KYBall.Centering

variable {H V : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup V] [Module ℝ V]

/-- Centering commutes with a form pullback by a constant-preserving map. -/
theorem map_center (f : H →ₗ[ℝ] V) (M : LinearMap.BilinForm ℝ V)
    (oneH : H) (oneV : V) (hone : f oneH = oneV) (u : H) :
    f (SchurMass.center (M.compl₁₂ f f) oneH u) = SchurMass.center M oneV (f u) := by
  rw [SchurMass.center_apply, SchurMass.center_apply, map_sub, map_smul]
  simp only [LinearMap.compl₁₂_apply, hone]

/-- The centered mass variational bound pulls back along the same map
as the energy and the constant function. -/
theorem pullback_bound (f : H →ₗ[ℝ] V) (M Q : LinearMap.BilinForm ℝ V)
    (oneH : H) (oneV : V) (lambda : ℝ) (hone : f oneH = oneV) (ht : M oneV oneV ≠ 0)
    (hQ : ∀ v : V, Q (SchurMass.center M oneV v) (SchurMass.center M oneV v) = Q v v)
    (hvar : ∀ v : V, M oneV v = 0 → lambda * M v v ≤ Q v v) (u : H) :
    lambda * SchurMass.form (M.compl₁₂ f f) oneH u u ≤ (Q.compl₁₂ f f) u u := by
  let z := SchurMass.center M oneV (f u)
  have hz : M oneV z = 0 := SchurMass.centered_orthogonal M oneV ht (f u)
  change lambda * M (f (SchurMass.center (M.compl₁₂ f f) oneH u))
    (f (SchurMass.center (M.compl₁₂ f f) oneH u)) ≤ Q (f u) (f u)
  rw [map_center f M oneH oneV hone u]
  exact (hvar z hz).trans_eq (hQ (f u))

end Bolza.KYBall.Centering
