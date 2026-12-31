/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.DegreeEnergyBase

open Bundle
open scoped ContDiff Manifold
open Model ThinPartFermi

abbrev RoundSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

instance roundSphereFinrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

def coordinate {X : Surface} (f : X.carrier → RoundSphere) (i : Fin 3) (x : X.carrier) : ℝ :=
  (f x : EuclideanSpace ℝ (Fin 3)) i

theorem coordinate_smooth {X : Surface} {f : X.carrier → RoundSphere}
    (hf : ContMDiff 𝓘(ℝ, Plane) (𝓡 2) ∞ f) (i : Fin 3) :
    ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ) ∞ (coordinate f i) :=
  ((PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => ℝ) i).contDiff.contMDiff.comp
    (contMDiff_coe_sphere.comp hf))

/-- The squared dilation compares the installed source metric with the induced round
metric. The defining identity also makes sense for the zero differential. -/
def ConformalFactor (X : Surface) (f : X.carrier → RoundSphere)
    (a : X.carrier → ℝ) : Prop :=
  ∀ (x : X.carrier) (v w : TangentSpace 𝓘(ℝ, Plane) x),
    inner ℝ (mfderiv 𝓘(ℝ, Plane) (𝓡 2) f x v) (mfderiv 𝓘(ℝ, Plane) (𝓡 2) f x w) =
      a x * inner ℝ v w

theorem plane_finrank : Module.finrank ℝ Plane = 2 := by
  change Module.finrank ℝ (ℝ × ℝ) = 2
  simp [Module.finrank_prod]

theorem conformalFactor_nonneg {X : Surface} {f : X.carrier → RoundSphere}
    {a : X.carrier → ℝ} (ha : ConformalFactor X f a) (x : X.carrier) : 0 ≤ a x := by
  let v : TangentSpace 𝓘(ℝ, Plane) x := (1, 0)
  have hv : v ≠ 0 := by
    change ((1, 0) : Plane) ≠ 0
    simp
  apply nonneg_of_mul_nonneg_left _ (real_inner_self_pos.mpr hv)
  rw [← ha x v v]
  exact real_inner_self_nonneg

end Bolza.PaperSkeleton.YangYau.DegreeEnergyBase
