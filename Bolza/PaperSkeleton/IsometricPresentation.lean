/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
public import Bolza.ThinPartIsometryAnalytic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.IsometricPresentation

open Bundle Model ThinPartFermi ThinPartFermiCovering ThinPartIsometryAnalytic
open scoped UpperHalfPlane ContDiff Manifold

local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, Plane)

/-- The re-presented projection is locally an analytic diffeomorphism. -/
theorem projection_localDiffeo (Y : Surface) (g : ℍ ≃ᵢ ℍ) :
    IsLocalDiffeomorph C P ω (Y.projection ∘ g) := by
  let d : Diffeomorph C C ℍ ℍ ω :=
    { toEquiv := g.toEquiv
      contMDiff_toFun := isometry_analytic g
      contMDiff_invFun := isometry_analytic g.symm }
  intro z
  exact IsLocalDiffeomorphAt.comp P Y.carrier (d.isLocalDiffeomorph z) (Y.localDiffeo (g z))

/-- The re-presented projection pulls back the original tangent metric to
the native half-plane metric. -/
theorem projection_pullback (Y : Surface) (g : ℍ ≃ᵢ ℍ) (z : ℍ)
    (v w : TangentSpace C z) :
    @inner ℝ (TangentSpace P ((Y.projection ∘ g) z)) _
        (mfderiv C P (Y.projection ∘ g) z v) (mfderiv C P (Y.projection ∘ g) z w) =
      upperMetric z (realTangent z v) (realTangent z w) := by
  have hg := (isometry_analytic g).mdifferentiable (by simp) z
  have hpr := Y.localDiffeo.mdifferentiable (by simp) (g z)
  rw [mfderiv_comp z hpr hg]
  change @inner ℝ (TangentSpace P (Y.projection (g z))) _
      (mfderiv C P Y.projection (g z) (mfderiv C C g z v))
      (mfderiv C P Y.projection (g z) (mfderiv C C g z w)) = _
  exact (Y.pullback (g z) (mfderiv C C g z v) (mfderiv C C g z w)).trans
    (tangent_metric g z v w)

/-- Present the original metric and atlas of `Y` over the single native action
of `X`, with quotient map `X.quotient.trans F` and projection `Y.projection ∘ g`. -/
def presentOver (X Y : Surface) (F : X.carrier ≃ₜ Y.carrier)
    (g : ℍ ≃ᵢ ℍ) (hg : ∀ z, Y.projection (g z) = F (X.projection z)) : Surface :=
  { Y with
    group := X.group
    disjoint := X.disjoint
    projection := Y.projection ∘ g
    quotient := X.quotient.trans F
    projection_eq := fun z => (congrArg F (X.projection_eq z)).trans (hg z).symm
    localDiffeo := projection_localDiffeo Y g
    pullback := projection_pullback Y g
    orientation := X.orientation }

/-- The installed metric, atlas and measure data are the original ones, and
the regularity instance used by the intrinsic spectral definition is a proof. -/
theorem lambda1_presentOver (X Y : Surface) (F : X.carrier ≃ₜ Y.carrier)
    (g : ℍ ≃ᵢ ℍ) (hg : ∀ z, Y.projection (g z) = F (X.projection z)) :
    lambda1 (presentOver X Y F g hg) = lambda1 Y := by
  unfold lambda1
  rfl

end Bolza.PaperSkeleton.IsometricPresentation
