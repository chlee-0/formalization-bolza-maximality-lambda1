/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.YangYau.DegreeEnergyBase
import TauCeti.Geometry.Manifold.Instances.OnePoint.Sphere

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.RoundSphereIdentification

open Bundle ComplexConjugate
open scoped Bundle ContDiff InnerProductSpace Manifold Topology TauCeti.ComplexManifold
open DegreeEnergyBase (RoundSphere)

/-- The pinned analytic identification sends the point at infinity
to the north pole of the unit round sphere. -/
def diffeomorph : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℝ, ℂ), 𝓡 2⟯ RoundSphere :=
  OnePoint.diffeomorphSphere (OnePoint.homeomorphSphere OnePoint.infty) OnePoint.sphereCoordsIsometry

/-- The target identification is smooth in the underlying real models. -/
theorem smooth : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ diffeomorph :=
  diffeomorph.contMDiff.of_le le_top

/-- The round metric in the preferred complex chart is a scalar
multiple of the Euclidean pairing. -/
theorem inner_mfderiv (x : OnePoint ℂ) (u v : ℂ) :
    ⟪mfderiv 𝓘(ℝ, ℂ) (𝓡 2) diffeomorph x u,
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) diffeomorph x v⟫_ℝ =
    (4 * Real.pi * OnePoint.fubiniStudyDensity (chartAt ℂ x x)) * (conj u * v).re := by
  change
    ⟪mfderiv 𝓘(ℝ, ℂ) (𝓡 2)
        (OnePoint.diffeomorphSphere (OnePoint.homeomorphSphere OnePoint.infty) OnePoint.sphereCoordsIsometry) x u,
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2)
        (OnePoint.diffeomorphSphere (OnePoint.homeomorphSphere OnePoint.infty) OnePoint.sphereCoordsIsometry) x v⟫_ℝ = _
  simp only [OnePoint.inner_mfderiv_diffeomorphSphere, OnePoint.eval₂_fubiniStudyForm_I_mul, mul_assoc]

#print axioms diffeomorph
#print axioms smooth
#print axioms inner_mfderiv

end Bolza.PaperSkeleton.YangYau.RoundSphereIdentification
