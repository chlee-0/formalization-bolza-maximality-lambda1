/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.IsometricLift
public import Bolza.PaperSkeleton.IsometricLiftMetric
public import Bolza.PaperSkeleton.IsometricPresentation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.IsometricSpectrum

open Model IsometricLift IsometricLiftMetric IsometricPresentation
open scoped UpperHalfPlane

private theorem lambda1_eq_native (X : Surface) :
    lambda1 X = ThinPartSourceThin.firstValue X.group X.disjoint X.quotient
      (ThinPartAmbientL2.canonicalCover X.group X.disjoint) := by
  letI := regularMetric X
  exact ThinPartIntrinsicSpectrum.lambda1_eq_firstValue X.group X.disjoint X.projection
    X.quotient X.projection_eq X.localDiffeo X.pullback _

/-- The intrinsic first positive value is carried by every metric isometry,
including orientation-reversing isometries. -/
theorem isometricSpectrum : Model.IsometricSpectrum := by
  intro X Y h
  obtain ⟨F⟩ := h
  let e : X.carrier ≃ₜ Y.carrier := @IsometryEquiv.toHomeomorph X.carrier Y.carrier
    (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y) F
  have he : @Isometry X.carrier Y.carrier (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y) e :=
    @IsometryEquiv.isometry X.carrier Y.carrier (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y) F
  obtain ⟨b, hb⟩ := Model.projection_surjective Y (e (X.projection UpperHalfPlane.I))
  obtain ⟨L, _, hL, hLi⟩ := exists_liftHomeomorph X Y e UpperHalfPlane.I b hb.symm
  let g : ℍ ≃ᵢ ℍ := { L.toEquiv with isometry_toFun := lift_isometry X Y e he L hL hLi }
  have hg (z : ℍ) : Y.projection (g z) = e (X.projection z) := hL z
  let Y' := presentOver X Y e g hg
  calc
    lambda1 X = ThinPartSourceThin.firstValue X.group X.disjoint X.quotient
        (ThinPartAmbientL2.canonicalCover X.group X.disjoint) := lambda1_eq_native X
    _ = ThinPartSourceThin.firstValue Y'.group Y'.disjoint Y'.quotient
        (ThinPartAmbientL2.canonicalCover Y'.group Y'.disjoint) := by
      -- The quotient homeomorphisms supply proofs of compactness and finite volume.
      unfold ThinPartSourceThin.firstValue
      rfl
    _ = lambda1 Y' := (lambda1_eq_native Y').symm
    _ = lambda1 Y := lambda1_presentOver X Y e g hg

end Bolza.PaperSkeleton.IsometricSpectrum
