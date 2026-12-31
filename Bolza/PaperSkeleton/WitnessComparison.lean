/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Reference
public import Bolza.PaperSkeleton.SystoleGeodesic.SurfaceMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.WitnessComparison

open Model Reference BolzaCoverUniqueness
open ThinPartEmbeddedCollar ThinPartIsometryAnalytic ThinPartAmbientLengthMetric
open scoped UpperHalfPlane

private theorem inverse_conj_mem (B B' : BolzaWitness) (h : ℍ ≃ᵢ ℍ)
    (hh : h ∈ B.geometry.group) :
    let J := witnessIsometry B.geometry B'.geometry
    J⁻¹ * h * J ∈ B'.geometry.group := by
  let J := witnessIsometry B.geometry B'.geometry
  change J⁻¹ * h * J ∈ B'.geometry.group
  apply deck_mem B'.geometry
  intro z
  have project (w : ℍ) : B.geometry.projection (J w) = B'.geometry.projection w :=
    witnessIsometry_project B.geometry B'.geometry w
  rw [← project ((J⁻¹ * h * J) z), ← project z]
  simpa only [IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self] using
    (deck_project B.geometry ⟨h, hh⟩ (J z))

/-- The witness isometry conjugates the two deck groups. -/
theorem group_conj (B B' : BolzaWitness) (g : ℍ ≃ᵢ ℍ) :
    let J := witnessIsometry B.geometry B'.geometry
    g ∈ B'.geometry.group ↔ J * g * J⁻¹ ∈ B.geometry.group := by
  let J := witnessIsometry B.geometry B'.geometry
  change g ∈ B'.geometry.group ↔ J * g * J⁻¹ ∈ B.geometry.group
  refine ⟨conj_mem B.geometry B'.geometry g, fun hg => ?_⟩
  have h : J⁻¹ * (J * g * J⁻¹) * J ∈ B'.geometry.group := inverse_conj_mem B B' _ hg
  simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h

private def deckEquiv (B B' : BolzaWitness) : B'.geometry.group ≃ B.geometry.group := by
  let J := witnessIsometry B.geometry B'.geometry
  exact
    { toFun := fun g => ⟨J * (g : ℍ ≃ᵢ ℍ) * J⁻¹, (group_conj B B' g).mp g.property⟩
      invFun := fun h => ⟨J⁻¹ * (h : ℍ ≃ᵢ ℍ) * J, inverse_conj_mem B B' h h.property⟩
      left_inv := fun g => Subtype.ext (by
        change J⁻¹ * (J * (g : ℍ ≃ᵢ ℍ) * J⁻¹) * J = (g : ℍ ≃ᵢ ℍ)
        simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left])
      right_inv := fun h => Subtype.ext (by
        change J * (J⁻¹ * (h : ℍ ≃ᵢ ℍ) * J) * J⁻¹ = (h : ℍ ≃ᵢ ℍ)
        simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]) }

private theorem orbit_edist (B B' : BolzaWitness) (u v : ℍ) :
    let J := witnessIsometry B.geometry B'.geometry
    (⨅ g : B'.geometry.group, edist u ((g : ℍ ≃ᵢ ℍ) v)) =
      ⨅ h : B.geometry.group, edist (J u) ((h : ℍ ≃ᵢ ℍ) (J v)) := by
  dsimp only
  apply Equiv.iInf_congr (deckEquiv B B')
  intro g
  let J := witnessIsometry B.geometry B'.geometry
  change edist (J u) ((J * (g : ℍ ≃ᵢ ℍ) * J⁻¹) (J v)) = edist u ((g : ℍ ≃ᵢ ℍ) v)
  simpa only [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self] using
    (J.edist_eq u ((g : ℍ ≃ᵢ ℍ) v))

private theorem projection_intrinsic_edist (X : Surface) (u v : ℍ) :
    @edist X.carrier (intrinsicPseudoMetric X).toEDist (X.projection u) (X.projection v) =
      ⨅ g : X.group, edist u ((g : ℍ ≃ᵢ ℍ) v) := by
  letI := emetric X.group X.disjoint (groups_analytic X.group)
  letI := intrinsicPseudoMetric X
  have hq : Isometry X.quotient := SystoleGeodesic.SurfaceMetric.quotient_isometry X
  rw [← X.projection_eq u, ← X.projection_eq v]
  exact (hq.edist_eq _ _).trans
    (projection_edist X.group X.disjoint (groups_analytic X.group) u v)

private theorem intrinsic_edist_eq (B B' : BolzaWitness) (x y : GluedCurve.Space) :
    @edist GluedCurve.Space (intrinsicPseudoMetric (surface B)).toEDist x y =
      @edist GluedCurve.Space (intrinsicPseudoMetric (surface B')).toEDist x y := by
  let J := witnessIsometry B.geometry B'.geometry
  obtain ⟨u, hu⟩ := T3NativeWPCover.surjective B'.geometry x
  obtain ⟨v, hv⟩ := T3NativeWPCover.surjective B'.geometry y
  have hx : (surface B).projection (J u) = x :=
    (witnessIsometry_project B.geometry B'.geometry u).trans hu
  have hy : (surface B).projection (J v) = y :=
    (witnessIsometry_project B.geometry B'.geometry v).trans hv
  calc
    _ = (⨅ h : B.geometry.group, edist (J u) ((h : ℍ ≃ᵢ ℍ) (J v))) := by
      rw [← hx, ← hy]
      exact projection_intrinsic_edist (surface B) (J u) (J v)
    _ = (⨅ g : B'.geometry.group, edist u ((g : ℍ ≃ᵢ ℍ) v)) := (orbit_edist B B' u v).symm
    _ = _ := by
      rw [← hu, ← hv]
      exact (projection_intrinsic_edist (surface B') u v).symm

/-- The identity on the glued curve preserves the two intrinsic surface distances. -/
theorem surface_isometric (B B' : BolzaWitness) : Isometric (surface B) (surface B') := by
  exact Nonempty.intro (@IsometryEquiv.mk GluedCurve.Space GluedCurve.Space
    (intrinsicPseudoMetric (surface B)) (intrinsicPseudoMetric (surface B'))
    (Equiv.refl GluedCurve.Space) (fun x y => (intrinsic_edist_eq B B' x y).symm))

/-- The isometric-spectrum input identifies the scalar reference eigenvalue. -/
theorem lambda1_eq (B B' : BolzaWitness) (h : Model.IsometricSpectrum) :
    lambda1 (surface B) = lambda1 (surface B') :=
  h (surface B) (surface B') (surface_isometric B B')

/-- An isometry to one reference surface gives an isometry to the other. -/
theorem isometric_to_surface (B B' : BolzaWitness) (X : Surface)
    (h : Isometric X (surface B)) : Isometric X (surface B') :=
  h.trans (surface_isometric B B')

end Bolza.PaperSkeleton.WitnessComparison
