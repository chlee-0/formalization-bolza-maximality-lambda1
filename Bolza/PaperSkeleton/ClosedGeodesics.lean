/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Geodesics
public import Bolza.ThinPartNativeMinimum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ClosedGeodesics

open Model Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartUniformizingAction
open ThinPartHyperbolicNormalForm

/-- Translation length in the displacement normalization of the native hyperbolic metric. -/
def translationLength (X : Surface) (g : X.group) : ℝ :=
  ⨅ z : ℍ, dist z ((g : ℍ ≃ᵢ ℍ) z)

theorem translationLength_le (X : Surface) (g : X.group) (z : ℍ) :
    translationLength X g ≤ dist z ((g : ℍ ≃ᵢ ℍ) z) :=
  ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact dist_nonneg⟩ z

/-- Coordinates sending the positive vertical translation of length `translationLength X g`
to the given native motion, with its orientation. -/
structure AxisData (X : Surface) (g : X.group) where
  matrix : SL(2, ℝ)
  positive : 0 < translationLength X g
  conjugacy : (nativeSL2 matrix)⁻¹ * (g : ℍ ≃ᵢ ℍ) * nativeSL2 matrix =
    nativeSL2 (periodMatrix (translationLength X g))
  displacement : dist (nativeSL2 matrix UpperHalfPlane.I)
    ((g : ℍ ≃ᵢ ℍ) (nativeSL2 matrix UpperHalfPlane.I)) = translationLength X g

/-- Compactness excludes parabolic motions. The existing hyperbolic normal form now
applies to the specified element, without a common matrix lift of the group. -/
theorem axisData_nonempty (X : Surface) (g : X.group) (hg : g ≠ 1) :
    Nonempty (AxisData X g) := by
  letI : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  obtain ⟨a, ha⟩ := X.orientation g
  have hmem : nativeSL2 a ∈ X.group := ha.symm ▸ g.property
  have hn : nativeSL2 a ≠ 1 := by
    rw [ha]
    exact fun he => hg (Subtype.ext he)
  obtain ⟨ell, hell, p, hp, hd⟩ :=
    axis_displacement a (ThinPartCoherentLift.compact_trace X.group X.disjoint a hmem hn)
  rw [ha] at hd
  have he : translationLength X g = ell := le_antisymm
    ((translationLength_le X g _).trans_eq hd)
    (le_ciInf fun z => by simpa only [ha] using normalized_lower_bound a p ell hell hp z)
  refine ⟨⟨p, he.symm ▸ hell, ?_, hd.trans he.symm⟩⟩
  rw [he, ← ha]
  exact hp

theorem translationLength_attained (X : Surface) (g : X.group) :
    ∃ z : ℍ, dist z ((g : ℍ ≃ᵢ ℍ) z) = translationLength X g := by
  by_cases hg : g = 1
  · subst g
    refine ⟨UpperHalfPlane.I, ?_⟩
    simp [translationLength]
  · obtain ⟨a⟩ := axisData_nonempty X g hg
    exact ⟨nativeSL2 a.matrix UpperHalfPlane.I, a.displacement⟩

/-- Use the intrinsic Riemannian distance for total variation of an arbitrary based loop. -/
def variation (X : Surface) {x : X.carrier} (q : Path x x) : ℝ≥0∞ :=
  let d := intrinsicPseudoMetric X
  @eVariationOn unitInterval inferInstance X.carrier d.toUniformSpace.toTopologicalSpace
      (@PseudoEMetricSpace.toWeakPseudoEMetricSpace X.carrier d) q univ

/-- Oriented free class of a native deck element, given by a lift with that endpoint motion.
The initial lift point is existential, so a conjugate determines the same class. -/
def Represents (X : Surface) (g : X.group) {x : X.carrier} (q : Path x x) : Prop :=
  ∃ G : C(unitInterval, ℍ),
    X.projection ∘ G = q ∧ G 1 = (g : ℍ ≃ᵢ ℍ) (G 0)

/-- A constant-speed period of an essential locally geodesic real curve. -/
structure ClosedGeodesic (X : Surface) where
  base : X.carrier
  path : Path base base
  length : ℝ
  positive : 0 < length
  essential : ¬path.Homotopic (Path.refl base)
  periodicExtension : ℝ → X.carrier
  periodic : Function.Periodic periodicExtension 1
  agrees : ∀ t : unitInterval, periodicExtension t = path t
  locallyGeodesic : ∀ s : ℝ, ∃ r > 0, ∀ t u : ℝ, |t - s| < r → |u - s| < r →
    @edist X.carrier (intrinsicPseudoMetric X).toEDist
        (periodicExtension t) (periodicExtension u) =
      ENNReal.ofReal (length * |t - u|)
  length_eq_variation : variation X path = ENNReal.ofReal length

end Bolza.PaperSkeleton.ClosedGeodesics
