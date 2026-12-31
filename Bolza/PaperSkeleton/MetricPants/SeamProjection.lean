/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CutArcLift
public import Bolza.PaperSkeleton.MetricPants.SeamDeckIntersection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SeamProjection

open Set Topology Model Theta HyperbolicPolygons.Lines
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.LiftedSides
open MetricPants.CutPieceCover MetricPants.CutArcLift MetricPants.LorentzLineMotion
open MetricPants.LiftedSupports MetricPants.SeamDeckIntersection
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

theorem parameter_cases (t : unitInterval) : t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : unitInterval) 1 := by
  by_cases h₀ : t = 0
  · exact Or.inl h₀
  by_cases h₁ : t = 1
  · exact Or.inr (Or.inl h₁)
  exact Or.inr (Or.inr ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ t from t.property.1) (Ne.symm h₀),
    lt_of_le_of_ne (show t ≤ (1 : unitInterval) from t.property.2) h₁⟩)

private theorem signedBoundary_not_interior (hz : X.val.projection z ∈ D.side b) (q : Adjacent A b)
    {p : CutPiece X.val (piece X.val (D.side b) z)} (hp : p ∈ signedBoundary hz q) :
    p ∉ cutInterior X.val (piece X.val (D.side b) z) := by
  obtain ⟨U, _, u, hu, rfl⟩ := hp
  intro hi
  have h := (projects_into_interior_iff X.val _ u).mp hi
  exact (U.incident hu).2 ((piece_open (D.openSide b)).interior_eq.symm ▸ h)

private theorem signedBoundaries_disjoint (hz : X.val.projection z ∈ D.side b) {q₀ q₁ : Adjacent A b}
    (h : q₀ ≠ q₁) : Disjoint (signedBoundary hz q₀) (signedBoundary hz q₁) := by
  apply disjoint_left.mpr
  rintro p ⟨U, hU, u, hx, hu⟩ hv
  have hv' : cutProject X.val (piece X.val (D.side b) z) u ∈ signedBoundary hz q₁ := hu.symm ▸ hv
  obtain ⟨V, hV, hy⟩ := (projects_into_signed_boundary_iff hz q₁ u).mp hv'
  exact h (hU.symm.trans ((congrArg (orbitEquivAdjacent A b z hz)
    (axis_classes_eq_of_axis_eq U V (axes_eq_of_common_point U V hx hy))).trans hV))

private theorem parameter_injective_of_proper (hz : X.val.projection z ∈ D.side b)
    {q₀ q₁ : Adjacent A b} (hq : q₀ ≠ q₁)
    (F : unitInterval → CutPiece X.val (piece X.val (D.side b) z))
    (h₀ : F 0 ∈ signedBoundary hz q₀) (h₁ : F 1 ∈ signedBoundary hz q₁)
    (hin : ∀ t ∈ Ioo (0 : unitInterval) 1, F t ∈ cutInterior X.val (piece X.val (D.side b) z))
    (hi : InjOn F (Ioo 0 1)) : Function.Injective F := by
  have hne := signedBoundaries_disjoint hz hq
  have h01 : F 0 ≠ F 1 := fun he => disjoint_left.mp hne (he ▸ h₀) h₁
  have hd₀ := signedBoundary_not_interior hz q₀ h₀
  have hd₁ := signedBoundary_not_interior hz q₁ h₁
  intro s t he
  rcases parameter_cases s with rfl | rfl | hs <;> rcases parameter_cases t with rfl | rfl | ht
  · rfl
  · exact False.elim (h01 he)
  · exact False.elim (hd₀ (he.symm ▸ hin t ht))
  · exact False.elim (h01 he.symm)
  · rfl
  · exact False.elim (hd₁ (he.symm ▸ hin t ht))
  · exact False.elim (hd₀ (he ▸ hin s hs))
  · exact False.elim (hd₁ (he ▸ hin s hs))
  · exact hi hs ht he

private theorem pathPoint_injective {p q : ℍ} (hn : p ≠ q) : Function.Injective (pathPoint p q) := by
  intro s t h
  apply Subtype.ext
  by_contra hne
  have he := congrArg coordinates h
  rw [coordinates_pathPoint, coordinates_pathPoint] at he
  have hf := congrArg Prod.fst he
  have hg := congrArg Prod.snd he
  apply hn
  apply coordinates_injective
  apply Prod.ext
  · change (1 - (s : ℝ)) * (coordinates p).1 + (s : ℝ) * (coordinates q).1 =
      (1 - (t : ℝ)) * (coordinates p).1 + (t : ℝ) * (coordinates q).1 at hf
    have h₁ : ((s : ℝ) - (t : ℝ)) * ((coordinates p).1 - (coordinates q).1) = 0 := by nlinarith only [hf]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hne))
  · change (1 - (s : ℝ)) * (coordinates p).2 + (s : ℝ) * (coordinates q).2 =
      (1 - (t : ℝ)) * (coordinates p).2 + (t : ℝ) * (coordinates q).2 at hg
    have h₂ : ((s : ℝ) - (t : ℝ)) * ((coordinates p).2 - (coordinates q).2) = 0 := by nlinarith only [hg]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hne))

/-- The projection of the specified straightening is an embedded arc. The
proper lifted representative is required to have disjoint nonidentity
translates, as happens for a lift of an embedded cut arc. -/
theorem projected_seam_embedding (U V : BoundaryLift A b z)
    (hz : X.val.projection z ∈ D.side b)
    (hUV : Quotient.mk (orbitSetoid A b z) U ≠ Quotient.mk _ V)
    (L M P : GeodesicLine) (hL : L.carrier = U.axis) (hM : M.carrier = V.axis)
    (hPL : P.Perpendicular L) (hPM : P.Perpendicular M)
    {x y : ℍ} (hx : x ∈ L.carrier) (hy : y ∈ M.carrier)
    (hxP : x ∈ P.carrier) (hyP : y ∈ P.carrier) (hxy : x ≠ y)
    (α : C(unitInterval, ℍ)) (hαi : Function.Injective α)
    (hα₀ : α 0 ∈ U.axis) (hα₁ : α 1 ∈ V.axis)
    (hα : ∀ t ∈ Ioo (0 : unitInterval) 1, α t ∈ piece X.val (D.side b) z)
    (hdisjoint : ∀ k : stabilizer X.val (piece X.val (D.side b) z), k.val ≠ 1 →
      ∀ s t : unitInterval, α s ≠ (k.val : ℍ ≃ᵢ ℍ) (α t))
    (S : C(unitInterval, closure (piece X.val (D.side b) z)))
    (hS : ∀ t, (S t).val = pathPoint x y t)
    (hP : ∀ t : unitInterval, pathPoint x y t ∈ P.carrier)
    (hinner : ∀ t ∈ Ioo (0 : unitInterval) 1, pathPoint x y t ∈ piece X.val (D.side b) z) :
    IsEmbedding (cutProject X.val (piece X.val (D.side b) z) ∘ S) := by
  let C := piece X.val (D.side b) z
  let F := cutProject X.val C ∘ S
  let e := orbitEquivAdjacent A b z hz
  have hq : e (Quotient.mk _ U) ≠ e (Quotient.mk _ V) := fun h => hUV (e.injective h)
  have hS₀ : (S 0).val = x := (hS 0).trans (pathPoint_start x y)
  have hS₁ : (S 1).val = y := (hS 1).trans (pathPoint_end x y)
  have h₀ : F 0 ∈ signedBoundary hz (e (Quotient.mk _ U)) :=
    (projects_into_signed_boundary_iff hz _ (S 0)).mpr ⟨U, rfl, hS₀.symm ▸ (hL ▸ hx)⟩
  have h₁ : F 1 ∈ signedBoundary hz (e (Quotient.mk _ V)) :=
    (projects_into_signed_boundary_iff hz _ (S 1)).mpr ⟨V, rfl, hS₁.symm ▸ (hM ▸ hy)⟩
  have hin : ∀ t ∈ Ioo (0 : unitInterval) 1, F t ∈ cutInterior X.val C := by
    intro t ht
    exact (projects_into_interior_iff X.val C (S t)).mpr ((hS t).symm ▸ hinner t ht)
  have hi : InjOn F (Ioo 0 1) := by
    intro s hs t _ he
    obtain ⟨k, hk⟩ := (cutProject_eq_iff X.val C (S t) (S s)).mp he.symm
    rw [hS t, hS s] at hk
    have hw' : pathPoint x y s ∈ (transportLine (k.val : ℍ ≃ᵢ ℍ) P).carrier := by
      rw [transportLine_carrier, ← hk]
      exact mem_image_of_mem _ (hP t)
    have hkid := seam_interior_motion_eq_one U V hz hUV L M P hL hM hPL hPM hx hy hxP hyP
      α hαi hα₀ hα₁ hα hdisjoint k (hinner s hs) (hP s) hw'
    rw [hkid] at hk
    change pathPoint x y t = pathPoint x y s at hk
    exact pathPoint_injective hxy hk.symm
  letI cutHausdorff : T2Space (CutPiece X.val C) := cutPiece_t2 X.val C
  have hc : Continuous F := (cutProject_continuous X.val C).comp S.continuous
  exact (hc.isClosedEmbedding (parameter_injective_of_proper hz hq F h₀ h₁ hin hi)).isEmbedding

end Bolza.PaperSkeleton.MetricPants.SeamProjection
