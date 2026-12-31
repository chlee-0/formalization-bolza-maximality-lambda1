/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SeamProjection
public import Bolza.PaperSkeleton.MetricPants.RelativeSeamHomotopy
public import Bolza.PaperSkeleton.MetricPants.SignedCuffPerpendicular

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.RelativeSeamProjection

open Set Topology Model Theta HyperbolicPolygons.Lines HyperbolicPolygons.Perpendicular
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.LiftedSides
open MetricPants.CutPieceCover MetricPants.CutArcLift MetricPants.SeamProjection
open MetricPants.RelativeSeamHomotopy MetricPants.SignedCuffPerpendicular MetricPants.LiftedSupports
open Straightening.AxisTranslations ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

private theorem range_in_closed_piece (U V : BoundaryLift A b z) (g : unitInterval → ℍ)
    (h₀ : g 0 ∈ U.axis) (h₁ : g 1 ∈ V.axis)
    (hin : ∀ t ∈ Ioo (0 : unitInterval) 1, g t ∈ piece X.val (D.side b) z)
    (t : unitInterval) : g t ∈ closure (piece X.val (D.side b) z) := by
  rcases parameter_cases t with rfl | rfl | ht
  · exact (U.incident h₀).1
  · exact (V.incident h₁).1
  · exact subset_closure (hin t ht)

private theorem lifted_arc_disjoint (X : Surface) (C : Set ℍ)
    (α : C(unitInterval, CutPiece X C)) (hα : Function.Injective α)
    (B : C(unitInterval, closure C)) (hB : ∀ t, cutProject X C (B t) = α t)
    (k : stabilizer X C) (hk : k.val ≠ 1) (s t : unitInterval) :
    (B s).val ≠ (k.val : ℍ ≃ᵢ ℍ) (B t).val := by
  intro he
  have hproj := (cutProject_eq_iff X C (B t) (B s)).mpr ⟨k, he.symm⟩
  have hts := hα ((hB t).symm.trans (hproj.trans (hB s)))
  subst s
  exact hk (deck_eval_injective X (B t).val he.symm)

private theorem homotopy_to_cut (hz : X.val.projection z ∈ D.side b)
    (U V : BoundaryLift A b z) {q₀ q₁ : Adjacent A b}
    (hU : orbitEquivAdjacent A b z hz (Quotient.mk _ U) = q₀)
    (hV : orbitEquivAdjacent A b z hz (Quotient.mk _ V) = q₁)
    (F G : C(unitInterval, closure (piece X.val (D.side b) z)))
    (H : C(unitInterval × unitInterval, ℍ))
    (hF : ∀ t, H (0, t) = (F t).val) (hG : ∀ t, H (1, t) = (G t).val)
    (hends : ∀ s, H (s, 0) ∈ U.axis ∧ H (s, 1) ∈ V.axis)
    (hin : ∀ s (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 → H (s, t) ∈ piece X.val (D.side b) z) :
    ∃ K : C(unitInterval × unitInterval, CutPiece X.val (piece X.val (D.side b) z)),
      (∀ t, K (0, t) = cutProject X.val (piece X.val (D.side b) z) (F t)) ∧
      (∀ t, K (1, t) = cutProject X.val (piece X.val (D.side b) z) (G t)) ∧
      (∀ s, K (s, 0) ∈ signedBoundary hz q₀ ∧ K (s, 1) ∈ signedBoundary hz q₁) ∧
      ∀ s (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 →
        K (s, t) ∈ cutInterior X.val (piece X.val (D.side b) z) := by
  let C := piece X.val (D.side b) z
  have hC (w : unitInterval × unitInterval) : H w ∈ closure C := by
    exact range_in_closed_piece U V (fun t => H (w.1, t)) (hends w.1).1 (hends w.1).2
      (fun t ht => hin w.1 t ht.1 ht.2) w.2
  let H' : C(unitInterval × unitInterval, closure C) :=
    ⟨fun w => ⟨H w, hC w⟩, H.continuous.subtype_mk _⟩
  let K : C(unitInterval × unitInterval, CutPiece X.val C) :=
    ⟨fun w => cutProject X.val C (H' w), (cutProject_continuous X.val C).comp H'.continuous⟩
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro t
    exact congrArg (cutProject X.val C) (Subtype.ext (hF t))
  · intro t
    exact congrArg (cutProject X.val C) (Subtype.ext (hG t))
  · intro s
    exact ⟨(projects_into_signed_boundary_iff hz q₀ (H' (s, 0))).mpr ⟨U, hU, (hends s).1⟩,
      (projects_into_signed_boundary_iff hz q₁ (H' (s, 1))).mpr ⟨V, hV, (hends s).2⟩⟩
  · intro s t ht ht'
    exact (projects_into_interior_iff X.val C (H' (s, t))).mpr (hin s t ht ht')

/-- Buser's perpendicular straightening for a proper embedded arc between
distinct signed cuffs of the actual cut piece. The projected perpendicular
is embedded and the homotopy allows both boundary endpoints to slide. -/
theorem signed_cuff_relative_seam (A : Collars D) (b : Bool) (z : ℍ)
    (hz : X.val.projection z ∈ D.side b) (q₀ q₁ : Adjacent A b) (hq : q₀ ≠ q₁)
    (α : C(unitInterval, CutPiece X.val (piece X.val (D.side b) z)))
    (hαi : Function.Injective α) (hα₀ : α 0 ∈ signedBoundary hz q₀)
    (hα₁ : α 1 ∈ signedBoundary hz q₁)
    (hα : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
      α t ∈ cutInterior X.val (piece X.val (D.side b) z)) :
    ∃ (U V : BoundaryLift A b z) (B S : C(unitInterval, closure (piece X.val (D.side b) z)))
      (L M P : GeodesicLine) (x y : ℍ),
      (∀ t, cutProject X.val (piece X.val (D.side b) z) (B t) = α t) ∧
      (B 0).val ∈ U.axis ∧ (B 1).val ∈ V.axis ∧
      orbitEquivAdjacent A b z hz (Quotient.mk _ U) = q₀ ∧
      orbitEquivAdjacent A b z hz (Quotient.mk _ V) = q₁ ∧
      L.carrier = U.axis ∧ M.carrier = V.axis ∧ Ultraparallel L M ∧
      x ∈ L.carrier ∧ y ∈ M.carrier ∧ x ∈ P.carrier ∧ y ∈ P.carrier ∧
      P.Perpendicular L ∧ P.Perpendicular M ∧ x ≠ y ∧
      (∀ t, (S t).val = pathPoint x y t ∧ (S t).val ∈ P.carrier) ∧
      (∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → (S t).val ∈ piece X.val (D.side b) z) ∧
      IsEmbedding (cutProject X.val (piece X.val (D.side b) z) ∘ S) ∧
      ∃ K : C(unitInterval × unitInterval, CutPiece X.val (piece X.val (D.side b) z)),
        (∀ t, K (0, t) = α t) ∧
        (∀ t, K (1, t) = cutProject X.val (piece X.val (D.side b) z) (S t)) ∧
        (∀ s, K (s, 0) ∈ signedBoundary hz q₀ ∧ K (s, 1) ∈ signedBoundary hz q₁) ∧
        ∀ s (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 →
          K (s, t) ∈ cutInterior X.val (piece X.val (D.side b) z) := by
  let C := piece X.val (D.side b) z
  obtain ⟨B, hB, ⟨U, hU, hU₀⟩, ⟨V, hV, hV₁⟩, hBi⟩ :=
    lift_proper_cut_arc hz q₀ q₁ α hα₀ hα₁ hα
  have hsign : orbitEquivAdjacent A b z hz (Quotient.mk _ U) ≠
      orbitEquivAdjacent A b z hz (Quotient.mk _ V) := fun h => hq (hU.symm.trans (h.trans hV))
  have hcl : Quotient.mk (orbitSetoid A b z) U ≠ Quotient.mk _ V :=
    fun h => hsign (congrArg (orbitEquivAdjacent A b z hz) h)
  have haxes : U.axis ≠ V.axis := fun h => hcl (axis_classes_eq_of_axis_eq U V h)
  obtain ⟨L, M, P, x, y, hL, hM, hLM, hx, hy, hxP, hyP, hPL, hPM, hxy, hP, hi⟩ :=
    signed_axes_common_perpendicular U V hz hsign
  have hx' : x ∈ U.axis := hL ▸ hx
  have hy' : y ∈ V.axis := hM ▸ hy
  let S : C(unitInterval, closure C) :=
    ⟨fun t => ⟨pathPoint x y t, range_in_closed_piece U V (pathPoint x y)
      ((pathPoint_start x y).symm ▸ hx') ((pathPoint_end x y).symm ▸ hy')
      (fun r hr => hi r hr.1 hr.2) t⟩, (pathPoint_continuous x y).subtype_mk _⟩
  let F : C(unitInterval, ℍ) := ⟨fun t => (B t).val, continuous_subtypeVal.comp B.continuous⟩
  have hFi : Function.Injective F := by
    intro s t h
    exact hαi ((hB s).symm.trans ((congrArg (cutProject X.val C) (Subtype.ext h)).trans (hB t)))
  have hemb := projected_seam_embedding U V hz hcl L M P hL hM hPL hPM hx hy hxP hyP hxy
    F hFi hU₀ hV₁ (fun t ht => hBi t ht.1 ht.2) (lifted_arc_disjoint X.val C α hαi B hB)
    S (fun _ => rfl) hP (fun t ht => hi t ht.1 ht.2)
  obtain ⟨H, hH₀, hH₁, hHedge, hHint⟩ :=
    lifted_seam_homotopy U V hz haxes F hU₀ hV₁ hBi hx' hy'
  obtain ⟨K, hK₀, hK₁, hKedge, hKint⟩ :=
    homotopy_to_cut hz U V hU hV B S H hH₀ hH₁ hHedge hHint
  exact ⟨U, V, B, S, L, M, P, x, y, hB, hU₀, hV₁, hU, hV, hL, hM, hLM,
    hx, hy, hxP, hyP, hPL, hPM, hxy, fun t => ⟨rfl, hP t⟩, hi, hemb,
    K, fun t => (hK₀ t).trans (hB t), hK₁, hKedge, hKint⟩

end Bolza.PaperSkeleton.MetricPants.RelativeSeamProjection
