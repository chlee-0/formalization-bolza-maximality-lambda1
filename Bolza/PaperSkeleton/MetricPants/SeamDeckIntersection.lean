/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CutPieceCover
public import Bolza.PaperSkeleton.MetricPants.IncidentCrosscuts
public import Bolza.PaperSkeleton.MetricPants.LorentzLineMotion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SeamDeckIntersection

open Set Topology Model Theta HyperbolicPolygons.Lines HyperbolicPolygons.Perpendicular
open MetricPants.ActualCollars MetricPants.BoundaryOrbits MetricPants.LiftedSides
open MetricPants.CutPieceCover MetricPants.LorentzLineMotion MetricPants.LiftedSupports
open MetricPants.LiftedAffineSegments MetricPants.IncidentCrosscuts
open Straightening.AxisTranslations ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

private theorem motion_mem_piece {k : stabilizer X.val (piece X.val (D.side b) z)} {u : ℍ}
    (hu : u ∈ piece X.val (D.side b) z) :
    (k.val : ℍ ≃ᵢ ℍ) u ∈ piece X.val (D.side b) z := by
  have hs := mem_image_of_mem (k.val : ℍ ≃ᵢ ℍ) hu
  rwa [(mem_stabilizer k.val _).mp k.property] at hs

private theorem translate_line_carrier (U : BoundaryLift A b z) (L : GeodesicLine)
    (hL : L.carrier = U.axis) (k : stabilizer X.val (piece X.val (D.side b) z)) :
    (transportLine (k.val : ℍ ≃ᵢ ℍ) L).carrier = (translateAxis U k).axis := by
  rw [transportLine_carrier, hL] <;> rfl

/-- A deck motion sharing one supporting line with its perpendicular and
meeting that perpendicular fixes the corresponding foot. -/
theorem shared_axis_motion_eq_one (U : BoundaryLift A b z) (L P : GeodesicLine)
    (hL : L.carrier = U.axis) (hPL : P.Perpendicular L)
    (k : stabilizer X.val (piece X.val (D.side b) z)) (haxis : (translateAxis U k).axis = U.axis)
    {x w : ℍ} (hx : x ∈ L.carrier) (hxP : x ∈ P.carrier) (hw : w ∈ P.carrier)
    (hw' : w ∈ (transportLine (k.val : ℍ ≃ᵢ ℍ) P).carrier) : k.val = 1 := by
  let e : ℍ ≃ᵢ ℍ := k.val
  let Q := transportLine e P
  let L' := transportLine e L
  have hcar : L'.carrier = L.carrier := (translate_line_carrier U L hL k).trans (haxis.trans hL.symm)
  have hQL' : Q.Perpendicular L' := (transportLine_perpendicular e P L).mpr hPL
  have hQL : Q.Perpendicular L := perpendicular_of_same_carrier L L' Q hcar.symm hQL'
  have hpq : P.carrier = Q.carrier := perpendiculars_eq_of_intersection L P Q hPL hQL hx hxP hw hw'
  have hxL' : e x ∈ L'.carrier := by rw [transportLine_carrier]; exact mem_image_of_mem e hx
  have hxQ : e x ∈ Q.carrier := by rw [transportLine_carrier]; exact mem_image_of_mem e hxP
  have hxe := perpendicular_intersection_unique L P ((HyperbolicPolygons.Coordinates.form_comm _ _).trans hPL)
    hx hxP (hcar ▸ hxL') (hpq.symm ▸ hxQ)
  exact deck_eval_injective X.val x hxe

private theorem cross_axes_ne (U V : BoundaryLift A b z)
    (hUV : Quotient.mk (orbitSetoid A b z) U ≠ Quotient.mk _ V)
    (k : stabilizer X.val (piece X.val (D.side b) z)) :
    U.axis ≠ (translateAxis V k).axis ∧ V.axis ≠ (translateAxis U k).axis :=
  ⟨fun he => hUV ((axis_classes_eq_of_axis_eq U (translateAxis V k) he).trans (translateAxis_class V k)),
    fun he => hUV ((axis_classes_eq_of_axis_eq V (translateAxis U k) he).trans (translateAxis_class U k)).symm⟩

private theorem axis_four_pairwise (U V : BoundaryLift A b z)
    (hUV : Quotient.mk (orbitSetoid A b z) U ≠ Quotient.mk _ V)
    (k : stabilizer X.val (piece X.val (D.side b) z))
    (hU : (translateAxis U k).axis ≠ U.axis) (hV : (translateAxis V k).axis ≠ V.axis) :
    Pairwise fun i j : Fin 4 =>
      (![U, V, translateAxis U k, translateAxis V k] i).axis ≠
        (![U, V, translateAxis U k, translateAxis V k] j).axis := by
  have hn : U.axis ≠ V.axis := fun h => hUV (axis_classes_eq_of_axis_eq U V h)
  have hn' : (translateAxis U k).axis ≠ (translateAxis V k).axis := by
    intro he
    exact hUV ((translateAxis_class U k).symm.trans
      ((axis_classes_eq_of_axis_eq (translateAxis U k) (translateAxis V k) he).trans (translateAxis_class V k)))
  have ⟨hc₀, hc₁⟩ := cross_axes_ne U V hUV k
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
  | exact False.elim (hij rfl)
  | exact hn
  | exact Ne.symm hn
  | exact hn'
  | exact Ne.symm hn'
  | exact hU
  | exact Ne.symm hU
  | exact hV
  | exact Ne.symm hV
  | exact hc₀
  | exact Ne.symm hc₀
  | exact hc₁
  | exact Ne.symm hc₁

/-- An interior intersection with a deck translate of the straightened
seam forces the deck motion to be the identity. The distinct-support case
transfers the crossing to the original proper lifted arc. -/
theorem seam_interior_motion_eq_one (U V : BoundaryLift A b z)
    (hz : X.val.projection z ∈ D.side b)
    (hUV : Quotient.mk (orbitSetoid A b z) U ≠ Quotient.mk _ V)
    (L M P : GeodesicLine) (hL : L.carrier = U.axis) (hM : M.carrier = V.axis)
    (hPL : P.Perpendicular L) (hPM : P.Perpendicular M)
    {x y : ℍ} (hx : x ∈ L.carrier) (hy : y ∈ M.carrier)
    (hxP : x ∈ P.carrier) (hyP : y ∈ P.carrier)
    (α : C(unitInterval, ℍ)) (hαi : Function.Injective α)
    (hα₀ : α 0 ∈ U.axis) (hα₁ : α 1 ∈ V.axis)
    (hα : ∀ t ∈ Ioo (0 : unitInterval) 1, α t ∈ piece X.val (D.side b) z)
    (hdisjoint : ∀ k : stabilizer X.val (piece X.val (D.side b) z), k.val ≠ 1 →
      ∀ s t : unitInterval, α s ≠ (k.val : ℍ ≃ᵢ ℍ) (α t))
    (k : stabilizer X.val (piece X.val (D.side b) z)) {w : ℍ}
    (hw : w ∈ piece X.val (D.side b) z) (hwP : w ∈ P.carrier)
    (hw' : w ∈ (transportLine (k.val : ℍ ≃ᵢ ℍ) P).carrier) : k.val = 1 := by
  by_cases hU : (translateAxis U k).axis = U.axis
  · exact shared_axis_motion_eq_one U L P hL hPL k hU hx hxP hwP hw'
  by_cases hV : (translateAxis V k).axis = V.axis
  · exact shared_axis_motion_eq_one V M P hM hPM k hV hy hyP hwP hw'
  by_contra hk
  let e : ℍ ≃ᵢ ℍ := k.val
  let β : C(unitInterval, ℍ) := ⟨fun t => e (α t), e.continuous.comp α.continuous⟩
  let W : Fin 4 → BoundaryLift A b z := ![U, V, translateAxis U k, translateAxis V k]
  let p : Fin 4 → ℍ := ![x, y, e x, e y]
  have hpair : Pairwise fun i j => (W i).axis ≠ (W j).axis := axis_four_pairwise U V hUV k hU hV
  have hx' : x ∈ U.axis := hL ▸ hx
  have hy' : y ∈ V.axis := hM ▸ hy
  have hxe : e x ∈ (translateAxis U k).axis := mem_image_of_mem e hx'
  have hye : e y ∈ (translateAxis V k).axis := mem_image_of_mem e hy'
  have hp (i : Fin 4) : p i ∈ (W i).axis := by
    fin_cases i
    · exact hx'
    · exact hy'
    · exact hxe
    · exact hye
  have hxeP : e x ∈ (transportLine e P).carrier := by rw [transportLine_carrier]; exact mem_image_of_mem e hxP
  have hyeP : e y ∈ (transportLine e P).carrier := by rw [transportLine_carrier]; exact mem_image_of_mem e hyP
  have hcross : (openSegment ℝ (coordinates (p 0)) (coordinates (p 1)) ∩
      openSegment ℝ (coordinates (p 2)) (coordinates (p 3))).Nonempty :=
    ⟨coordinates w,
      interior_point_in_open_chord U V L M P hL hM hz (hpair (by decide +kernel : (0 : Fin 4) ≠ 1))
        hx' hy' hxP hyP hwP hw,
      interior_point_in_open_chord (translateAxis U k) (translateAxis V k) (transportLine e L)
        (transportLine e M) (transportLine e P) (translate_line_carrier U L hL k)
        (translate_line_carrier V M hM k) hz (hpair (by decide +kernel : (2 : Fin 4) ≠ 3))
        hxe hye hxeP hyeP hw' hw⟩
  obtain ⟨w', ⟨s, hs⟩, ⟨t, ht⟩⟩ := incident_crosscuts_intersect W hpair hz p hp hcross α β
    hαi (e.injective.comp hαi) hα₀ hα₁ (mem_image_of_mem e hα₀) (mem_image_of_mem e hα₁)
    hα (fun r hr => motion_mem_piece (k := k) (hα r hr))
  exact hdisjoint k hk s t (hs.trans ht.symm)

end Bolza.PaperSkeleton.MetricPants.SeamDeckIntersection
