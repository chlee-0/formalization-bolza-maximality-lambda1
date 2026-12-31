/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.FermiStrips
public import Bolza.PeakTriple.SpokeIsometry
import all Bolza.PeakTriple.CutAxisIncidence
import all Bolza.PaperSkeleton.MetricPants.FermiStrips
import all Bolza.PaperSkeleton.MetricPants.RelativeSeamHomotopy
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaDeckChord

open Set Model ClosedGeodesics ThinPartNativeHalfspaces
open ThinPartUniformizingAction (nativeSL2)
open ThinPartFanMeasure (spoke spoke_eq_range)
open MetricPants.FermiStrips
open MetricPants.RelativeSeamHomotopy (continuous_interpolated_paths)
open PeakTriple.CutAxisIncidence (coordinates_shift)
open PeakTriple.SpokeIsometry (image_spoke)
open scoped UpperHalfPlane

/-- Parameterize a geodesic chord in the native coordinates of a
fixed deck axis. Its image is the original geodesic interval. -/
def deckChord {X : Surface} {g : X.group} (a : AxisData X g) (u v : ℍ) (s : unitInterval) : ℍ :=
  let e := nativeSL2 a.matrix
  e (pathPoint (e.symm u) (e.symm v) s)

theorem deckChord_mem_spoke {X : Surface} {g : X.group} (a : AxisData X g)
    (u v : ℍ) (s : unitInterval) : deckChord a u v s ∈ spoke u v := by
  let e := nativeSL2 a.matrix
  have he : e '' spoke (e.symm u) (e.symm v) = spoke u v := by
    rw [image_spoke, e.apply_symm_apply, e.apply_symm_apply]
  rw [← he]
  refine ⟨pathPoint (e.symm u) (e.symm v) s, ?_, rfl⟩
  rw [spoke_eq_range]
  exact mem_range_self s

theorem deckChord_zero {X : Surface} {g : X.group} (a : AxisData X g) (u v : ℍ) :
    deckChord a u v 0 = u := by
  let e := nativeSL2 a.matrix
  change e (pathPoint (e.symm u) (e.symm v) 0) = u
  exact (congrArg e (pathPoint_start (e.symm u) (e.symm v))).trans (e.apply_symm_apply u)

theorem deckChord_one {X : Surface} {g : X.group} (a : AxisData X g) (u v : ℍ) :
    deckChord a u v 1 = v := by
  let e := nativeSL2 a.matrix
  change e (pathPoint (e.symm u) (e.symm v) 1) = v
  exact (congrArg e (pathPoint_end (e.symm u) (e.symm v))).trans (e.apply_symm_apply v)

theorem continuous_deckChord_paths {X : Surface} {g : X.group} (a : AxisData X g)
    (G K : C(unitInterval, ℍ)) :
    Continuous (fun w : unitInterval × unitInterval => deckChord a (G w.2) (K w.2) w.1) := by
  let e := nativeSL2 a.matrix
  let E : C(ℍ, ℍ) := ⟨e.symm, e.symm.continuous⟩
  exact e.continuous.comp (continuous_interpolated_paths (E.comp G) (E.comp K))

private theorem deck_coordinates {X : Surface} {g : X.group} (a : AxisData X g) (z : ℍ) :
    let e := nativeSL2 a.matrix
    let factor := Real.exp (translationLength X g)
    let p := coordinates (e.symm z)
    coordinates (e.symm ((g : ℍ ≃ᵢ ℍ) z)) = (factor * p.1, factor ^ 2 * p.2) := by
  obtain ⟨⟨r, t⟩, ht⟩ := (chart a).surjective z
  rw [← ht, ← chart_add_one a r t]
  let e := nativeSL2 a.matrix
  let ell := translationLength X g
  have hchart (s : ℝ) : e.symm (chart a (r, s)) = ThinPartFermi.lift ell (r, s) :=
    e.symm_apply_apply _
  change coordinates (e.symm (chart a (r, t + 1))) =
    (Real.exp ell * (coordinates (e.symm (chart a (r, t)))).1,
      Real.exp ell ^ 2 * (coordinates (e.symm (chart a (r, t)))).2)
  rw [hchart (t + 1), hchart t]
  simpa only [mul_one] using coordinates_shift ell r t 1

/-- The chord parameter in the axis chart commutes with that deck
motion, so it gives a homotopy through loops after projection. -/
theorem deckChord_equivariant {X : Surface} {g : X.group} (a : AxisData X g)
    (u v : ℍ) (s : unitInterval) :
    deckChord a ((g : ℍ ≃ᵢ ℍ) u) ((g : ℍ ≃ᵢ ℍ) v) s =
      (g : ℍ ≃ᵢ ℍ) (deckChord a u v s) := by
  let e := nativeSL2 a.matrix
  apply e.symm.injective
  apply coordinates_injective
  change coordinates (e.symm (e (pathPoint (e.symm ((g : ℍ ≃ᵢ ℍ) u))
    (e.symm ((g : ℍ ≃ᵢ ℍ) v)) s))) =
      coordinates (e.symm ((g : ℍ ≃ᵢ ℍ) (e (pathPoint (e.symm u) (e.symm v) s))))
  rw [e.symm_apply_apply, deck_coordinates a (e (pathPoint (e.symm u) (e.symm v) s)),
    e.symm_apply_apply, coordinates_pathPoint, coordinates_pathPoint, deck_coordinates, deck_coordinates]
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaDeckChord
