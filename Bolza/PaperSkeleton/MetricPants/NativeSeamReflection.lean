/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.CoarseCompactReduction.Deform.AxisReflection
import Bolza.PaperSkeleton.MetricPants.SystolicTubeChart

/-! Read a reflection in a developed seam in the native cuff cylinder. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.NativeSeamReflection

open scoped UpperHalfPlane
open Model ClosedGeodesics
open HyperbolicPolygons.Lines
open ThetaFamily.Reflection
open Straightening.Carriers (carrier)
open FermiStrips (chart chart_carrier)
open SystolicTubeChart (nativeMap nativeMap_apply)
open CoarseCompactReduction.Deform.FermiPhaseFlip (flipPhase_apply)
open CoarseCompactReduction.Deform.AxisReflection (flipPhase_eq_reflect)

variable {X : Surface} {g : X.group}

/-- A perpendicular seam with foot at phase `t` acts on the projected
cylinder by angular reflection about `t` in the chosen axis coordinates. -/
theorem project_reflect (a : AxisData X g) (K L : GeodesicLine)
    (hK : K.carrier = carrier g) (hKL : K.Perpendicular L) (t : ℝ)
    (hfoot : chart a (0, t) ∈ L.carrier) (r s : ℝ) :
    X.projection (reflect L (chart a (r, s))) =
      nativeMap a (r, ((2 * t : ℝ) : UnitAddCircle) - (s : UnitAddCircle)) := by
  rw [← flipPhase_eq_reflect a K L hK t hKL hfoot, flipPhase_apply,
    ← AddCircle.coe_sub, nativeMap_apply]

/-- Read the angular offset from the intersection of the cuff and the
developed seam, with no prescribed phase for their intersection. -/
theorem exists_project_reflect (a : AxisData X g) (K L : GeodesicLine)
    (hK : K.carrier = carrier g) (hKL : K.Perpendicular L)
    {p : ℍ} (hpK : p ∈ K.carrier) (hpL : p ∈ L.carrier) :
    ∃ t : ℝ, chart a (0, t) = p ∧ ∀ r s : ℝ,
      X.projection (reflect L (chart a (r, s))) =
        nativeMap a (r, ((2 * t : ℝ) : UnitAddCircle) - (s : UnitAddCircle)) := by
  obtain ⟨⟨r, t⟩, hrt⟩ := (chart a).surjective p
  have hr : r = 0 := (chart_carrier a (r, t)).mp (by rw [hrt, ← hK]; exact hpK)
  subst r
  exact ⟨t, hrt, project_reflect a K L hK hKL t (hrt.symm ▸ hpL)⟩

end Bolza.PaperSkeleton.MetricPants.NativeSeamReflection

#print axioms Bolza.PaperSkeleton.MetricPants.NativeSeamReflection.project_reflect
#print axioms Bolza.PaperSkeleton.MetricPants.NativeSeamReflection.exists_project_reflect
