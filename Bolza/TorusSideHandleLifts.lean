/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.CrosscutLift
public import Bolza.PaperSkeleton.Straightening.CrosscutCoordinates
public import Bolza.PaperSkeleton.Straightening.CrosscutLimits

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleLifts

open Set Filter PaperSkeleton.Model PaperSkeleton.ClosedGeodesics
open PaperSkeleton.ClosedGeodesicsLoops PaperSkeleton.Straightening.Simplicity
open PaperSkeleton.Straightening.CrosscutLift PaperSkeleton.Straightening.CrosscutCoordinates
open PaperSkeleton.Straightening.CrosscutLimits ThinPartUniformizingAction
open scoped UpperHalfPlane Topology

variable {X : Surface} {g : X.group}

/-- Every point on the equivariant extension projects to the original
period, including all negative translates. -/
theorem lift_projects_to_period {y : X.carrier} (p : Path y y) (G : ℝ → ℍ)
    (hproj : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) (t : ℝ) :
    X.projection (G t) ∈ range p := by
  obtain ⟨r, n, hr, he⟩ := reduce_period 0 t
  rw [zero_add] at hr
  let u : unitInterval := ⟨r, hr.1, hr.2.le⟩
  refine ⟨u, ?_⟩
  rw [he, lift_add_int G hG r n, projection_invariant]
  exact (hproj u).symm

/-- The equivariant lift has both ideal endpoints of its representing
axis in the frame in which the axis is vertical. -/
theorem normalized_lift_limits (a : AxisData X g) (G : C(ℝ, ℍ))
    (hG : ∀ t, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) :
    let W := fun t => (nativeSL2 a.matrix).symm (G t)
    Tendsto (fun t => (W t : ℂ)) atBot (𝓝 0) ∧
      Tendsto (fun t => (W t : ℂ)⁻¹) atTop (𝓝 0) := by
  let E := nativeSL2 a.matrix
  let W := fun t => E.symm (G t)
  have hc : Continuous W := E.symm.continuous.comp G.continuous
  have hn (t : ℝ) : (W t : ℂ) ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    exact (W t).im_pos.ne' (by simpa using hi)
  have hd (t : ℝ) : (W (t + 1) : ℂ) =
      (Real.exp (translationLength X g) : ℂ) * (W t : ℂ) := by
    change (E.symm (G (t + 1)) : ℂ) = _
    rw [hG]
    exact axis_coordinate_dilation a (G t)
  exact dilation_limits a.positive (UpperHalfPlane.continuous_coe.comp hc) hn hd

end Bolza.TorusSideHandleLifts
