/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonTrialAxis
import Bolza.NativeChamberLabels

/-! First derivatives of the three marked trial columns on the reference faces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonTrialFaceJets

open Filter Set Topology
open scoped ContDiff
open ThinPartFermi (Plane)
open ThinPartCoordinateChambers (Label V motion motion_apply sign)
open NativeChamberLabels (LR mul perm swp motion_mul motion_LR)
open OctagonTrialColumns (column swapZX swapXY)
open OctagonTrialBoundary (axisReflection)
open OctagonTrialAxis (reflectedColumn reflectedColumn_firstJet)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)

abbrev circleLabel : Label := perm (Equiv.swap 0 1)
abbrev obliqueLabel : Label := perm swp

theorem motion_circle (v : V) : motion circleLabel v = ![v 1, v 0, v 2] := by
  funext i
  fin_cases i <;> simp [motion_apply, circleLabel, perm, sign, Equiv.swap_apply_def]

theorem motion_oblique (v : V) : motion obliqueLabel v = ![v 0, v 2, v 1] := by
  funext i
  fin_cases i <;> simp [motion_apply, obliqueLabel, perm, swp, sign]

/-- The order of the sphere coordinates is Z, X, Y. -/
def columns (p : Plane) : V := fun i => column p (i + 2)

private theorem circle_reorder (v : V) :
    ![(![v 2, v 1, v 0] : V) (1 + 2), (![v 2, v 1, v 0] : V) (0 + 2),
      (![v 2, v 1, v 0] : V) (2 + 2)] = fun i => v (i + 2) := by
  funext i
  fin_cases i <;> rfl

private theorem oblique_reorder (v : V) :
    ![(![v 1, v 0, v 2] : V) (0 + 2), (![v 1, v 0, v 2] : V) (2 + 2),
      (![v 1, v 0, v 2] : V) (1 + 2)] = fun i => v (i + 2) := by
  funext i
  fin_cases i <;> rfl

private theorem circle_cancels {p : Plane} (hp : 0 < d p) :
    motion circleLabel (columns (swapZX p)) = columns p := by
  rw [motion_circle]
  unfold columns
  rw [OctagonTrialColumns.column_swapZX hp]
  exact circle_reorder (column p)

private theorem oblique_cancels (p : Plane) :
    motion obliqueLabel (columns (swapXY p)) = columns p := by
  rw [motion_oblique]
  unfold columns
  rw [OctagonTrialColumns.column_swapXY]
  exact oblique_reorder (column p)

private theorem axis_column (p : Plane) (i : Fin 3) :
    motion LR (columns (axisReflection p)) i = reflectedColumn (i + 2) p := by
  rw [motion_LR]
  fin_cases i <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the signed chart of an incident tile the circle exchange has the same germ. -/
theorem circle_eventuallyEq {ψ : E → Plane} {x : E}
    (hψ : ContinuousAt ψ x) (hp : 0 < d (ψ x)) (l : Label) :
    (fun q => motion (mul l circleLabel) (columns (swapZX (ψ q)))) =ᶠ[𝓝 x]
      (fun q => motion l (columns (ψ q))) := by
  have hd : Continuous d := by unfold d; fun_prop
  have hOpen : IsOpen {q : Plane | 0 < d q} := isOpen_lt continuous_const hd
  filter_upwards [hψ.preimage_mem_nhds (hOpen.mem_nhds hp)] with q hq
  rw [motion_mul, circle_cancels hq]

/-- In the signed chart of an incident tile the oblique exchange agrees pointwise. -/
theorem oblique_eq (p : Plane) (l : Label) :
    motion (mul l obliqueLabel) (columns (swapXY p)) = motion l (columns p) := by
  rw [motion_mul, oblique_cancels]

/-- The axis sign change agrees to first order after coordinate transport.
This includes the endpoints of the axis face. -/
theorem axis_firstJet {ψ : E → Plane} {x : E} {u : ℝ}
    (hψ : DifferentiableAt ℝ ψ x) (hu : ψ x = (u, 0)) (hp : 0 < d (ψ x))
    (l : Label) (i : Fin 3) :
    let f := fun q => motion (mul l LR) (columns (axisReflection (ψ q))) i
    let g := fun q => motion l (columns (ψ q)) i
    f x = g x ∧ fderiv ℝ f x = fderiv ℝ g x := by
  have hd : 0 < d ((u, 0) : Plane) := hu ▸ hp
  let j := l.1 i + 2
  let a := sign (l.2 i)
  let f₀ := reflectedColumn j
  let g₀ := fun p => column p j
  have hf : (fun q => motion (mul l LR) (columns (axisReflection (ψ q))) i) =
      fun q => a * f₀ (ψ q) := by
    funext q
    rw [motion_mul, motion_apply, axis_column]
  have hg : (fun q => motion l (columns (ψ q)) i) =
      fun q => a * g₀ (ψ q) := rfl
  dsimp only
  have hjet := reflectedColumn_firstJet u hd j
  have hval : f₀ (ψ x) = g₀ (ψ x) := hu.symm ▸ hjet.1
  have hderiv : fderiv ℝ f₀ (ψ x) = fderiv ℝ g₀ (ψ x) := hu.symm ▸ hjet.2
  have hf₀ : DifferentiableAt ℝ f₀ (ψ x) :=
    (OctagonTrialAxis.reflectedColumn_contDiffAt hp j).differentiableAt (by norm_num)
  have hg₀ : DifferentiableAt ℝ g₀ (ψ x) :=
    (OctagonTrialColumns.column_contDiffAt hp j).differentiableAt (by norm_num)
  have hF := (hf₀.hasFDerivAt.comp x hψ.hasFDerivAt).const_mul a
  have hG := (hg₀.hasFDerivAt.comp x hψ.hasFDerivAt).const_mul a
  constructor
  · rw [congrFun hf x, congrFun hg x, hval]
  · rw [hf, hg]
    change fderiv ℝ (fun q => a * (f₀ ∘ ψ) q) x =
      fderiv ℝ (fun q => a * (g₀ ∘ ψ) q) x
    rw [hF.fderiv, hG.fderiv, hderiv]

end Bolza.KYBall.OctagonTrialFaceJets

#print axioms Bolza.KYBall.OctagonTrialFaceJets.motion_circle
#print axioms Bolza.KYBall.OctagonTrialFaceJets.motion_oblique
#print axioms Bolza.KYBall.OctagonTrialFaceJets.circle_eventuallyEq
#print axioms Bolza.KYBall.OctagonTrialFaceJets.oblique_eq
#print axioms Bolza.KYBall.OctagonTrialFaceJets.axis_firstJet
