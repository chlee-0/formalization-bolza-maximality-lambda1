/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.RealizeMarkedCuts
import Bolza.PaperSkeleton.MetricPants.CutCollarPeriod
import Bolza.PaperSkeleton.MetricPants.CutSideHomeomorph
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeNativeCuff

open scoped UpperHalfPlane
open PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open PaperSkeleton.MetricPants.ActualCollars
open PaperSkeleton.MetricPants.CutCollarLift
open PaperSkeleton.MetricPants.CutCollarPeriod
open PaperSkeleton.MetricPants.CutSideHomeomorph
open PaperSkeleton.MetricPants.FermiStrips
open PaperSkeleton.MetricPants.LiftedSides (piece)
open PaperSkeleton.MetricPants.SignedCuffPeriodCut
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

/-- The original native axis projected with its period-one coordinate. -/
def axisValue (A : Collars D) (i : Fin 3) (s : ℝ) : X.val.carrier :=
  X.val.projection (chart (A.axis i) (0, s))

private theorem axisValue_add_int (A : Collars D) (i : Fin 3) (s : ℝ) (n : ℤ) :
    axisValue A i (s + (n : ℝ)) = axisValue A i s := by
  rw [axisValue, chart_add_int, projection_invariant] <;> rfl

theorem forget_boundaryAt_eq_axisValue {A : Collars D} {b : Bool} {z : ℍ}
    {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}
    (T : InwardLift hz q) (s : ℝ) :
    forgetCut X.val (piece X.val (D.side b) z) (boundaryAt T s) = axisValue A q.val.1 s := by
  unfold boundaryAt rawPoint
  rw [forgetCut_proj, projection_invariant]
  have h : signedRadius q.val.2 0 = 0 := by cases q.val.2 <;> simp [signedRadius]
  rw [h] <;> rfl

private theorem native_periodic (A : Collars D) (i : Fin 3) (d : Bool) :
    Function.Periodic (fun s => axisValue A i (angularSign d * (s / l.val i))) (l.val i) := by
  intro s
  have hL := (l.property i).ne'
  change axisValue A i (angularSign d * ((s + l.val i) / l.val i)) = _
  rw [add_div, div_self hL, mul_add, mul_one]
  cases d
  · simpa [angularSign] using axisValue_add_int A i (s / l.val i) 1
  · simpa [angularSign] using axisValue_add_int A i (-(s / l.val i)) (-1)

/-- The actual cuff with physical arclength and either orientation. -/
@[no_expose] def nativeCuff (A : Collars D) (i : Fin 3) (d : Bool) : AddCircle (l.val i) → X.val.carrier :=
  (native_periodic A i d).lift

theorem nativeCuff_coe (A : Collars D) (i : Fin 3) (d : Bool) (s : ℝ) :
    nativeCuff A i d (s : AddCircle (l.val i)) = axisValue A i (angularSign d * (s / l.val i)) :=
  (native_periodic A i d).lift_coe s

theorem nativeCuff_injective (A : Collars D) (i : Fin 3) (d : Bool) :
    Function.Injective (nativeCuff A i d) := by
  intro x y h
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  simp only [nativeCuff_coe, axisValue] at h
  have hz : |(0 : ℝ)| < A.width := by simpa only [abs_zero] using A.positive
  obtain ⟨n, hn⟩ := projected_fermi_period i
    (p := (0, angularSign d * (s / l.val i)))
    (p' := (0, angularSign d * (t / l.val i))) hz hz h
  have he : angularSign d * (t / l.val i) = angularSign d * (s / l.val i) + (n : ℝ) :=
    congrArg Prod.snd hn
  have ht : t = s + ((if d then -n else n : ℤ) : ℝ) * l.val i := by
    have hm := congrArg (fun z : ℝ => z * l.val i) he
    cases d <;>
      simp [angularSign, add_mul, div_mul_cancel₀ _ (l.property i).ne'] at hm ⊢ <;>
      linarith only [hm]
  have hper : ((((if d then -n else n : ℤ) : ℝ) * l.val i : ℝ) : AddCircle (l.val i)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨_, by rw [zsmul_eq_mul]⟩
  change (s : AddCircle (l.val i)) = (t : AddCircle (l.val i))
  rw [ht, AddCircle.coe_add, hper, add_zero]

end Bolza.ThetaFamily.Dumbbell.RealizeNativeCuff
