/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.IntegratedChart.DiskImage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.BallImage

open Metric Set Topology TauCeti Relative Degree

abbrev Ball (r : ℝ) := closedBall (0 : Model) r

def zeroPoint (r : ℝ) (hr : 0 < r) : Ball r :=
  ⟨0, mem_closedBall_self hr.le⟩

def scaledPoint {r R : ℝ} (a : ℝ) (ha : 0 ≤ a) (h : a * r ≤ R)
    (x : Ball r) : Ball R :=
  ⟨a • (x : Model), mem_closedBall_zero_iff.mpr <| by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp x.property) ha).trans h⟩

private theorem continuous_scaledPoint {r R : ℝ} (a : ℝ) (ha : 0 ≤ a) (h : a * r ≤ R) :
    Continuous (scaledPoint a ha h) := by
  have hval : Continuous (Subtype.val : Ball r → Model) := continuous_subtypeVal
  have hscale : Continuous (fun x : Ball r => a • (x : Model)) :=
    (continuous_const : Continuous (fun _ : Ball r => a)).smul hval
  exact hscale.subtype_mk (fun x => (scaledPoint a ha h x).property)

/-- Scale the actual Euclidean disk used by singular homology to radius r. -/
def scaleDisk {r : ℝ} (hr : 0 < r) : Disk ≃ₜ Ball r where
  toFun x := scaledPoint (r := 1) (R := r) r hr.le (mul_one r).le (x : ULift.{0} (Ball 1)).down
  invFun x := (ULift.up (scaledPoint (r := r) (R := 1) r⁻¹ (inv_nonneg.mpr hr.le)
    (inv_mul_cancel₀ hr.ne').le x) : ULift.{0} (Ball 1))
  left_inv x := by
    apply ULift.ext
    apply Subtype.ext
    change r⁻¹ • (r • ((x : ULift.{0} (Ball 1)).down : Model)) =
      ((x : ULift.{0} (Ball 1)).down : Model)
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  right_inv x := by
    apply Subtype.ext
    change r • (r⁻¹ • (x : Model)) = (x : Model)
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  continuous_toFun := by
    have hdown : Continuous (ULift.down : ULift.{0} (Ball 1) → Ball 1) := continuous_uliftDown
    exact (continuous_scaledPoint (r := 1) (R := r) r hr.le (mul_one r).le).comp hdown
  continuous_invFun := by
    have hup : Continuous (ULift.up : Ball 1 → ULift.{0} (Ball 1)) := continuous_uliftUp
    exact hup.comp (continuous_scaledPoint (r := r) (R := 1) r⁻¹ (inv_nonneg.mpr hr.le)
      (inv_mul_cancel₀ hr.ne').le)

theorem scaleDisk_apply_val {r : ℝ} (hr : 0 < r) (x : Disk) :
    (scaleDisk hr x : Model) = r • ((x : ULift.{0} (Ball 1)).down : Model) := rfl

theorem scaleDisk_center {r : ℝ} (hr : 0 < r) : scaleDisk hr Relative.center = zeroPoint r hr := by
  apply Subtype.ext
  rw [scaleDisk_apply_val, coe_diskCenter_down]
  exact smul_zero _

theorem scaleDisk_boundary {r : ℝ} (hr : 0 < r) (b : DiskBoundary) :
    ‖(scaleDisk hr (boundaryInclusion b) : Model)‖ = r := by
  have hb := (mem_range_diskBoundaryInclusion_iff (boundaryInclusion b)).mp ⟨b, rfl⟩
  rw [scaleDisk_apply_val, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hb, mul_one]

/-- Closed-ball image criterion in Euclidean coordinates, with the path in the
actual target six-manifold. -/
theorem exists_preimage_norm_lt {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Model M] {r : ℝ} (hr : 0 < r) (f : C(Ball r, M))
    (hUnique : f ⁻¹' ({f (zeroPoint r hr)} : Set M) ⊆ ({zeroPoint r hr} : Set (Ball r)))
    (hLocal : IsLocalHomeomorphOn f ({zeroPoint r hr} : Set (Ball r)))
    {y : M} (γ : Path (f (zeroPoint r hr)) y)
    (hAvoid : ∀ t, γ t ∉ f '' {x : Ball r | ‖(x : Model)‖ = r}) :
    ∃ x : Ball r, ‖(x : Model)‖ < r ∧ f x = y := by
  let e := scaleDisk hr
  let g : C(Disk, M) := f.comp e.toContinuousMap
  have he : e Relative.center = zeroPoint r hr := scaleDisk_center hr
  have hgc : g Relative.center = f (zeroPoint r hr) := congrArg f he
  have hgUnique : g ⁻¹' ({g Relative.center} : Set M) ⊆ ({Relative.center} : Set Disk) := by
    intro x hx
    apply mem_singleton_iff.2
    apply e.injective
    refine (mem_singleton_iff.1 (hUnique ?_)).trans he.symm
    exact mem_singleton_iff.2 ((mem_singleton_iff.1 hx).trans hgc)
  have hgLocal : IsLocalHomeomorphOn g ({Relative.center} : Set Disk) :=
    hLocal.comp e.isLocalHomeomorph.isLocalHomeomorphOn (fun x hx =>
      mem_singleton_iff.2 ((congrArg e (mem_singleton_iff.1 hx)).trans he))
  let p : Path (g Relative.center) y := γ.cast hgc rfl
  have hp : ∀ t, p t ∉ boundaryImage g := by
    intro t ht
    obtain ⟨b, hb⟩ := ht
    exact hAvoid t ⟨e (boundaryInclusion b), scaleDisk_boundary hr b, hb⟩
  obtain ⟨x, _, hx⟩ := DiskImage.exists_interior_preimage g hgUnique hgLocal p hp
  refine ⟨e x, lt_of_le_of_ne (mem_closedBall_zero_iff.mp (e x).property) ?_, hx⟩
  intro hxBoundary
  exact hAvoid 1 ⟨e x, hxBoundary, hx.trans γ.target.symm⟩

end Bolza.PaperSkeleton.IntegratedChart.BallImage
