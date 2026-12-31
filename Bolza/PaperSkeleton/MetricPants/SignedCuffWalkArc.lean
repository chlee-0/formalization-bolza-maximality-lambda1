/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SignedCuffPeriodCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SignedCuffWalkArc

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.LiftedSides
open MetricPants.CutPieceCover MetricPants.CutArcLift MetricPants.CutCollarLift
open MetricPants.CutClosedCollar MetricPants.SignedCuffPeriodCut
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}

private theorem boundaryAt_continuous (T : InwardLift hz q) : Continuous (boundaryAt T) := by
  unfold boundaryAt
  exact (cutProject_continuous X.val _).comp
    (((rawPoint_continuous T).comp (continuous_const.prodMk continuous_id)).subtype_mk _)

private theorem boundaryAt_add_one (T : InwardLift hz q) (s : ℝ) :
    boundaryAt T (s + 1) = boundaryAt T s :=
  (boundaryAt_eq_iff T (s + 1) s).mpr (AddCircle.coe_add_period (1 : ℝ) s)

private theorem boundaryAt_injOn_period (T : InwardLift hz q) (s : ℝ) :
    InjOn (boundaryAt T) (Ico s (s + 1)) := by
  intro x hx y hy h
  have hc := (boundaryAt_eq_iff T x y).mp h
  have he := congrArg (AddCircle.equivIco (1 : ℝ) s) hc
  rw [AddCircle.equivIco_coe_eq hx, AddCircle.equivIco_coe_eq hy] at he
  exact congrArg (fun x : Ico s (s + 1) => x.val) he

def cuffWalkParameter (s t : ℝ) (side : Bool) (u : unitInterval) : ℝ :=
  (1 - u.val) * (if side then s + 1 else s) + u.val * t

/-- The two choices of cuff arc both run from the incoming foot to the
outgoing foot, with opposite directions in the angular coordinate. -/
def cuffWalkArc (T : InwardLift hz q) (s t : ℝ) (side : Bool) (u : unitInterval) : Cut A b z :=
  boundaryAt T (cuffWalkParameter s t side u)

theorem cuffWalkArc_start (T : InwardLift hz q) (s t : ℝ) (side : Bool) :
    cuffWalkArc T s t side 0 = boundaryAt T s := by
  cases side <;> simp [cuffWalkArc, cuffWalkParameter, boundaryAt_add_one]

theorem cuffWalkArc_end (T : InwardLift hz q) (s t : ℝ) (side : Bool) :
    cuffWalkArc T s t side 1 = boundaryAt T t := by
  simp [cuffWalkArc, cuffWalkParameter]

theorem cuffWalkArc_mem (T : InwardLift hz q) (s t : ℝ) (side : Bool) (u : unitInterval) :
    cuffWalkArc T s t side u ∈ signedBoundary hz q :=
  boundaryAt_mem T (cuffWalkParameter s t side u)

theorem cuffWalkArc_continuous (T : InwardLift hz q) (s t : ℝ) (side : Bool) :
    Continuous (cuffWalkArc T s t side) := by
  change Continuous (boundaryAt T ∘ cuffWalkParameter s t side)
  apply (boundaryAt_continuous T).comp
  unfold cuffWalkParameter
  fun_prop

private theorem parameter_mem_Icc {a b : ℝ} (h : a ≤ b) (u : unitInterval) :
    (1 - u.val) * a + u.val * b ∈ Icc a b := by
  have h₀ := mul_nonneg u.property.1 (sub_nonneg.mpr h)
  have h₁ := mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr h)
  exact ⟨by nlinarith only [h₀], by nlinarith only [h₁]⟩

theorem cuffWalkArc_injective (T : InwardLift hz q) {s t : ℝ} (hst : s < t) (hts : t < s + 1)
    (side : Bool) : Function.Injective (cuffWalkArc T s t side) := by
  intro u v h
  have hm (w : unitInterval) :
      cuffWalkParameter s t side w ∈
        Ico (if side then t else s) ((if side then t else s) + 1) := by
    cases side
    · have hw := parameter_mem_Icc hst.le w
      exact ⟨hw.1, hw.2.trans_lt hts⟩
    · have hw := parameter_mem_Icc hts.le (unitInterval.symm w)
      change (1 - (1 - w.val)) * t + (1 - w.val) * (s + 1) ∈ Icc t (s + 1) at hw
      have hswap : cuffWalkParameter s t true w = (1 - (1 - w.val)) * t + (1 - w.val) * (s + 1) := by
        simp [cuffWalkParameter] <;> ring
      rw [hswap]
      have hupper : s + 1 < t + 1 := by linarith only [hst]
      exact ⟨hw.1, hw.2.trans_lt hupper⟩
  have he := boundaryAt_injOn_period T (if side then t else s) (hm u) (hm v) h
  apply Subtype.ext
  have hz : t - (if side then s + 1 else s) ≠ 0 := by
    cases side
    · exact sub_ne_zero.mpr hst.ne'
    · exact sub_ne_zero.mpr hts.ne
  apply mul_right_cancel₀ hz
  unfold cuffWalkParameter at he
  nlinarith only [he]

private theorem affine_open_range {a b : ℝ} (hab : a < b) :
    (fun u : unitInterval => (1 - u.val) * a + u.val * b) '' Ioo (0 : unitInterval) 1 =
      Ioo a b := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    change 0 < u.val ∧ u.val < 1 at hu
    have h₀ := mul_pos hu.1 (sub_pos.mpr hab)
    have h₁ := mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hab)
    exact ⟨by nlinarith only [h₀], by nlinarith only [h₁]⟩
  · intro hx
    have hden : 0 < b - a := sub_pos.mpr hab
    have h₀ : 0 < (x - a) / (b - a) := div_pos (sub_pos.mpr hx.1) hden
    have h₁ : (x - a) / (b - a) < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hx.2 a)
    let u : unitInterval := ⟨(x - a) / (b - a), h₀.le, h₁.le⟩
    refine ⟨u, ⟨h₀, h₁⟩, ?_⟩
    change (1 - (x - a) / (b - a)) * a + ((x - a) / (b - a)) * b = x
    field_simp [hden.ne'] <;> ring

theorem cuffWalkArc_open_positive (T : InwardLift hz q) {s t : ℝ} (hst : s < t) :
    cuffWalkArc T s t false '' Ioo (0 : unitInterval) 1 = boundaryAt T '' Ioo s t := by
  let f : unitInterval → ℝ := fun u => (1 - u.val) * s + u.val * t
  have he : cuffWalkArc T s t false = fun u => boundaryAt T (f u) := by
    funext u
    simp [cuffWalkArc, cuffWalkParameter, f]
  calc
    _ = (fun u => boundaryAt T (f u)) '' Ioo (0 : unitInterval) 1 :=
      congrArg (fun g : unitInterval → Cut A b z => g '' Ioo (0 : unitInterval) 1) he
    _ = boundaryAt T '' (f '' Ioo (0 : unitInterval) 1) := (image_image (boundaryAt T) f _).symm
    _ = _ := congrArg (fun K : Set ℝ => boundaryAt T '' K) (affine_open_range hst)

theorem cuffWalkArc_open_negative (T : InwardLift hz q) {s t : ℝ} (hts : t < s + 1) :
    cuffWalkArc T s t true '' Ioo (0 : unitInterval) 1 = boundaryAt T '' Ioo t (s + 1) := by
  have hs : unitInterval.symm '' Ioo (0 : unitInterval) 1 = Ioo (0 : unitInterval) 1 := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      change 0 < (1 - v.val) ∧ (1 - v.val) < 1
      exact ⟨sub_pos.mpr hv.2, sub_lt_self _ hv.1⟩
    · intro hu
      refine ⟨unitInterval.symm u, ?_, unitInterval.symm_symm u⟩
      change 0 < (1 - u.val) ∧ (1 - u.val) < 1
      exact ⟨sub_pos.mpr hu.2, sub_lt_self _ hu.1⟩
  calc
    _ = boundaryAt T '' ((fun v : unitInterval => (1 - v.val) * t + v.val * (s + 1)) ''
          (unitInterval.symm '' Ioo (0 : unitInterval) 1)) := by
      simp only [image_image]
      apply congrArg (fun f : unitInterval → Cut A b z => f '' Ioo (0 : unitInterval) 1)
      funext u
      unfold cuffWalkArc cuffWalkParameter
      apply congrArg (boundaryAt T)
      change (1 - u.val) * (s + 1) + u.val * t =
        (1 - (1 - u.val)) * t + (1 - u.val) * (s + 1)
      ring
    _ = _ := by rw [hs, affine_open_range hts]

theorem cuffWalkArc_open_disjoint (T : InwardLift hz q) {s t : ℝ}
    (hst : s < t) (hts : t < s + 1) :
    Disjoint (cuffWalkArc T s t false '' Ioo (0 : unitInterval) 1)
      (cuffWalkArc T s t true '' Ioo (0 : unitInterval) 1) := by
  rw [cuffWalkArc_open_positive T hst, cuffWalkArc_open_negative T hts]
  apply disjoint_left.mpr
  rintro y ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
  have he : b = a := boundaryAt_injOn_period T s
    ⟨(hst.trans hb.1).le, hb.2⟩ ⟨ha.1.le, ha.2.trans hts⟩ h
  have hba : t < a := he ▸ hb.1
  exact (not_lt_of_ge hba.le) ha.2

end Bolza.PaperSkeleton.MetricPants.SignedCuffWalkArc
