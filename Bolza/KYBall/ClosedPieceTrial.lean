/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.LocallyFinite

/-! First derivative gluing for a trial on a finite collection of closed chambers. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.ClosedPieceTrial

open Asymptotics Filter Set Topology
open scoped ContDiff

variable {ι E F : Type*} [Finite ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Agreeing values and derivatives on the closed chamber overlaps give a
(C^1) trial. The argument includes points where more than two chambers meet. -/
theorem contDiffOn_of_matching {U : Set E} (hU : IsOpen U)
    (region : ι → Set E) (hclosed : ∀ i, IsClosed (region i))
    (choosePiece : E → ι) (hmem : ∀ x ∈ U, x ∈ region (choosePiece x))
    (branch : ι → E → F)
    (hreg : ∀ i x, x ∈ U → x ∈ region i → ContDiffAt ℝ 1 (branch i) x)
    (hval : ∀ i j x, x ∈ U → x ∈ region i → x ∈ region j → branch i x = branch j x)
    (hder : ∀ i j x, x ∈ U → x ∈ region i → x ∈ region j →
      fderiv ℝ (branch i) x = fderiv ℝ (branch j) x) :
    ContDiffOn ℝ 1 (fun x => branch (choosePiece x) x) U := by
  classical
  let glued : E → F := fun x => branch (choosePiece x) x
  let D : E → E →L[ℝ] F := fun x => fderiv ℝ (branch (choosePiece x)) x
  have hnear (x : E) (hx : x ∈ U) :
      ∀ᶠ y in 𝓝 x, y ∈ U ∧ x ∈ region (choosePiece y) := by
    have hstay (i : ι) : ∀ᶠ y in 𝓝 x, y ∈ region i → x ∈ region i := by
      by_cases hi : x ∈ region i
      · exact Eventually.of_forall fun _ _ => hi
      · filter_upwards [(hclosed i).isOpen_compl.mem_nhds hi] with y hy hyi
        exact (hy hyi).elim
    filter_upwards [hU.mem_nhds hx, eventually_all.mpr hstay] with y hy hkeep
    exact ⟨hy, hkeep (choosePiece y) (hmem y hy)⟩
  have hdiff (x : E) (hx : x ∈ U) : HasFDerivAt glued (D x) x := by
    apply hasFDerivAt_iff_isLittleO.mpr
    apply IsLittleO.of_bound
    intro ε hε
    have hbound (i : ι) : ∀ᶠ y in 𝓝 x, x ∈ region i →
        ‖branch i y - glued x - D x (y - x)‖ ≤ ε * ‖y - x‖ := by
      by_cases hi : x ∈ region i
      · have hb := ((hreg i x hx hi).differentiableAt one_ne_zero).hasFDerivAt
        filter_upwards [(hasFDerivAt_iff_isLittleO.mp hb).bound hε] with y hy _
        change ‖branch i y - branch (choosePiece x) x -
          fderiv ℝ (branch (choosePiece x)) x (y - x)‖ ≤ ε * ‖y - x‖
        rw [← hval i (choosePiece x) x hx hi (hmem x hx),
          ← hder i (choosePiece x) x hx hi (hmem x hx)]
        exact hy
      · exact Eventually.of_forall fun _ hy => (hi hy).elim
    filter_upwards [hnear x hx, eventually_all.mpr hbound] with y hy hb
    exact hb (choosePiece y) hy.2
  have hDf : Set.EqOn (fderiv ℝ glued) D U := fun x hx => (hdiff x hx).fderiv
  have hcont (x : E) (hx : x ∈ U) : ContinuousAt D x := by
    refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    have hbound (i : ι) : ∀ᶠ y in 𝓝 x, x ∈ region i →
        dist (fderiv ℝ (branch i) y) (D x) < ε := by
      by_cases hi : x ∈ region i
      · have hc := ((hreg i x hx hi).fderiv_right (m := 0) (by simp)).continuousAt
        filter_upwards [Metric.continuousAt_iff'.mp hc ε hε] with y hy _
        change dist (fderiv ℝ (branch i) y) (fderiv ℝ (branch (choosePiece x)) x) < ε
        rw [← hder i (choosePiece x) x hx hi (hmem x hx)]
        exact hy
      · exact Eventually.of_forall fun _ hy => (hi hy).elim
    filter_upwards [hnear x hx, eventually_all.mpr hbound] with y hy hb
    exact hb (choosePiece y) hy.2
  have hcontinuous : ContinuousOn D U :=
    fun x hx => (hcont x hx).continuousWithinAt
  have hC : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) glued U :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      ⟨fun x hx => (hdiff x hx).differentiableAt.differentiableWithinAt,
        by simp, contDiffOn_zero.mpr (hcontinuous.congr hDf)⟩
  simpa only [zero_add] using hC

/-- The same gluing works for a closed cover locally finite inside the open set. In a neighborhood
of each point only the finitely many pieces meeting that neighborhood enter
the first derivative calculation. -/
theorem contDiffOn_of_matching_near {κ : Type*}
    {U : Set E} (hU : IsOpen U)
    (region : κ → Set E) (hclosed : ∀ i, IsClosed (region i))
    (hlf : ∀ x ∈ U, ∃ S ∈ 𝓝 x, {i | (region i ∩ S).Nonempty}.Finite)
    (choosePiece : E → κ) (hmem : ∀ x ∈ U, x ∈ region (choosePiece x))
    (branch : κ → E → F)
    (hreg : ∀ i x, x ∈ U → x ∈ region i → ContDiffAt ℝ 1 (branch i) x)
    (hval : ∀ i j x, x ∈ U → x ∈ region i → x ∈ region j → branch i x = branch j x)
    (hder : ∀ i j x, x ∈ U → x ∈ region i → x ∈ region j →
      fderiv ℝ (branch i) x = fderiv ℝ (branch j) x) :
    ContDiffOn ℝ 1 (fun x => branch (choosePiece x) x) U := by
  classical
  intro x hx
  obtain ⟨S, hS, hfin⟩ := hlf x hx
  obtain ⟨W, hWS, hW, hxW⟩ := mem_nhds_iff.mp hS
  let J : Set κ := {i | (region i ∩ S).Nonempty}
  letI : Finite J := hfin.to_subtype
  have hm (y : E) (hy : y ∈ U ∩ W) : choosePiece y ∈ J :=
    ⟨y, hmem y hy.1, hWS hy.2⟩
  let pick (y : E) : J := if hy : y ∈ U ∩ W then ⟨choosePiece y, hm y hy⟩
    else ⟨choosePiece x, hm x ⟨hx, hxW⟩⟩
  have hpick (y : E) (hy : y ∈ U ∩ W) : (pick y : κ) = choosePiece y := by
    unfold pick
    rw [dif_pos hy]
  have hOpen := hU.inter hW
  have hC := contDiffOn_of_matching hOpen (fun j : J => region j) (fun j => hclosed j)
    pick (fun y hy => by rw [hpick y hy]; exact hmem y hy.1)
    (fun j : J => branch j) (fun j y hy hj => hreg j y hy.1 hj)
    (fun i j y hy hi hj => hval i j y hy.1 hi hj)
    (fun i j y hy hi hj => hder i j y hy.1 hi hj)
  have hn : ∀ᶠ y in 𝓝 x, y ∈ U ∩ W := hOpen.mem_nhds (show x ∈ U ∩ W from ⟨hx, hxW⟩)
  have he : (fun y => branch (pick y : κ) y) =ᶠ[𝓝 x] (fun y => branch (choosePiece y) y) :=
    hn.mono fun y hy => congrArg (fun i => branch i y) (hpick y hy)
  exact ((hC.contDiffAt hn).congr_of_eventuallyEq he.symm).contDiffWithinAt

/-- Gluing on a closed cover locally finite in the ambient space. -/
theorem contDiffOn_of_locallyFinite_matching {κ : Type*}
    {U : Set E} (hU : IsOpen U)
    (region : κ → Set E) (hclosed : ∀ i, IsClosed (region i)) (hlf : LocallyFinite region)
    (choosePiece : E → κ) (hmem : ∀ x ∈ U, x ∈ region (choosePiece x))
    (branch : κ → E → F)
    (hreg : ∀ i x, x ∈ U → x ∈ region i → ContDiffAt ℝ 1 (branch i) x)
    (hval : ∀ i j x, x ∈ U → x ∈ region i → x ∈ region j → branch i x = branch j x)
    (hder : ∀ i j x, x ∈ U → x ∈ region i → x ∈ region j →
      fderiv ℝ (branch i) x = fderiv ℝ (branch j) x) :
    ContDiffOn ℝ 1 (fun x => branch (choosePiece x) x) U :=
  contDiffOn_of_matching_near hU region hclosed (fun x _ => hlf x)
    choosePiece hmem branch hreg hval hder

end Bolza.KYBall.ClosedPieceTrial

#print axioms Bolza.KYBall.ClosedPieceTrial.contDiffOn_of_matching

#print axioms Bolza.KYBall.ClosedPieceTrial.contDiffOn_of_locallyFinite_matching

#print axioms Bolza.KYBall.ClosedPieceTrial.contDiffOn_of_matching_near
