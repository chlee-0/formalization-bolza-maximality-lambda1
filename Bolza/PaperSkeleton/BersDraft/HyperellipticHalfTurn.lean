/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticMidpoint
public import Bolza.ThetaFamily.AtlasMetric.ChainMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticHalfTurn

open scoped UpperHalfPlane
open Set Metric Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.AtlasMetric.ChainCharts
open ThetaFamily.AtlasMetric.ChainDistance
open ThetaFamily.AtlasMetric.ChainMetric
open HyperellipticMidpoint

universe u v
variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]

private theorem midpoint_in_double_ball {p x y : ℍ} {r : ℝ}
    (hx : dist x p < r) (hy : dist y p < r) : dist (midpoint x y) p < 2 * r := by
  have h₁ := dist_triangle (midpoint x y) x p
  rw [dist_midpoint_left] at h₁
  have h₂ := dist_triangle x p y
  rw [dist_comm p y] at h₂
  linarith only [h₁, h₂, hx, hy]

private theorem chart_midpoint_fixed (A : MobiusAtlas.{u, v} X) {i : A.ι}
    {f : X → X} (hD : ∀ z w, chainDist A (f z) (f w) = chainDist A z w)
    (hinv : Function.Involutive f) {V : Set X}
    (hchart : ∀ {z w}, z ∈ V → w ∈ V → chainDist A z w = dist (A.chart i z) (A.chart i w))
    {x y : X} (hx : x ∈ V) (hfx : f x ∈ V) (hy : y ∈ V) (hfy : f y ∈ V)
    (hyi : y ∈ A.dom i) (hfyi : f y ∈ A.dom i)
    (hm : A.chart i y = midpoint (A.chart i x) (A.chart i (f x))) : f y = y := by
  have hl : dist (A.chart i (f y)) (A.chart i x) = dist (A.chart i y) (A.chart i (f x)) := by
    rw [← hchart hfy hx, ← hchart hy hfx, ← hD y (f x), hinv x]
  have hr : dist (A.chart i (f y)) (A.chart i (f x)) = dist (A.chart i y) (A.chart i x) := by
    rw [← hchart hfy hfx, ← hchart hy hx, hD]
  rw [hm, dist_midpoint_right] at hl
  rw [hm, dist_midpoint_left] at hr
  have he := (eq_midpoint_of_dists hl hr).trans hm.symm
  have hsub : (⟨f y, hfyi⟩ : A.dom i) = ⟨y, hyi⟩ := (A.isOpenEmbedding_chart i).injective he
  exact congrArg Subtype.val hsub

/-- Near an isolated fixed point, the midpoint of a point and its image
must be that fixed point. The chart ball keeps all distances intrinsic. -/
theorem chain_halfTurn (A : MobiusAtlas.{u, v} X) {f : X → X}
    (hD : ∀ z w, chainDist A (f z) (f w) = chainDist A z w)
    (hinv : Function.Involutive f) (hfinite : {z | f z = z}.Finite) {p : X} (hp : f p = p) :
    ∃ r > 0, ∀ x, chainDist A p x < r → chainDist A x (f x) = 2 * chainDist A p x := by
  obtain ⟨i, hi⟩ := A.cover p
  obtain ⟨R, hR, hball⟩ := exists_chartClosedBall A i hi
  let V := ({z | f z = z} \ {p})ᶜ
  have hVo : IsOpen V := (hfinite.subset diff_subset).isClosed.isOpen_compl
  have hpV : p ∈ V := fun hn => hn.2 (mem_singleton p)
  obtain ⟨ε, hε, hV⟩ := (isOpen_iff_chainDist A V).mp hVo p hpV
  let r := min (R / 4) ε / 2
  have hr : 0 < r := half_pos (lt_min (by positivity) hε)
  have hRmin : 2 * r ≤ R / 4 := by dsimp [r]; linarith only [min_le_left (R / 4) ε]
  have hεmin : 2 * r ≤ ε := by dsimp [r]; linarith only [min_le_right (R / 4) ε]
  let B := chartPreimage A i (ball (A.chart i p) (R / 4))
  have hB : {x | chainDist A p x < R / 4} = B := centered_ball A i hi (by positivity) le_rfl hball
  have hpB : p ∈ B := ⟨hi, mem_ball_self (by positivity)⟩
  have hchart {x y : X} (hx : x ∈ B) (hy : y ∈ B) :
      chainDist A x y = dist (A.chart i x) (A.chart i y) :=
    chainDist_eq_chart_dist A i _ hR hball hx hy
  have hcentre (x : X) : chainDist A p (f x) = chainDist A p x := by
    simpa only [hp] using hD p x
  refine ⟨r, hr, fun x hx => ?_⟩
  have hfx : chainDist A p (f x) < r := (hcentre x).trans_lt hx
  have hrR : r ≤ R / 4 := by linarith only [hr, hRmin]
  have hxB : x ∈ B := by rw [← hB]; exact hx.trans_le hrR
  have hfxB : f x ∈ B := by rw [← hB]; exact hfx.trans_le hrR
  have hnear {z : X} (hzB : z ∈ B) (hz : chainDist A p z < r) :
      dist (A.chart i z) (A.chart i p) < r := by
    rw [dist_comm, ← hchart hpB hzB]
    exact hz
  let m := midpoint (A.chart i x) (A.chart i (f x))
  have hm : dist m (A.chart i p) < 2 * r :=
    midpoint_in_double_ball (hnear hxB hx) (hnear hfxB hfx)
  have hmR : dist m (A.chart i p) < R / 4 := hm.trans_le hRmin
  obtain ⟨y, hy⟩ := hball (show m ∈ closedBall (A.chart i p) R from
    hmR.le.trans (by linarith only [hR]))
  change A.chart i y.val = m at hy
  have hyB : y.val ∈ B := ⟨y.property, by change dist (A.chart i y.val) (A.chart i p) < _; rwa [hy]⟩
  have hynear : chainDist A p y.val < 2 * r := by
    rw [hchart hpB hyB, dist_comm, hy]
    exact hm
  have hfynear : chainDist A p (f y.val) < 2 * r := (hcentre y.val).trans_lt hynear
  have hfyB : f y.val ∈ B := by rw [← hB]; exact hfynear.trans_le hRmin
  have hfix := chart_midpoint_fixed A hD hinv hchart hxB hfxB hyB hfyB y.property hfyB.1 hy
  have he : y.val = p := by
    by_contra hne
    exact (hV y.val (hynear.trans_le hεmin)) ⟨hfix, hne⟩
  have hmid := dist_midpoint_left (A.chart i x) (A.chart i (f x))
  change dist m (A.chart i x) = _ at hmid
  rw [← hy, he] at hmid
  rw [hchart hxB hfxB, hchart hpB hxB]
  linarith only [hmid]

end Bolza.PaperSkeleton.BersDraft.HyperellipticHalfTurn
