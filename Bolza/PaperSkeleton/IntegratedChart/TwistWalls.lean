/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Straightening.Simplicity
import Bolza.SpectralTrace.NativeFundamentalDomain
import Bolza.WPNativeQuadraticPullback
import Mathlib.Topology.Algebra.Module.Cardinality

/-! A uniform local distance bound away from countably many lifted
collar walls gives local Lipschitz continuity everywhere. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TwistWalls
open Set Filter Model
open Straightening.Simplicity (projection_eq_iff_deck)
open WPNativeQuadraticPullback (upperExpression)
open UpperHalfPlane (ofComplex)
open scoped UpperHalfPlane Topology NNReal

/-! ## One variable -/

/-- A continuous path with the pointwise bound `C` off a countable set moves at most `C` in unit time. -/
theorem dist_le_of_countable {Y : Type*} [PseudoMetricSpace Y] {f : ℝ → Y} (hf : ContinuousOn f (Icc 0 1)) {K : Set ℝ} (hK : K.Countable) {C : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ K → ∃ s ∈ 𝓝 t, ∀ v ∈ s, v ∈ Icc (0 : ℝ) 1 → dist (f v) (f t) ≤ C * |v - t|) : dist (f 1) (f 0) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_contra hn
  have hn := not_le.mp hn
  let g : ℝ → ℝ := fun t => dist (f t) (f 0) - (C + ε) * t
  have hg : ContinuousOn g (Icc 0 1) := (continuous_dist.comp_continuousOn (hf.prodMk continuousOn_const)).sub (continuous_const.mul continuous_id).continuousOn
  have g0 : g 0 = 0 := by simp [g]
  have g1 : 0 < g 1 := by simp only [g]; linarith
  -- a level that the exceptional set does not reach
  obtain ⟨c, hcK, hc0, hc1⟩ := (Set.Countable.dense_compl ℝ (hK.image g)).exists_between g1
  have hS : IsCompact (Icc (0 : ℝ) 1 ∩ g ⁻¹' Iic c) :=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t, ⟨ht, htc⟩, hmax⟩ := hS.exists_isGreatest ⟨0, left_mem_Icc.mpr zero_le_one, by rw [mem_preimage, g0]; exact hc0.le⟩
  have he : g t = c := by
    obtain ⟨u, hu, huc⟩ := intermediate_value_Icc ht.2 (hg.mono (Icc_subset_Icc_left ht.1)) ⟨htc, hc1.le⟩
    have hut : u ≤ t := hmax ⟨⟨ht.1.trans hu.1, hu.2⟩, huc.le⟩
    rw [← le_antisymm hut hu.1]; exact huc
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by rintro rfl; linarith)
  obtain ⟨s, hs, hb⟩ := h t ht fun hk => hcK ⟨t, hk, he⟩
  obtain ⟨u, hus, hu⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hs : s ∈ 𝓝[>] t) (Ioo_mem_nhdsGT ht1))
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hu.1.le, hu.2.le⟩
  have b := hb u hus hu'
  rw [abs_of_pos (sub_pos.mpr hu.1)] at b
  have d := dist_triangle (f u) (f t) (f 0)
  have p := mul_pos hε (sub_pos.mpr hu.1)
  have : g u ≤ c := by
    rw [← he]
    simp only [g]
    nlinarith
  exact absurd (hmax ⟨hu', this⟩) (not_le.mpr hu.1)

/-! ## Walls -/

/-- `z` is on the wall of `p`, `q` with constant `τ`. Each equidistant curve of a geodesic has this form, and an isometry carries walls to walls. -/
def OnWall (p q : ℍ) (τ : ℝ) (z : ℍ) : Prop := Real.cosh (dist z p) - Real.cosh (dist z q) = τ

/-- The quadratic equation of a wall in the plane. -/
def wallQ (p q : ℍ) (τ : ℝ) (x : ℂ) : ℝ := Complex.normSq (x - p) / p.im - Complex.normSq (x - q) / q.im - 2 * τ * x.im

theorem wallQ_eq (p q : ℍ) (τ : ℝ) (z : ℍ) : wallQ p q τ z = 2 * z.im * (Real.cosh (dist z p) - Real.cosh (dist z q) - τ) := by
  have hz := z.im_pos.ne'
  have hp := p.im_pos.ne'
  have hq := q.im_pos.ne'
  rw [wallQ, UpperHalfPlane.cosh_dist, UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.dist_eq, Complex.sq_norm, Complex.sq_norm,
    UpperHalfPlane.coe_im]
  field_simp
  ring

theorem onWall_iff (p q : ℍ) (τ : ℝ) (z : ℍ) : OnWall p q τ z ↔ wallQ p q τ z = 0 := by
  rw [wallQ_eq, mul_eq_zero, or_iff_right (mul_pos two_pos z.im_pos).ne', OnWall, sub_eq_zero]

theorem exists_wallQ_ne {p q : ℍ} (h : p ≠ q) (τ : ℝ) : ∃ x : ℂ, wallQ p q τ x ≠ 0 := by
  by_contra hn
  have hn : ∀ x : ℂ, wallQ p q τ x = 0 := fun x => by_contra fun hx => hn ⟨x, hx⟩
  have a := (onWall_iff p q τ p).mpr (hn p)
  have b := (onWall_iff p q τ q).mpr (hn q)
  rw [OnWall, dist_self, Real.cosh_zero] at a b
  rw [dist_comm] at b
  have := Real.one_lt_cosh.mpr (dist_pos.mpr h).ne'
  linarith

theorem wallQ_line (p q : ℍ) (τ : ℝ) (x d : ℂ) : ∃ a b : ℝ, ∀ t : ℝ, wallQ p q τ (x + t * d) = a * t ^ 2 + b * t + wallQ p q τ x := by
  refine ⟨Complex.normSq d / p.im - Complex.normSq d / q.im,
    2 * (d.re * (x.re - p.re) + d.im * (x.im - p.im)) / p.im - 2 * (d.re * (x.re - q.re) + d.im * (x.im - q.im)) / q.im - 2 * τ * d.im, fun t => ?_⟩
  simp only [wallQ, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

/-- A segment with one end off a wall meets it in a finite set. -/
theorem finite_on_line (p q : ℍ) (τ : ℝ) (x d : ℂ) (h : wallQ p q τ (x + d) ≠ 0) : {t : ℝ | wallQ p q τ (x + t * d) = 0}.Finite := by
  obtain ⟨a, b, e⟩ := wallQ_line p q τ x d
  open Polynomial in
  let P : ℝ[X] := C a * X ^ 2 + C b * X + C (wallQ p q τ x)
  have hP (t : ℝ) : P.eval t = wallQ p q τ (x + t * d) := by rw [e]; simp [P]
  have h0 : P ≠ 0 := by
    intro hz
    have := hP 1
    rw [hz, Polynomial.eval_zero, Complex.ofReal_one, one_mul] at this
    exact h this.symm
  refine P.roots.toFinset.finite_toSet.subset fun t ht => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot, hP]
  exact ht

theorem wallQ_continuous (p q : ℍ) (τ : ℝ) : Continuous (wallQ p q τ) :=
  (((Complex.continuous_normSq.comp (continuous_id.sub continuous_const)).div_const _).sub
    ((Complex.continuous_normSq.comp (continuous_id.sub continuous_const)).div_const _)).sub (continuous_const.mul Complex.continuous_im)

theorem dense_off_wall {p q : ℍ} (h : p ≠ q) (τ : ℝ) : Dense {x : ℂ | wallQ p q τ x ≠ 0} := by
  obtain ⟨y, hy⟩ := exists_wallQ_ne h τ
  intro x
  have hf := finite_on_line p q τ x (y - x) (by rwa [add_sub_cancel])
  have c : Continuous fun t : ℝ => x + (t : ℂ) * (y - x) := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hDense : Dense {t : ℝ | wallQ p q τ (x + (t : ℂ) * (y - x)) = 0}ᶜ :=
    Set.Countable.dense_compl ℝ hf.countable
  have hMap : MapsTo (fun t : ℝ => x + (t : ℂ) * (y - x))
      {t : ℝ | wallQ p q τ (x + (t : ℂ) * (y - x)) = 0}ᶜ
      {w : ℂ | wallQ p q τ w ≠ 0} := fun _ ht => ht
  simpa using map_mem_closure c (hDense 0) hMap

/-! ## The half-plane -/

/-- **Walls are removable, in the hyperbolic distance of the target.** -/
theorem lipschitz_ball {ι Y : Type*} [Countable ι] [PseudoMetricSpace Y] (p q : ι → ℍ) (τ : ι → ℝ) (hpq : ∀ n, p n ≠ q n) {T : ℍ → Y} (hT : Continuous T)
    {C : ℝ≥0} (h : ∀ z, (∀ n, ¬ OnWall (p n) (q n) (τ n) z) → ∃ s ∈ 𝓝 z, ∀ u ∈ s, dist (T u) (T z) ≤ C * dist u z) (z : ℍ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (T ∘ ofComplex) (Metric.ball (z : ℂ) (z.im / 2)) := by
  let m : ℝ≥0 := ⟨z.im / 2, (half_pos z.im_pos).le⟩
  have hm : (0 : ℝ) < m := half_pos z.im_pos
  let B := Metric.ball (z : ℂ) (z.im / 2)
  have im (x : ℂ) (hx : x ∈ B) : (m : ℝ) < x.im := by
    have hNorm : ‖x - (z : ℂ)‖ < z.im / 2 := by
      rwa [← Complex.dist_eq]
    have hIm : |x.im - z.im| < z.im / 2 := by
      simpa only [Complex.sub_im, UpperHalfPlane.coe_im] using
        (Complex.abs_im_le_norm (x - (z : ℂ))).trans_lt hNorm
    have hLower : -(z.im / 2) < x.im - z.im := (abs_lt.mp hIm).1
    change z.im / 2 < x.im
    exact (by linarith only [hLower])
  have co (x : ℂ) (hx : 0 < x.im) : ContinuousAt ofComplex x :=
    ofComplex.continuousAt (ofComplex.map_target (mem_univ (⟨x, hx⟩ : ℍ)))
  have hd (x y : ℂ) (hx : x ∈ B) (hy : y ∈ B) : dist (ofComplex x) (ofComplex y) ≤ dist x y / m := by
    have ix := im x hx
    have iy := im y hy
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hm.trans ix), UpperHalfPlane.ofComplex_apply_of_im_pos (hm.trans iy)]
    refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _).trans (div_le_div_of_nonneg_left dist_nonneg hm ?_)
    exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul ix.le iy.le hm.le (hm.trans ix).le)
  have cT : ContinuousOn (T ∘ ofComplex) B := fun x hx => (hT.continuousAt.comp (co x (hm.trans (im x hx)))).continuousWithinAt
  -- one end off all walls
  have key (x : ℂ) (hx : x ∈ B) (y : ℂ) (hy : y ∈ B ∩ ⋂ n, {x | wallQ (p n) (q n) (τ n) x ≠ 0}) :
      dist ((T ∘ ofComplex) y) ((T ∘ ofComplex) x) ≤ C / m * dist y x := by
    let γ : ℝ → ℂ := fun t => x + t * (y - x)
    have hγ : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ B := by
      have := (convex_ball (z : ℂ) (z.im / 2)).add_smul_sub_mem hx hy.1 ht
      rwa [Complex.real_smul] at this
    have hK : (⋃ n, {t : ℝ | wallQ (p n) (q n) (τ n) (γ t) = 0}).Countable :=
      countable_iUnion fun n => (finite_on_line _ _ _ x (y - x) (by rw [add_sub_cancel]; exact mem_iInter.mp hy.2 n)).countable
    have r := dist_le_of_countable (f := T ∘ ofComplex ∘ γ) (cT.comp hγ.continuousOn hB) hK (C := C / m * dist y x) fun t ht hn => by
      have i := hm.trans (im _ (hB t ht))
      have e : ofComplex (γ t) = ⟨γ t, i⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos i
      obtain ⟨s, hs, b⟩ := h (ofComplex (γ t)) fun n hw => hn (mem_iUnion.mpr ⟨n, by rw [onWall_iff, e] at hw; exact hw⟩)
      refine ⟨_, ((co _ i).comp hγ.continuousAt).preimage_mem_nhds hs, fun v hv hv1 => (b _ hv).trans ?_⟩
      have l : dist (γ v) (γ t) = |v - t| * dist y x := by
        rw [Complex.dist_eq, Complex.dist_eq, show γ v - γ t = ((v - t : ℝ) : ℂ) * (y - x) by simp only [γ]; push_cast; ring, norm_mul,
          Complex.norm_real, Real.norm_eq_abs]
      calc (C : ℝ) * dist (ofComplex (γ v)) (ofComplex (γ t)) ≤ C * (dist (γ v) (γ t) / m) :=
            mul_le_mul_of_nonneg_left (hd _ _ (hB v hv1) (hB t ht)) C.2
        _ = C / m * dist y x * |v - t| := by rw [l]; ring
    simpa [γ] using r
  have dense : Dense (⋂ n, {x | wallQ (p n) (q n) (τ n) x ≠ 0}) :=
    dense_iInter_of_isOpen (fun n => isOpen_ne_fun (wallQ_continuous _ _ _) continuous_const) fun n => dense_off_wall (hpq n) _
  refine ⟨C / m, LipschitzOnWith.of_dist_le_mul fun y hy x hx => ?_⟩
  rw [NNReal.coe_div]
  refine ContinuousWithinAt.closure_le (dense.open_subset_closure_inter Metric.isOpen_ball hy) ?_ ?_ (key x hx)
  · exact ((cT y hy).mono inter_subset_left).dist continuousWithinAt_const
  · exact (continuous_const.mul (continuous_id.dist continuous_const)).continuousWithinAt

/-- **Walls are removable, in the plane.** This is the regularity clause of the chart criterion. -/
theorem locally_lipschitz_of_walls {ι : Type*} [Countable ι] (p q : ι → ℍ) (τ : ι → ℝ) (hpq : ∀ n, p n ≠ q n) {T : ℍ → ℍ} (hT : Continuous T) {C : ℝ≥0}
    (h : ∀ z, (∀ n, ¬ OnWall (p n) (q n) (τ n) z) → ∃ s ∈ 𝓝 z, ∀ u ∈ s, dist (T u) (T z) ≤ C * dist u z) (z : ℍ) :
    ∃ K, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith K (upperExpression T) s := by
  obtain ⟨K, hK⟩ := lipschitz_ball p q τ hpq hT h z
  have co : ContinuousAt ofComplex (z : ℂ) := ofComplex.continuousAt (ofComplex.map_target (mem_univ z))
  have cT : ContinuousAt (T ∘ ofComplex) (z : ℂ) := hT.continuousAt.comp co
  let M : ℝ≥0 := ⟨(T z).im * Real.exp 1, (mul_pos (T z).im_pos (Real.exp_pos 1)).le⟩
  refine ⟨M * 2 * K, Metric.ball (z : ℂ) (z.im / 2) ∩ (T ∘ ofComplex) ⁻¹' Metric.ball (T z) (1 / 2),
    inter_mem (Metric.ball_mem_nhds _ (half_pos z.im_pos))
      (cT.preimage_mem_nhds (by rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply]; exact Metric.ball_mem_nhds _ one_half_pos)), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  let a := T (ofComplex x)
  let b := T (ofComplex y)
  have ha : dist a (T z) < 1 / 2 := hx.2
  have hb : dist b (T z) < 1 / 2 := hy.2
  have d1 : dist a b ≤ 1 := by linarith [dist_triangle_right a b (T z)]
  have e1 : Real.exp (dist a b) - 1 ≤ 2 * dist a b := by
    have := Real.abs_exp_sub_one_le (x := dist a b) (by rwa [abs_of_nonneg dist_nonneg])
    rw [abs_of_nonneg (dist_nonneg (x := a) (y := b))] at this
    exact (le_abs_self _).trans this
  have i1 : b.im ≤ M := (UpperHalfPlane.im_le_im_mul_exp_dist b (T z)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (T z).im_pos.le)
  have k := hK.dist_le_mul x hx.1 y hy.1
  calc dist (a : ℂ) b ≤ b.im * (Real.exp (dist a b) - 1) := UpperHalfPlane.dist_coe_le a b
    _ ≤ M * (2 * dist a b) := mul_le_mul i1 e1 (by linarith [Real.add_one_le_exp (dist a b), dist_nonneg (x := a) (y := b)]) M.2
    _ ≤ M * (2 * (K * dist x y)) := by gcongr; exact k
    _ = ((M * 2 * K : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

/-! ## The lift of a map of surfaces -/

def right : ℍ := ⟨1 + Complex.I, by simp⟩
def left : ℍ := ⟨-1 + Complex.I, by simp⟩

theorem right_ne_left : right ≠ left := by
  intro h
  have := congrArg UpperHalfPlane.re h
  simp [right, left, UpperHalfPlane.re] at this
  norm_num at this

/-- The equidistant curve `re = σ im` of the imaginary axis is a wall. -/
theorem onWall_frame (v : ℍ) (σ : ℝ) (h : v.re = σ * v.im) : OnWall right left (-2 * σ) v := by
  have hv := v.im_pos.ne'
  rw [OnWall, UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist']
  have r1 : right.re = 1 := by simp [right, UpperHalfPlane.re]
  have r2 : right.im = 1 := by simp [right, UpperHalfPlane.im]
  have l1 : left.re = -1 := by simp [left, UpperHalfPlane.re]
  have l2 : left.im = 1 := by simp [left, UpperHalfPlane.im]
  rw [r1, r2, l1, l2, h]
  field_simp
  ring

/-- **The form for a sewn lift.** Finitely or countably many frames `A j` and slopes `σ j` give the curves `A j {re = σ j * im}` and all their deck
translates. If `T` has the bound `C` at each point whose projection is not on the image of a curve, then `T` has the regularity clause at every point.
For the twist: `A` is the bank motion after the frame of the axis, and `σ = sinh r` with `r = 0` (cuff) and `r = ± 9/16` (outer edge). -/
theorem locally_lipschitz_of_projected_walls (X : Surface) {J : Type*} [Countable J] (A : J → ℍ ≃ᵢ ℍ) (σ : J → ℝ) {T : ℍ → ℍ} (hT : Continuous T) {C : ℝ≥0}
    (h : ∀ z, (∀ j (v : ℍ), X.projection (A j v) = X.projection z → v.re ≠ σ j * v.im) → ∃ s ∈ 𝓝 z, ∀ u ∈ s, dist (T u) (T z) ≤ C * dist u z) (z : ℍ) :
    ∃ K, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith K (upperExpression T) s := by
  letI : Countable X.group := SpectralTrace.NativeFundamentalDomain.countable X.group X.disjoint
  refine locally_lipschitz_of_walls (ι := J × X.group) (fun n => (n.2 : ℍ ≃ᵢ ℍ) (A n.1 right)) (fun n => (n.2 : ℍ ≃ᵢ ℍ) (A n.1 left)) (fun n => -2 * σ n.1)
    (fun n e => right_ne_left ((A n.1).injective ((n.2 : ℍ ≃ᵢ ℍ).injective e))) hT (fun y hy => h y fun j v hv e => ?_) z
  obtain ⟨k, rfl⟩ := (projection_eq_iff_deck X (A j v) y).mp hv
  refine hy (j, k) ?_
  have := onWall_frame v (σ j) e
  rwa [OnWall, ← (A j).dist_eq, ← (A j).dist_eq v, ← (k : ℍ ≃ᵢ ℍ).dist_eq, ← (k : ℍ ≃ᵢ ℍ).dist_eq (A j v)] at this

end Bolza.PaperSkeleton.IntegratedChart.TwistWalls

#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistWalls.dist_le_of_countable
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistWalls.locally_lipschitz_of_walls
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistWalls.locally_lipschitz_of_projected_walls
