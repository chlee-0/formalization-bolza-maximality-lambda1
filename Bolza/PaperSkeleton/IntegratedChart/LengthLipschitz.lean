/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthEnergy
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.ClosedCoverLipschitz
import Bolza.PaperSkeleton.IntegratedChart.CalibrationSum
import Bolza.PaperSkeleton.ThetaChart.ProjectiveDeckCovariance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FunProp

/-! The Lipschitz bound of the length map `nativeMap`, and one statement with all its conclusions. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Real unitInterval HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon HyperbolicPolygons.Area
open HyperbolicPants.Gluing SurfaceTheta.DoubleTrial.KleinDensity WPNativeBeltramiDifferential MeasureTheory
open scoped UpperHalfPlane Topology ENNReal NNReal

/-! ## The Lipschitz bound -/

theorem lip_of_contDiffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K : Set E}
    (hK : IsCompact K) (hc : Convex ℝ K) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) : ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  have c : ContinuousOn (fderiv ℝ f) K := fun x hx => ((hf x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn c
  refine ⟨|C|, abs_nonneg _, fun x hx y hy => ?_⟩
  exact hc.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hf z hz).differentiableAt one_ne_zero) (fun z hz => (hC z hz).trans (le_abs_self C)) hy hx

def l1 (u : ℝ × ℝ) : ℝ := |u.1| + |u.2|

theorem l1_nonneg (u : ℝ × ℝ) : 0 ≤ l1 u := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem abs_cross (u z : ℝ × ℝ) : |cross u z| ≤ l1 u * ‖z‖ ∧ |cross z u| ≤ l1 u * ‖z‖ := by
  have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
  have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
  have a1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg u.1); have a2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg u.2)
  have key : |cross u z| ≤ l1 u * ‖z‖ := by
    calc |cross u z| ≤ |u.1 * z.2| + |u.2 * z.1| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_mul, l1]; linarith
  refine ⟨key, ?_⟩
  rw [show cross z u = -cross u z by unfold cross; ring, abs_neg]; exact key

theorem cross_sub (u z w : ℝ × ℝ) : cross u (z - w) = cross u z - cross u w ∧ cross (z - w) u = cross z u - cross w u := by
  constructor <;> simp only [cross, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem sq_convex : Convex ℝ closedSq := (convex_Icc 0 1).prod (convex_Icc 0 1)

namespace HalfLengths
variable (H H' : HalfLengths)

/-- The chart of a trapezoid has a Lipschitz inverse on the closed square. -/
theorem trap_inv (i : Fin 3) : ∃ C, 0 ≤ C ∧ ∀ x ∈ closedSq, ∀ y ∈ closedSq, ‖x - y‖ ≤ C * ‖H.Z (some i) x - H.Z (some i) y‖ := by
  have g := H.g_pos i
  have k := H.frame.k_pos; have kh := H.frame.k_lt
  have hh := k.trans kh
  -- the smallest speed of the first coordinate
  have cc : Continuous (H.c i) := by
    have : ∀ x : ℝ × ℝ, (cosh (H.a i * (1 - x.1)) + cosh (H.a i * x.1)) ^ 2 ≠ 0 := fun x => (pow_pos (H.den_pos i x.1) 2).ne'
    unfold c; fun_prop (disch := assumption)
  obtain ⟨x0, hx0, hm⟩ := sq_compact.exists_isMinOn ⟨((0 : ℝ), (0 : ℝ)), by simp⟩ cc.continuousOn
  set m := H.c i x0 with hm0
  have m0 : 0 < m := H.c_pos i hx0.2.1 hx0.2.2
  have speed {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) {r t : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (rt : r ≤ t) :
      m * (t - r) ≤ H.frame.α i r v - H.frame.α i t v := by
    have dd (r : ℝ) : HasDerivAt (fun r => H.frame.α i r v + m * r) (-H.c i (r, v) + m) r := by
      have a := ((H.p_hasDerivAt i r).const_mul ((1 - v) * H.frame.h)).add (((hasDerivAt_id r).const_sub 1).const_mul (v * H.frame.k))
      refine (a.add ((hasDerivAt_id r).const_mul m)).congr_deriv ?_
      simp only [c]; ring
    have an : AntitoneOn (fun r => H.frame.α i r v + m * r) (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun r _ => (dd r).continuousAt.continuousWithinAt) (fun r _ => (dd r).differentiableAt.differentiableWithinAt) fun r hr => ?_
      rw [(dd r).deriv]
      have : m ≤ H.c i (r, v) := hm (show ((r, v) : ℝ × ℝ) ∈ closedSq from ⟨interior_subset hr, hv⟩)
      linarith
    have := an hr ht rt
    simp only at this; linarith
  have speed' {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) {r t : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      m * |r - t| ≤ |H.frame.α i r v - H.frame.α i t v| := by
    rcases le_total r t with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact (speed hv hr ht h).trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]; exact (speed hv ht hr h).trans (le_abs_self _)
  set A := l1 (H.n (i + 1)) / H.g i with hA
  set B := l1 (H.n i) / H.g i with hB
  have A0 : 0 ≤ A := div_nonneg (l1_nonneg _) g.le
  have B0 : 0 ≤ B := div_nonneg (l1_nonneg _) g.le
  set V := (A + B) / (H.frame.h - H.frame.k) with hV
  have hk : 0 < H.frame.h - H.frame.k := sub_pos.mpr kh
  have V0 : 0 ≤ V := div_nonneg (add_nonneg A0 B0) hk.le
  refine ⟨V + (A + H.frame.h * V) / m, add_nonneg V0 (div_nonneg (add_nonneg A0 (mul_nonneg hh.le V0)) m0.le), fun x hx y hy => ?_⟩
  set δ := ‖H.Z (some i) x - H.Z (some i) y‖ with hδ
  have z1 (x : ℝ × ℝ) : cross (H.Z (some i) x) (H.n (i + 1)) = H.frame.α i x.1 x.2 * H.g i := by
    rw [← H.cross_next]; change cross (_ • H.n i + _ • H.n (i + 1)) _ = _
    simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have z2 (x : ℝ × ℝ) : cross (H.n i) (H.Z (some i) x) = H.frame.β i x.1 x.2 * H.g i := by
    rw [← H.cross_next]; change cross _ (_ • H.n i + _ • H.n (i + 1)) = _
    simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have da : |H.frame.α i x.1 x.2 - H.frame.α i y.1 y.2| ≤ A * δ := by
    have := (abs_cross (H.n (i + 1)) (H.Z (some i) x - H.Z (some i) y)).2
    rw [(cross_sub _ _ _).2, z1, z1, ← sub_mul, abs_mul, abs_of_pos g] at this
    rw [hA, div_mul_eq_mul_div, le_div_iff₀ g]; exact this
  have db : |H.frame.β i x.1 x.2 - H.frame.β i y.1 y.2| ≤ B * δ := by
    have := (abs_cross (H.n i) (H.Z (some i) x - H.Z (some i) y)).1
    rw [(cross_sub _ _ _).1, z2, z2, ← sub_mul, abs_mul, abs_of_pos g] at this
    rw [hB, div_mul_eq_mul_div, le_div_iff₀ g]; exact this
  have dv : |x.2 - y.2| ≤ V * δ := by
    have s := H.frame.ab_sum i x.1 x.2; have s' := H.frame.ab_sum i y.1 y.2
    have e : (x.2 - y.2) * (H.frame.h - H.frame.k) = -((H.frame.α i x.1 x.2 - H.frame.α i y.1 y.2) + (H.frame.β i x.1 x.2 - H.frame.β i y.1 y.2)) := by
      linear_combination s - s'
    have := congrArg abs e
    rw [abs_mul, abs_of_pos hk, abs_neg] at this
    rw [hV, div_mul_eq_mul_div, le_div_iff₀ hk, this]
    exact (abs_add_le _ _).trans (by linarith)
  have dr : |x.1 - y.1| ≤ (A + H.frame.h * V) / m * δ := by
    have e : H.frame.α i y.1 x.2 - H.frame.α i y.1 y.2 = (x.2 - y.2) * (H.frame.k * (1 - y.1) - H.frame.h * H.p i y.1) := by
      change (1 - x.2) * H.frame.h * H.p i y.1 + _ - ((1 - y.2) * H.frame.h * H.p i y.1 + _) = _; ring
    have b1 : |H.frame.k * (1 - y.1) - H.frame.h * H.p i y.1| ≤ H.frame.h := by
      have p0 : 0 < H.p i y.1 := H.frame.p_pos i y.1; have p1 : H.p i y.1 < 1 := H.frame.p_lt i y.1
      have y0 := hy.1.1; have y1 := hy.1.2
      have := mul_nonneg k.le (sub_nonneg.mpr y1); have := mul_nonneg k.le y0
      have := mul_pos hh p0; have := mul_lt_mul_of_pos_left p1 hh
      rw [abs_le]; constructor <;> linarith
    have b2 : |H.frame.α i y.1 x.2 - H.frame.α i y.1 y.2| ≤ H.frame.h * (V * δ) := by
      rw [e, abs_mul, mul_comm]; exact mul_le_mul b1 dv (abs_nonneg _) hh.le
    have b3 := speed' hx.2 hx.1 hy.1
    have b4 : H.frame.α i x.1 x.2 - H.frame.α i y.1 x.2 = (H.frame.α i x.1 x.2 - H.frame.α i y.1 y.2) - (H.frame.α i y.1 x.2 - H.frame.α i y.1 y.2) := by ring
    rw [b4] at b3
    have b5 := b3.trans (abs_sub _ _)
    rw [div_mul_eq_mul_div, le_div_iff₀ m0]; linarith
  have δ0 : 0 ≤ δ := norm_nonneg _
  have e1 : 0 ≤ (A + H.frame.h * V) / m * δ := (abs_nonneg _).trans dr
  have e2 : 0 ≤ V * δ := (abs_nonneg _).trans dv
  rw [add_mul]
  exact max_le (dr.trans (by linarith)) (dv.trans (by linarith))

/-- The two charts of one piece differ by a Lipschitz map. -/
theorem piece_lip (s : Option (Fin 3)) : ∃ C, 0 ≤ C ∧ ∀ x ∈ closedSq, ∀ y ∈ closedSq, ‖H'.Z s x - H'.Z s y‖ ≤ C * ‖H.Z s x - H.Z s y‖ := by
  rcases s with _ | i
  · set G := H.g 0 + H.g 1 + H.g 2 with hG
    have G0 : 0 < G := add_pos (add_pos (H.g_pos 0) (H.g_pos 1)) (H.g_pos 2)
    have k := H.frame.k_pos; have k' := H'.frame.k_pos
    have kG := mul_pos k G0
    let N := l1 (H.n 0) + l1 (H.n 1) + l1 (H.n 2)
    have N0 : 0 ≤ N := add_nonneg (add_nonneg (l1_nonneg _) (l1_nonneg _)) (l1_nonneg _)
    refine ⟨H'.frame.k * (N / (H.frame.k * G)) * (‖H'.n 0‖ + ‖H'.n 1‖ + ‖H'.n 2‖), by positivity, fun x _ y _ => ?_⟩
    set z := H.Z none x - H.Z none y with hz
    set e0 := y.1 - x.1 with he0
    set e1 := x.1 * (1 - x.2) - y.1 * (1 - y.2) with he1
    set e2 := x.1 * x.2 - y.1 * y.2 with he2
    have se : e0 + e1 + e2 = 0 := by rw [he0, he1, he2]; ring
    have form (K : HalfLengths) : K.Z none x - K.Z none y = K.frame.k • (e0 • K.n 0 + e1 • K.n 1 + e2 • K.n 2) := by
      change (K.frame.k * (1 - x.1)) • K.n 0 + (K.frame.k * (x.1 * (1 - x.2))) • K.n 1 + (K.frame.k * (x.1 * x.2)) • K.n 2 -
        ((K.frame.k * (1 - y.1)) • K.n 0 + (K.frame.k * (y.1 * (1 - y.2))) • K.n 1 + (K.frame.k * (y.1 * y.2)) • K.n 2) = _
      rw [he0, he1, he2]; module
    have g0 : cross (H.n 0) (H.n 1) = H.g 0 := H.cross_next 0
    have g1 : cross (H.n 1) (H.n 2) = H.g 1 := H.cross_next 1
    have g2 : cross (H.n 2) (H.n 0) = H.g 2 := H.cross_next 2
    have zf := hz.trans (form H)
    have b (u v : ℝ × ℝ) (hu : l1 u + l1 v ≤ N) (t : ℝ) (h : cross u z + cross z v = -(H.frame.k * G * t)) : |t| ≤ N / (H.frame.k * G) * ‖z‖ := by
      have a1 := (abs_cross u z).1; have a2 := (abs_cross v z).2
      have := (abs_add_le (cross u z) (cross z v))
      rw [h, abs_neg, abs_mul, abs_of_pos kG] at this
      have q := mul_le_mul_of_nonneg_right hu (norm_nonneg z)
      rw [div_mul_eq_mul_div, le_div_iff₀ kG]; linarith
    have l0 := l1_nonneg (H.n 0); have l1' := l1_nonneg (H.n 1); have l2 := l1_nonneg (H.n 2)
    have t2 : |e2| ≤ N / (H.frame.k * G) * ‖z‖ := by
      refine b (H.n 0) (H.n 1) (by simp only [N]; linarith) e2 ?_
      rw [zf, hG, ← g0, ← g1, ← g2, show e0 = -e1 - e2 by linarith]
      simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have t0 : |e0| ≤ N / (H.frame.k * G) * ‖z‖ := by
      refine b (H.n 1) (H.n 2) (by simp only [N]; linarith) e0 ?_
      rw [zf, hG, ← g0, ← g1, ← g2, show e1 = -e0 - e2 by linarith]
      simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have t1 : |e1| ≤ N / (H.frame.k * G) * ‖z‖ := by
      refine b (H.n 2) (H.n 0) (by simp only [N]; linarith) e1 ?_
      rw [zf, hG, ← g0, ← g1, ← g2, show e0 = -e1 - e2 by linarith]
      simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [form H', norm_smul, Real.norm_eq_abs, abs_of_pos k']
    set Q := N / (H.frame.k * G) * ‖z‖ with hQ
    have n3 : ‖e0 • H'.n 0 + e1 • H'.n 1 + e2 • H'.n 2‖ ≤ Q * (‖H'.n 0‖ + ‖H'.n 1‖ + ‖H'.n 2‖) := by
      refine (norm_add₃_le).trans ?_
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_right t0 (norm_nonneg (H'.n 0)); have := mul_le_mul_of_nonneg_right t1 (norm_nonneg (H'.n 1)); have := mul_le_mul_of_nonneg_right t2 (norm_nonneg (H'.n 2))
      linarith
    refine (mul_le_mul_of_nonneg_left n3 k'.le).trans (le_of_eq ?_)
    rw [hQ]; ring
  · obtain ⟨C, C0, hC⟩ := H.trap_inv i
    obtain ⟨C', C0', hC'⟩ := lip_of_contDiffAt sq_compact sq_convex fun x _ => (H'.Z_contDiff (some i)).contDiffAt (x := x)
    exact ⟨C' * C, mul_nonneg C0' C0, fun x hx y hy => (hC' x hx y hy).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC x hx y hy) C0')⟩

end HalfLengths

namespace HalfLengths
variable (H H' : HalfLengths)

theorem hexagon_convex : Convex ℝ H.frame.hexagon := by
  rw [H.hexagon_eq]
  intro z hz w hw a b ha hb ab i
  have e1 : dot (H.n i) (a • z + b • w) = a * dot (H.n i) z + b * dot (H.n i) w := by rw [dot_add_right, dot_smul_right, dot_smul_right]
  have e2 : cross (H.n i) (a • z + b • w) + cross (a • z + b • w) (H.n (i + 1)) =
      a * (cross (H.n i) z + cross z (H.n (i + 1))) + b * (cross (H.n i) w + cross w (H.n (i + 1))) := by
    simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have p1 := mul_le_mul_of_nonneg_left (hz i).1 ha; have p2 := mul_le_mul_of_nonneg_left (hw i).1 hb
  have q1 := mul_le_mul_of_nonneg_left (hz i).2 ha; have q2 := mul_le_mul_of_nonneg_left (hw i).2 hb
  have s (t : ℝ) : a * t + b * t = t := by rw [← add_mul, ab, one_mul]
  exact ⟨by rw [e1, ← s H.τ]; linarith, by rw [e2, ← s (1 / H.τ * H.g i)]; linarith⟩

open Classical in
/-- The length map in Klein coordinates, extended by zero. -/
def F (p : ℝ × ℝ) : ℝ × ℝ := if h : p ∈ H.frame.hexagon then H.frame.lengthMap H'.frame ⟨p, h⟩ else 0

theorem F_Z (s : Option (Fin 3)) {x : ℝ × ℝ} (hx : x ∈ closedSq) : F H H' (H.Z s x) = H'.Z s x := by
  rw [F, dif_pos (H.Z_mem s hx), ← H'.map_param s ⟨x, hx⟩, ← H.frame.lengthMap_apply H'.frame]
  congr 2; exact Subtype.ext (H.map_param s ⟨x, hx⟩).symm

theorem F_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ H.frame.hexagon, ∀ q ∈ H.frame.hexagon, ‖F H H' p - F H H' q‖ ≤ C * ‖p - q‖ := by
  choose C C0 hC using piece_lip H H'
  let K : ℝ≥0 := ⟨∑ s, C s, Finset.sum_nonneg fun s _ => C0 s⟩
  have le (s) : C s ≤ K := Finset.single_le_sum (f := C) (fun s _ => C0 s) (Finset.mem_univ s)
  have cl (s) : IsClosed (H.Z s '' closedSq) := (sq_compact.image (H.Z_contDiff s).continuous).isClosed
  have cv : Convex ℝ (⋃ s, H.Z s '' closedSq) := by rw [← hexagon_iUnion]; exact H.hexagon_convex
  have key (s) (x) (hx : x ∈ closedSq) (y) (hy : y ∈ closedSq) : ‖F H H' (H.Z s x) - F H H' (H.Z s y)‖ ≤ K * ‖H.Z s x - H.Z s y‖ := by
    rw [F_Z H H' s hx, F_Z H H' s hy]
    exact (hC s x hx y hy).trans (mul_le_mul_of_nonneg_right (le s) (norm_nonneg _))
  have l1 (s) : LipschitzOnWith K (fun p => (F H H' p).1) (H.Z s '' closedSq) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm, dist_eq_norm]; exact (norm_fst_le (F H H' (H.Z s x) - F H H' (H.Z s y))).trans (key s x hx y hy)
  have l2 (s) : LipschitzOnWith K (fun p => (F H H' p).2) (H.Z s '' closedSq) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm, dist_eq_norm]; exact (norm_snd_le (F H H' (H.Z s x) - F H H' (H.Z s y))).trans (key s x hx y hy)
  have g1 := SurfaceTheta.DoubleTrial.NextStep.ClosedCoverLipschitz.finite_cover _ cl cv l1
  have g2 := SurfaceTheta.DoubleTrial.NextStep.ClosedCoverLipschitz.finite_cover _ cl cv l2
  rw [← hexagon_iUnion] at g1 g2
  refine ⟨K, K.2, fun p hp q hq => ?_⟩
  have a := g1.dist_le_mul p hp q hq; have b := g2.dist_le_mul p hp q hq
  rw [dist_eq_norm, dist_eq_norm] at a b
  exact max_le a b

theorem project_nativeMap (z : Piece H.native) : project (H.nativeMap H' z).1 = F H H' (project z.1) := by
  obtain ⟨x, rfl⟩ := H.pointOf_surjective z
  rw [nativeMap_apply, project_pointOf, project_pointOf, F, dif_pos (show H.frame.map x ∈ H.frame.hexagon from ⟨x, rfl⟩), ← H.frame.lengthMap_apply H'.frame]
  rfl

/-- The Klein projection in real coordinates. -/
def proj (q : ℝ × ℝ) : ℝ × ℝ := (2 * q.1 / (q.1 ^ 2 + q.2 ^ 2 + 1), (q.1 ^ 2 + q.2 ^ 2 - 1) / (q.1 ^ 2 + q.2 ^ 2 + 1))

theorem project_eq (z : ℍ) : project z = proj (z.re, z.im) := by
  have := z.im_ne_zero
  have : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
  simp only [project, coord, proj]; refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp

theorem proj_contDiff : ContDiff ℝ 1 proj := by
  have : ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 + 1 ≠ 0 := fun q => by positivity
  unfold proj; fun_prop (disch := assumption)

/-- **The length map is Lipschitz** for the distances of the upper half-plane. -/
theorem nativeMap_lipschitz : ∃ C : ℝ≥0, LipschitzWith C (H.nativeMap H') := by
  obtain ⟨C1, C10, h1⟩ := F_lip H H'
  have cd (K : HalfLengths) (p) (hp : p ∈ K.frame.hexagon) : ContDiffAt ℝ 1 coordinates p := by
    have a1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => 1 - p.2) p := by fun_prop
    have a2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => 1 - p.1 * p.1 - p.2 * p.2) p := by fun_prop
    have n := (denominator_pos p (K.d_pos hp)).ne'
    exact (contDiffAt_fst.div a1 n).prodMk ((a2.sqrt (K.d_pos hp).ne').div a1 n)
  obtain ⟨C2, C20, h2⟩ := lip_of_contDiffAt H'.hexagon_compact H'.hexagon_convex (cd H')
  have im_eq (z : ℍ) : (coordinates (project z)).2 = z.im := by
    have := lift_im (project z) (project_d_pos z); rw [lift_project] at this; exact this.symm
  have re_eq (z : ℍ) : (coordinates (project z)).1 = z.re := by
    have := lift_re (project z) (project_d_pos z); rw [lift_project] at this; exact this.symm
  -- the lowest height on the target
  obtain ⟨p0, hp0, hm⟩ := H'.hexagon_compact.exists_isMinOn ⟨_, H'.Z_mem none (x := (0, 0)) (by simp)⟩
    (f := fun p => (coordinates p).2) fun p hp => (continuous_snd.continuousAt.comp (cd H' p hp).continuousAt).continuousWithinAt
  set m := (coordinates p0).2 with hm0
  have m0 : 0 < m := (lift p0 (H'.d_pos hp0)).im_pos
  -- the bounded set of the real coordinates on the source
  obtain ⟨R, hR⟩ := H.hexagon_compact.exists_bound_of_continuousOn fun p hp => (cd H p hp).continuousAt.continuousWithinAt
  obtain ⟨C3, C30, h3⟩ := lip_of_contDiffAt (isCompact_closedBall (0 : ℝ × ℝ) R) (convex_closedBall _ _) fun x _ => proj_contDiff.contDiffAt (x := x)
  haveI : CompactSpace H.frame.hexagon := isCompact_iff_compactSpace.mp H.hexagon_compact
  haveI : CompactSpace (Piece H.native) := H.klein.symm.compactSpace
  have hD (z w : Piece H.native) : dist z w ≤ Metric.diam (Set.univ : Set (Piece H.native)) :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  set D := Metric.diam (Set.univ : Set (Piece H.native))
  have D0 : 0 ≤ D := Metric.diam_nonneg
  let T : ℝ := ‖toC‖
  have T0 : 0 ≤ T := norm_nonneg _
  have R0 : 0 ≤ R := (norm_nonneg _).trans (hR _ (H.Z_mem none (x := (0, 0)) (by simp)))
  have c0 : 0 ≤ T * (C2 * (C1 * (C3 * (R * exp D)))) / m := by positivity
  refine ⟨⟨_, c0⟩, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  change dist (H.nativeMap H' z) (H.nativeMap H' w) ≤ T * (C2 * (C1 * (C3 * (R * exp D)))) / m * dist z w
  have mz := (H.mem_region z.1).mp z.2; have mw := (H.mem_region w.1).mp w.2
  have mz' := (H'.mem_region _).mp (H.nativeMap H' z).2; have mw' := (H'.mem_region _).mp (H.nativeMap H' w).2
  have ball (z : Piece H.native) : ((z.1.re, z.1.im) : ℝ × ℝ) ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
    rw [mem_closedBall_zero_iff, ← re_eq, ← im_eq]; exact hR _ ((H.mem_region z.1).mp z.2)
  have s1 : ‖((z.1.re, z.1.im) : ℝ × ℝ) - (w.1.re, w.1.im)‖ ≤ R * exp D * dist z w := by
    have a : ‖((z.1.re, z.1.im) : ℝ × ℝ) - (w.1.re, w.1.im)‖ ≤ dist (z.1 : ℂ) w.1 := by
      rw [Complex.dist_eq]; exact max_le (Complex.abs_re_le_norm ((z.1 : ℂ) - w.1)) (Complex.abs_im_le_norm ((z.1 : ℂ) - w.1))
    have b := UpperHalfPlane.dist_coe_le z.1 w.1
    have c : exp (dist z.1 w.1) - 1 ≤ dist z.1 w.1 * exp D := by
      have e1 := add_one_le_exp (-dist z.1 w.1)
      have e2 := mul_le_mul_of_nonneg_right e1 (exp_pos (dist z.1 w.1)).le
      rw [← exp_add, neg_add_cancel, exp_zero] at e2
      have e3 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hD z w)) (dist_nonneg (x := z.1) (y := w.1))
      rw [Subtype.dist_eq] at e3; linarith
    have i : w.1.im ≤ R := (le_abs_self _).trans ((norm_snd_le ((w.1.re, w.1.im) : ℝ × ℝ)).trans (mem_closedBall_zero_iff.mp (ball w)))
    have e : 0 ≤ dist z.1 w.1 * exp D := mul_nonneg dist_nonneg (exp_pos _).le
    calc _ ≤ w.1.im * (exp (dist z.1 w.1) - 1) := a.trans b
      _ ≤ w.1.im * (dist z.1 w.1 * exp D) := mul_le_mul_of_nonneg_left c w.1.im_pos.le
      _ ≤ R * (dist z.1 w.1 * exp D) := mul_le_mul_of_nonneg_right i e
      _ = R * exp D * dist z w := by rw [Subtype.dist_eq]; ring
  have s2 : ‖project z.1 - project w.1‖ ≤ C3 * (R * exp D * dist z w) := by
    rw [project_eq, project_eq]; exact (h3 _ (ball z) _ (ball w)).trans (mul_le_mul_of_nonneg_left s1 C30)
  have s3 := (h1 _ mz _ mw).trans (mul_le_mul_of_nonneg_left s2 C10)
  rw [← project_nativeMap, ← project_nativeMap] at s3
  have s4 := (h2 _ mz' _ mw').trans (mul_le_mul_of_nonneg_left s3 C20)
  have s5 : dist ((H.nativeMap H' z).1 : ℂ) (H.nativeMap H' w).1 ≤ T * (C2 * (C1 * (C3 * (R * exp D * dist z w)))) := by
    rw [coe_eq (H.nativeMap H' z).1, coe_eq (H.nativeMap H' w).1, dist_eq_norm, ← map_sub]
    exact (toC.le_opNorm _).trans (mul_le_mul_of_nonneg_left s4 T0)
  have iz : m ≤ (H.nativeMap H' z).1.im := by rw [← im_eq]; exact hm mz'
  have iw : m ≤ (H.nativeMap H' w).1.im := by rw [← im_eq]; exact hm mw'
  have sm : m ≤ √((H.nativeMap H' z).1.im * (H.nativeMap H' w).1.im) := le_sqrt_of_sq_le (by rw [pow_two]; exact mul_le_mul iz iw m0.le (m0.le.trans iz))
  rw [Subtype.dist_eq]
  refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _).trans ?_
  refine (div_le_div₀ ((dist_nonneg).trans s5) s5 m0 sm).trans (le_of_eq ?_)
  ring

/-- **All conclusions for one map.** `nativeMap` is Lipschitz, and one `k < 1` bounds the coefficient of each map of the plane that is equal to
`nativeMap` on the closed hexagon; its determinant is positive almost everywhere and its energy is the sum over the four squares. -/
theorem nativeMap_quasiconformal : (∃ C : ℝ≥0, LipschitzWith C (H.nativeMap H')) ∧ ∃ k : ℝ, 0 < k ∧ k < 1 ∧
    ∀ W : ℂ → ℂ, (∀ z : Piece H.native, W (z.1 : ℂ) = ((H.nativeMap H' z).1 : ℂ)) →
      (∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict (HyperbolicPolygons.Area.region H.native), DifferentiableAt ℝ W z ∧ 0 < realDet (fderiv ℝ W z) ∧
        ‖antiPart (fderiv ℝ W z) / linearPart (fderiv ℝ W z)‖ ≤ k) ∧
      IntegrableOn (fun z : ℍ => distortion (fderiv ℝ W z)) (HyperbolicPolygons.Area.region H.native) ∧
      ∫ z : ℍ in HyperbolicPolygons.Area.region H.native, distortion (fderiv ℝ W z) = 1 / 4 * ∑ s, ∫ x in openSq, ω s x * (num H H' s x - 2 * H.J s x) := by
  obtain ⟨k, k0, k1, h⟩ := exists_coeff_bound (H := H) (H' := H')
  exact ⟨H.nativeMap_lipschitz H', k, k0, k1, fun W hW => ⟨h W hW, energy hW⟩⟩

/-- A map of the plane with the values of `nativeMap` exists. -/
theorem exists_extension : ∃ W : ℂ → ℂ, ∀ z : Piece H.native, W (z.1 : ℂ) = ((H.nativeMap H' z).1 : ℂ) := by
  have inj : Function.Injective fun z : Piece H.native => (z.1 : ℂ) := fun _ _ h => Subtype.ext (UpperHalfPlane.ext h)
  exact ⟨Function.extend (fun z : Piece H.native => (z.1 : ℂ)) (fun z => ((H.nativeMap H' z).1 : ℂ)) 0, fun z => inj.extend_apply _ _ z⟩

open WPNativeQuadraticPullback ThetaChart.ProjectiveDeckCovariance in
/-- The same conclusions for a homeomorphism `U` of the upper half-plane that is equal to `nativeMap` on the closed hexagon, with the coefficient
and the distortion of main. -/
theorem lift_quasiconformal : ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ U : ℍ ≃ₜ ℍ, (∀ z : Piece H.native, U z.1 = (H.nativeMap H' z).1) →
    (∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict (HyperbolicPolygons.Area.region H.native), DifferentiableAt ℝ (upperExpression U) z ∧
      0 < realDet (fderiv ℝ (upperExpression U) z) ∧ ‖coeff U z‖ ≤ k) ∧
    IntegrableOn (CalibrationSum.distortion (coeff U)) (HyperbolicPolygons.Area.region H.native) ∧
    ∫ z : ℍ in HyperbolicPolygons.Area.region H.native, CalibrationSum.distortion (coeff U) z = 1 / 4 * ∑ s, ∫ x in openSq, ω s x * (num H H' s x - 2 * H.J s x) := by
  obtain ⟨k, k0, k1, h⟩ := (H.nativeMap_quasiconformal H').2
  refine ⟨k, k0, k1, fun U hU => ?_⟩
  have c (z : ℍ) : coeff U z = antiPart (fderiv ℝ (upperExpression U) z) / linearPart (fderiv ℝ (upperExpression U) z) := if_pos z.im_pos
  have e : CalibrationSum.distortion (coeff U) = fun z : ℍ => distortion (fderiv ℝ (upperExpression U) z) := by
    funext z; rw [CalibrationSum.distortion, c, distortion]
  rw [e]
  simp only [c]
  exact h (upperExpression U) fun z => by rw [upperExpression_apply, hU]

end HalfLengths

end Bolza.PaperSkeleton.IntegratedChart.LengthMap

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.trap_inv
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.piece_lip
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.F_lip
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.nativeMap_lipschitz
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.nativeMap_quasiconformal
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.exists_extension
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.lift_quasiconformal
