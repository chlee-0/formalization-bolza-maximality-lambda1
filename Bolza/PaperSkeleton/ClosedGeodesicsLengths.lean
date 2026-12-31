/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsAxis
public import Bolza.PaperSkeleton.ClosedGeodesicsFinite
public import Bolza.PaperSkeleton.ClosedGeodesicsStraight
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ClosedGeodesicsLengths

open Model Geodesics ClosedGeodesics ClosedGeodesicsLoops ClosedGeodesicsAxis
open ClosedGeodesicsStraight ClosedGeodesicsFinite
open ThinPartFermi ThinPartEmbeddedCollar Topology Set Filter Metric
open scoped UpperHalfPlane ENNReal

private theorem periodicExtension_continuous (X : Surface) (c : SimpleGeodesic X) :
    Continuous c.periodicExtension := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply (@EMetric.continuousAt_iff' (α := X.carrier) (β := ℝ)
    (intrinsicPseudoMetric X) inferInstance c.periodicExtension s).mpr
  intro ε hε
  obtain ⟨r, hr, hd⟩ := c.locallyGeodesic s
  have hc : Continuous (fun t : ℝ => ENNReal.ofReal (c.length * |t - s|)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul ((continuous_id.sub continuous_const).abs))
  have hlim : ENNReal.ofReal (c.length * |s - s|) < ε := by simpa using hε
  have he := hc.continuousAt.eventually (Iio_mem_nhds hlim)
  have hb : ∀ᶠ t : ℝ in 𝓝 s, |t - s| < r := by
    filter_upwards [Metric.ball_mem_nhds s hr] with t ht
    simpa only [Metric.mem_ball, Real.dist_eq] using ht
  filter_upwards [he, hb] with t ht htr
  change ENNReal.ofReal (c.length * |t - s|) < ε at ht
  exact (hd t s htr (by simpa using hr)).trans_lt ht

private theorem lift_locally_straight (X : Surface) (c : SimpleGeodesic X)
    (G : C(ℝ, ℍ)) (hG : X.projection ∘ G = c.periodicExtension) (s : ℝ) :
    ∃ r > 0, ∀ t ∈ ball s r, ∀ u ∈ ball s r, dist (G t) (G u) = c.length * |t - u| := by
  letI := intrinsicPseudoMetric X
  obtain ⟨R, hR, hlocal⟩ := projection_local_distance X (G s)
  obtain ⟨r, hr, hc⟩ := c.locallyGeodesic s
  have hn := G.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (G s) hR)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min r δ, lt_min hr hδ, fun t ht u hu => ?_⟩
  have ht' := lt_min_iff.mp (mem_ball.mp ht)
  have hu' := lt_min_iff.mp (mem_ball.mp hu)
  let d := @edist X.carrier (intrinsicPseudoMetric X).toEDist
  have he : ENNReal.ofReal (dist (G t) (G u)) = ENNReal.ofReal (c.length * |t - u|) := calc
    _ = edist (G t) (G u) := (edist_dist _ _).symm
    _ = d (X.projection (G t)) (X.projection (G u)) :=
      (hlocal (G t) (hball ht'.2) (G u) (hball hu'.2)).symm
    _ = d (c.periodicExtension t) (c.periodicExtension u) :=
      congrArg₂ d (congrFun hG t) (congrFun hG u)
    _ = _ := hc t u (by simpa only [Real.dist_eq] using ht'.1)
      (by simpa only [Real.dist_eq] using hu'.1)
  simpa only [ENNReal.toReal_ofReal dist_nonneg,
    ENNReal.toReal_ofReal (mul_nonneg c.positive.le (abs_nonneg _))] using
      congrArg ENNReal.toReal he

private theorem lift_one_period (X : Surface) (c : SimpleGeodesic X)
    (G : C(ℝ, ℍ)) (hG : X.projection ∘ G = c.periodicExtension) :
    ∃ g : X.group, ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t) := by
  have hp (t : ℝ) := congrFun hG t
  have hclosed : c.periodicExtension 1 = c.periodicExtension 0 := by
    simpa only [zero_add] using c.periodic 0
  have he : X.projection (G 0) = X.projection (G 1) :=
    (hp 0).trans (hclosed.symm.trans (hp 1).symm)
  have he' : ambientProjection X.group (G 0) = ambientProjection X.group (G 1) := by
    apply X.quotient.injective
    simpa only [X.projection_eq] using he
  obtain ⟨g, hg⟩ := (ambientProjection_eq_iff X.group _ _).mp he'
  have hshift : (fun t : ℝ => G (t + 1)) = fun t => (g : ℍ ≃ᵢ ℍ) (G t) := by
    refine (projection_covering X).eq_of_comp_eq
      (G.continuous.comp (continuous_id.add continuous_const))
      ((g : ℍ ≃ᵢ ℍ).continuous.comp G.continuous) ?_ 0 ?_
    · funext t
      exact (hp (t + 1)).trans ((c.periodic t).trans
        ((hp t).symm.trans (projection_invariant X g (G t)).symm))
    · simpa only [zero_add] using hg.symm
  exact ⟨g, congrFun hshift⟩

private theorem lengths_eq_of_parallel (g : ℍ ≃ᵢ ℍ) (F A : ℝ → ℍ) (a b : ℝ)
    (hF : ∀ t : ℝ, F (t + 1) = g (F t)) (hA : ∀ t : ℝ, A (t + 1) = g (A t))
    (hFa : ∀ n : ℕ, dist (F 0) (F n) = a * n)
    (hAb : ∀ n : ℕ, dist (A 0) (A n) = b * n) : a = b := by
  let D := dist (F 0) (A 0)
  have hD (n : ℕ) : dist (F n) (A n) = D := by
    induction n with
    | zero => simp only [Nat.cast_zero, D]
    | succ n ih => rw [Nat.cast_succ, hF, hA, g.dist_eq, ih]
  have hdiff (n : ℕ) : |a - b| * n ≤ 2 * D := by
    have hforward := dist_triangle (F 0) (A 0) (F n)
    have hforward' := dist_triangle (A 0) (A n) (F n)
    have hback := dist_triangle (A 0) (F 0) (A n)
    have hback' := dist_triangle (F 0) (F n) (A n)
    rw [hFa] at hforward hback'
    rw [hAb] at hforward' hback
    rw [dist_comm (A n), hD] at hforward'
    rw [hD] at hback'
    rw [dist_comm (A 0) (F 0)] at hback
    change _ ≤ D + _ at hforward hback
    rcases le_total b a with hab | hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hab), sub_mul]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_mul, sub_mul]
      linarith
  by_contra hn
  have hp : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * D / |a - b|)
  have hlt := (div_lt_iff₀ hp).mp hn
  rw [mul_comm (n : ℝ) |a - b|] at hlt
  exact (not_lt_of_ge (hdiff n)) hlt

/-- Every input in the existing simple-geodesic type has an actual deck class
whose minimum displacement equals the input's intrinsic length. -/
theorem simpleGeodesic_length_eq_translation (X : Surface) (c : SimpleGeodesic X) :
    ∃ g : X.group, g ≠ 1 ∧ Represents X g c.path ∧ c.length = translationLength X g := by
  let F : C(ℝ, X.carrier) := ⟨c.periodicExtension, periodicExtension_continuous X c⟩
  obtain ⟨z, hz⟩ := projection_surjective X (F 0)
  obtain ⟨G, ⟨_, hG⟩, _⟩ := (projection_covering X).existsUnique_continuousMap_lifts F 0 z hz
  obtain ⟨g, hg⟩ := lift_one_period X c G hG
  obtain ⟨e, he⟩ := straight_line c.length c.positive G (lift_locally_straight X c G hG)
  have hGn (n : ℕ) : dist (G 0) (G n) = c.length * n := by
    rw [he, he, e.dist_eq, axis_distance, zero_sub, abs_mul, abs_of_pos c.positive,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  have hne : g ≠ 1 := by
    intro h1
    have hclose : G 1 = G 0 := by
      simpa only [h1, zero_add, OneMemClass.coe_one, IsometryEquiv.coe_one, id_eq] using hg 0
    have hlen := hGn 1
    rw [Nat.cast_one, hclose, dist_self, mul_one] at hlen
    exact c.positive.ne' hlen.symm
  obtain ⟨a⟩ := axisData_nonempty X g hne
  have hAn (n : ℕ) : dist (axisLift a 0) (axisLift a n) = translationLength X g * n := by
    rw [axisLift_dist, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  refine ⟨g, hne, ?_, lengths_eq_of_parallel (g : ℍ ≃ᵢ ℍ) G (axisLift a)
    c.length (translationLength X g) hg (axisLift_add_one a) hGn hAn⟩
  refine ⟨⟨fun t => G (t : ℝ), G.continuous.comp continuous_subtypeVal⟩, ?_, ?_⟩
  · exact funext (fun t => (congrFun hG (t : ℝ)).trans (c.agrees t))
  · change G 1 = (g : ℍ ≃ᵢ ℍ) (G 0)
    simpa only [zero_add] using hg 0

/-- A nonempty set of simple closed geodesics on the fixed surface attains its
minimum intrinsic length. The finite object is the set of length values. -/
theorem exists_min_length_simpleGeodesic (X : Surface) (S : Set (SimpleGeodesic X))
    (hS : S.Nonempty) : ∃ c ∈ S, ∀ q ∈ S, c.length ≤ q.length := by
  obtain ⟨c₀, hc₀⟩ := hS
  let B := {k : ConjClasses X.group | ∃ g : X.group,
    ConjClasses.mk g = k ∧ translationLength X g ≤ c₀.length}
  let f : ConjClasses X.group → ℝ := fun k =>
    translationLength X (Classical.choose (ConjClasses.exists_rep k))
  have hf (g : X.group) : f (ConjClasses.mk g) = translationLength X g := by
    apply translationLength_eq_of_isConj X
    exact ConjClasses.mk_eq_mk_iff_isConj.mp
      (Classical.choose_spec (ConjClasses.exists_rep (ConjClasses.mk g)))
  let T := {r : ℝ | ∃ c ∈ S, c.length ≤ c₀.length ∧ c.length = r}
  have hT : T.Finite := ((finite_bounded_conjugacy_classes X c₀.length).image f).subset (by
    rintro r ⟨c, _, hcle, rfl⟩
    obtain ⟨g, _, _, hg⟩ := simpleGeodesic_length_eq_translation X c
    have hmk : ConjClasses.mk g ∈ B := ⟨g, rfl, hg.symm.trans_le hcle⟩
    exact ⟨ConjClasses.mk g, hmk, (hf g).trans hg.symm⟩)
  obtain ⟨r, hr, hmin⟩ := T.exists_min_image id hT ⟨c₀.length, c₀, hc₀, le_rfl, rfl⟩
  obtain ⟨c, hc, hcle, hcr⟩ := hr
  refine ⟨c, hc, fun q hq => ?_⟩
  by_cases hle : q.length ≤ c₀.length
  · exact hcr.trans_le (hmin q.length ⟨q, hq, hle, rfl⟩)
  · exact hcle.trans (le_of_not_ge hle)

end Bolza.PaperSkeleton.ClosedGeodesicsLengths
