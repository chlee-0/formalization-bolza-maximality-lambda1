/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientWeakGraph
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientLocalTests
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
include h

/-- The actual locally Euclidean orbit quotient is T1. -/
theorem ambient_t1 : T1Space (Ambient Γ) := by
  letI := chartedSpace Γ h
  exact ChartedSpace.t1Space Plane (Ambient Γ)

/-- Native isometries upgrade the closed orbit fibers to Hausdorff separation. -/
theorem ambient_t2 : T2Space (Ambient Γ) := by
  letI := ambient_t1 Γ h
  refine ⟨fun q u hqu => ?_⟩
  have hq : ambientProjection Γ q.out = q := Quotient.out_eq _
  have hu : ambientProjection Γ u.out = u := Quotient.out_eq _
  have ho : IsOpen (ambientProjection Γ ⁻¹' ({u}ᶜ)) :=
    isOpen_compl_singleton.preimage (ambientProjection_continuous Γ)
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp ho q.out (by simpa [hq] using hqu)
  refine ⟨ambientProjection Γ '' Metric.ball q.out (e/2),
    ambientProjection Γ '' Metric.ball u.out (e/2),
    ambientProjection_open Γ _ Metric.isOpen_ball,
    ambientProjection_open Γ _ Metric.isOpen_ball,
    ⟨q.out, Metric.mem_ball_self (by linarith), hq⟩,
    ⟨u.out, Metric.mem_ball_self (by linarith), hu⟩, ?_⟩
  apply Set.disjoint_left.mpr
  rintro v ⟨a, ha, hav⟩ ⟨b, hb, hbv⟩
  obtain ⟨g, hg⟩ := (ambientProjection_eq_iff Γ b a).mp (hbv.trans hav.symm)
  have hd : dist q.out ((g : ℍ ≃ᵢ ℍ) u.out) < e := by
    calc
      dist q.out ((g : ℍ ≃ᵢ ℍ) u.out) ≤
          dist q.out a + dist a ((g : ℍ ≃ᵢ ℍ) u.out) := dist_triangle _ _ _
      _ = dist q.out a + dist b u.out := by rw [← hg, (g : ℍ ≃ᵢ ℍ).dist_eq]
      _ < e := by
        have ha' : dist q.out a < e/2 := by simpa [dist_comm] using ha
        have hb' : dist b u.out < e/2 := hb
        linarith
  have hn := hball (show (g : ℍ ≃ᵢ ℍ) u.out ∈ Metric.ball q.out e from by
    simpa only [Metric.mem_ball, dist_comm] using hd)
  have hp := projection_invariant Γ g u.out
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff] at hn
  exact hn (hp.trans hu)

/-- The actual quotient has the local compactness needed by compact test arguments. -/
theorem ambient_locallyCompact : LocallyCompactSpace (Ambient Γ) := by
  letI := chartedSpace Γ h
  exact ChartedSpace.locallyCompactSpace Plane (Ambient Γ)

/-- Sigma compactness is derived from the original quotient topology. -/
theorem ambient_sigmaCompact : SigmaCompactSpace (Ambient Γ) := by
  letI := ambient_locallyCompact Γ h
  letI := ThinPartAmbientVolume.second_countable Γ
  infer_instance

/-- Any prescribed tangent value admits an actual compact smooth section, supported
inside any given neighborhood. The Borel coordinate selection is not differentiated. -/
theorem exists_compact_smooth (ha : AnalyticAction Γ) (q : Ambient Γ) (v : Plane)
    (U : Set (Ambient Γ)) (hU : U ∈ nhds q) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ∃ X : Ambient Γ → Plane,
      ContMDiff P (P).tangent ∞ (fun x => (⟨x,X x⟩ : TangentBundle P (Ambient Γ))) ∧
      HasCompactSupport X ∧ tsupport X ⊆ U ∧ X q = v := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI := ambient_t2 Γ h
  obtain ⟨s, hs, hreg⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) P Plane
    (show TangentSpace P q from v)
  obtain ⟨t, hts, ht, hqt⟩ := mem_nhds_iff.mp (inter_mem hs hU)
  obtain ⟨f, _, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := P) q).mem_iff.mp
    (ht.mem_nhds hqt)
  let X : Ambient Γ → Plane := fun x => f x • FiberBundle.extend Plane (show TangentSpace P q from v) x
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · exact f.contMDiff.contMDiffOn.smul_section_of_tsupport ht hf
      (hreg.mono (fun x hx => (hts hx).1))
  · exact f.hasCompactSupport.smul_right
  · apply (closure_mono (show Function.support X ⊆ Function.support f from ?_)).trans
      (hf.trans (fun x hx => (hts hx).2))
    intro x hx
    by_contra hn
    apply hx
    change f x • _ = 0
    rw [show f x = 0 from not_ne_iff.mp hn, zero_smul]
  · change f q • FiberBundle.extend Plane (show TangentSpace P q from v) q = v
    rw [f.eq_one, one_smul, FiberBundle.extend_apply_self]

/-- The compact C1 test class attains every actual tangent vector locally. -/
theorem exists_test_value (ha : AnalyticAction Γ) (q : Ambient Γ) (v : Plane)
    (U : Set (Ambient Γ)) (hU : U ∈ nhds q) :
    ∃ X : ThinPartAmbientWeakTests.TestField Γ h ha,
      tsupport X.field ⊆ U ∧ X.field q = v := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  obtain ⟨X, hX, hc, hs, hv⟩ := exists_compact_smooth Γ h ha q v U hU
  exact ⟨⟨X, hX.of_le (by simp), hc⟩, hs, hv⟩

/-- Genuine compact tests are closed under multiplication by a smooth scalar. -/
def scalarTest (ha : AnalyticAction Γ) (X : ThinPartAmbientWeakTests.TestField Γ h ha)
    (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha;
      ContMDiff P (𝓘(ℝ,ℝ)) ∞ g) : ThinPartAmbientWeakTests.TestField Γ h ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  refine ⟨fun q => g q • X.field q, hg.of_le (by simp) |>.smul_section X.regular, ?_⟩
  change HasCompactSupport (g • X.field)
  exact X.compact.smul_left

omit h in
/-- Positive Gram determinant makes two tangent tests separate every vector in dimension two. -/
theorem orthogonal_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2) (x y v : E)
    (hd : 0 < inner ℝ x x * inner ℝ y y - (inner ℝ x y)^2)
    (hx : inner ℝ v x = 0) (hy : inner ℝ v y = 0) : v = 0 := by
  have hi : LinearIndependent ℝ ![x,y] := by
    apply linearIndependent_fin2.mpr
    constructor
    · intro hz
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hz
      rw [hz] at hd
      simp at hd
    · intro a he
      change a • y = x at he
      rw [← he] at hd
      simp only [real_inner_smul_left,real_inner_smul_right] at hd
      nlinarith
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by simpa [hdim])
  have hb : ∀ i, inner ℝ v (b i) = 0 := by
    intro i
    change inner ℝ v (basisOfLinearIndependentOfCardEqFinrank hi _ i) = 0
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
    fin_cases i <;> assumption
  have hz : inner ℝ v v = 0 := by
    calc
      inner ℝ v v = inner ℝ v (∑ i, b.repr v i • b i) := by rw [b.sum_repr]
      _ = 0 := by
        rw [inner_sum]
        apply Finset.sum_eq_zero
        intro i hi
        rw [real_inner_smul_right,hb,mul_zero]
  exact (inner_self_eq_zero).mp hz

/-- The genuine installed two-test Gram determinant. -/
def gram (ha : AnalyticAction Γ) (X Y : ThinPartAmbientWeakTests.TestField Γ h ha)
    (q : Ambient Γ) : ℝ :=
  ThinPartAmbientMetric.metricMap Γ h ha q (X.field q) (X.field q) *
    ThinPartAmbientMetric.metricMap Γ h ha q (Y.field q) (Y.field q) -
    (ThinPartAmbientMetric.metricMap Γ h ha q (X.field q) (Y.field q))^2

theorem gram_continuous (ha : AnalyticAction Γ) (X Y : ThinPartAmbientWeakTests.TestField Γ h ha) :
    Continuous (gram Γ h ha X Y) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI := ThinPartAmbientMetric.analytic_bundle Γ h ha
  have hX := X.regular.continuous
  have hY := Y.regular.continuous
  have hc := ((hX.inner_bundle hX).mul (hY.inner_bundle hY)).sub ((hX.inner_bundle hY).pow 2)
  apply hc.congr
  intro q
  simp only [gram, ThinPartAmbientMetric.installed_inner, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]

/-- Countably many pairs of actual compact C1 tests span every tangent fiber. -/
theorem countable_test_cover (ha : AnalyticAction Γ) :
    ∃ S : Set (ThinPartAmbientWeakTests.TestField Γ h ha × ThinPartAmbientWeakTests.TestField Γ h ha),
      S.Countable ∧ ∀ q : Ambient Γ, ∃ p ∈ S, 0 < gram Γ h ha p.1 p.2 q := by
  letI := ThinPartAmbientVolume.second_countable Γ
  let C := ThinPartAmbientL2.canonicalCover Γ h
  let U := fun p : ThinPartAmbientWeakTests.TestField Γ h ha × ThinPartAmbientWeakTests.TestField Γ h ha =>
    {q | 0 < gram Γ h ha p.1 p.2 q}
  have hc : ∀ q : Ambient Γ, ∃ p, q ∈ U p := by
    intro q
    obtain ⟨X, _, hX⟩ := exists_test_value Γ h ha q (C.field ha (fun _ => (1,0)) q) univ (by simp)
    obtain ⟨Y, _, hY⟩ := exists_test_value Γ h ha q (C.field ha (fun _ => (0,1)) q) univ (by simp)
    refine ⟨(X,Y), ?_⟩
    change 0 < gram Γ h ha X Y q
    unfold gram
    rw [hX,hY,C.field_metric,C.field_metric,C.field_metric]
    norm_num
  obtain ⟨S, hS, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun p => isOpen_lt continuous_const (gram_continuous Γ h ha p.1 p.2))
  refine ⟨S, hS, ?_⟩
  intro q
  have hq : q ∈ ⋃ p, U p := mem_iUnion.mpr (hc q)
  rw [← hcover] at hq
  obtain ⟨p,hp⟩ := mem_iUnion.mp hq
  obtain ⟨hpS,hpq⟩ := mem_iUnion.mp hp
  exact ⟨p,hpS,hpq⟩

variable {Γ h} (C : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)

/-- The scalar manifold fundamental lemma separates the pairing with any genuine compact test. -/
theorem test_pairing_zero (s : ThinPartAmbientWeakGraph.State Γ h)
    (H : ∀ X : ThinPartAmbientWeakTests.TestField Γ h ha,
      (∫ q, ThinPartAmbientMetric.metricMap Γ h ha q
        (ThinPartAmbientWeakGraph.gradientField C ha s q) (X.field q)
        ∂ThinPartAmbientVolume.metricVolume Γ h) = 0)
    (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      ThinPartAmbientMetric.metricMap Γ h ha q
        (ThinPartAmbientWeakGraph.gradientField C ha s q) (X.field q) = 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI := ambient_t2 Γ h
  letI := ambient_sigmaCompact Γ h
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hi := ThinPartAmbientWeakGraph.pairing_integrable C ha s X
  simp only [ThinPartAmbientMetric.installed_inner] at hi
  apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero P hi.locallyIntegrable
  intro g hg hc
  have hh := H (scalarTest Γ h ha X g hg)
  convert hh using 1
  apply integral_congr_ae
  filter_upwards [] with q
  change g q • ThinPartAmbientMetric.metricMap Γ h ha q
    (ThinPartAmbientWeakGraph.gradientField C ha s q) (X.field q) =
    ThinPartAmbientMetric.metricMap Γ h ha q
      (ThinPartAmbientWeakGraph.gradientField C ha s q) (g q • X.field q)
  simp [map_smul]

/-- Actual compact tangent tests separate every represented L2 gradient, almost everywhere. -/
theorem gradient_ae_zero (s : ThinPartAmbientWeakGraph.State Γ h)
    (H : ∀ X : ThinPartAmbientWeakTests.TestField Γ h ha,
      (∫ q, ThinPartAmbientMetric.metricMap Γ h ha q
        (ThinPartAmbientWeakGraph.gradientField C ha s q) (X.field q)
        ∂ThinPartAmbientVolume.metricVolume Γ h) = 0) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      ThinPartAmbientWeakGraph.gradientField C ha s q = 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  obtain ⟨S,hS,hcover⟩ := countable_test_cover Γ h ha
  have hh : ∀ p ∈ S, ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      ThinPartAmbientMetric.metricMap Γ h ha q (ThinPartAmbientWeakGraph.gradientField C ha s q) (p.1.field q) = 0 ∧
      ThinPartAmbientMetric.metricMap Γ h ha q (ThinPartAmbientWeakGraph.gradientField C ha s q) (p.2.field q) = 0 := by
    intro p hp
    exact (test_pairing_zero C ha s H p.1).and (test_pairing_zero C ha s H p.2)
  have hz := (ae_ball_iff hS).mpr hh
  filter_upwards [hz] with q hq
  obtain ⟨p,hp,hd⟩ := hcover q
  have hpair := hq p hp
  apply orthogonal_pair (E := TangentSpace P q) (by change Module.finrank ℝ (ℝ × ℝ) = 2; simp [Module.finrank_prod])
    (p.1.field q) (p.2.field q) (ThinPartAmbientWeakGraph.gradientField C ha s q)
  · simpa only [gram, ThinPartAmbientMetric.installed_inner] using hd
  · simpa only [ThinPartAmbientMetric.installed_inner] using hpair.1
  · simpa only [ThinPartAmbientMetric.installed_inner] using hpair.2

/-- Zero scalar value forces the actual ambient weak gradient to vanish. -/
theorem gradient_unique_zero (s : ThinPartAmbientWeakGraph.State Γ h)
    (hs : s ∈ ThinPartAmbientWeakGraph.weakGraph C ha) (hu : s 0 = 0) : s = 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have H : ∀ X : ThinPartAmbientWeakTests.TestField Γ h ha,
      (∫ q, ThinPartAmbientMetric.metricMap Γ h ha q
        (ThinPartAmbientWeakGraph.gradientField C ha s q) (X.field q)
        ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 := by
    intro X
    have hw := (ThinPartAmbientWeakGraph.weakGraph_iff_manifold C ha s).mp hs X
    have hz : (∫ q, s 0 q*ThinPartAmbientDivergence.divergence Γ h X.field q
        ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 (ThinPartAmbientVolume.metricVolume Γ h)] with q hq
      simp only [hu, hq, zero_mul, Pi.zero_apply]
    rw [hz] at hw
    simpa only [ThinPartAmbientMetric.installed_inner] using neg_eq_zero.mp hw.symm
  have hz := gradient_ae_zero C ha s H
  have he := (ThinPartAmbientWeakGraph.gradient_energy C ha s).2
  have hz' : (∫ q, @norm (TangentSpace P q) _
      (ThinPartAmbientWeakGraph.gradientField C ha s q)^2
      ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with q hq
    simp only [hq, norm_zero, zero_pow (by decide : 2 ≠ 0), Pi.zero_apply]
  rw [hz'] at he
  have hr : s 1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖s 2‖, norm_nonneg (s 1)])
  have ha' : s 2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖s 1‖, norm_nonneg (s 2)])
  rw [← ThinPartAmbientWeakGraph.state_eta Γ h s, hu, hr, ha']
  apply (WithLp.equiv 2 _).injective
  funext i
  fin_cases i <;> rfl

/-- The actual ambient weak graph is single valued over scalar L2. -/
theorem value_injective : Function.Injective (ThinPartAmbientWeakGraph.valueMap C ha) := by
  intro s t hst
  have hz : ((s-t : ThinPartAmbientWeakGraph.weakGraph C ha) : ThinPartAmbientWeakGraph.State Γ h) = 0 :=
    gradient_unique_zero C ha _ (s-t).property (by
      change (s : ThinPartAmbientWeakGraph.State Γ h) 0 - (t : ThinPartAmbientWeakGraph.State Γ h) 0 = 0
      exact sub_eq_zero.mpr hst)
  exact sub_eq_zero.mp (Subtype.ext hz)

end Bolza.ThinPartAmbientLocalTests
