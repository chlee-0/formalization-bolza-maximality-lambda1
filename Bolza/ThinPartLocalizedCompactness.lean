/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartMollifierError
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartLocalizedCompactness
open Topology MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution Pointwise BoundedContinuousFunction
open ThinPartFermi ThinPartEuclideanSmoothing
local notation "M" => (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
local instance planeHaar : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
  ThinPartEuclideanSmoothing.planeHaar

/-- Literal zero extension of a bounded continuous function on a compact subset. -/
def extendZero (K : Set Plane) (f : K →ᵇ ℝ) : Plane → ℝ :=
  Function.extend (Subtype.val : K → Plane) f (fun _ => 0)

theorem extendZero_inside (K : Set Plane) (f : K →ᵇ ℝ) (x : K) :
    extendZero K f x = f x := Subtype.val_injective.extend_apply _ _ x

theorem extendZero_outside (K : Set Plane) (f : K →ᵇ ℝ) (x : Plane) (hx : x ∉ K) :
    extendZero K f x = 0 := by
  apply Function.extend_apply'
  rintro ⟨y,hy⟩
  exact hx (hy ▸ y.property)

theorem extendZero_measurable (K : Set Plane) (hK : IsCompact K) (f : K →ᵇ ℝ) :
    Measurable (extendZero K f) :=
  (MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet).measurable_extend
    f.continuous.measurable measurable_const

theorem extendZero_memLp (K : Set Plane) (hK : IsCompact K) (f : K →ᵇ ℝ) :
    MemLp (extendZero K f) 2 (volume : Measure Plane) := by
  apply (memLp_indicator_const (μ := (volume : Measure Plane)) 2 hK.isClosed.measurableSet.nullMeasurableSet ‖f‖
    (Or.inr hK.measure_lt_top.ne)).mono' (extendZero_measurable K hK f).aestronglyMeasurable
  filter_upwards with x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact (extendZero_inside K f ⟨x,hx⟩).symm ▸ f.norm_coe_le_norm ⟨x,hx⟩
  · rw [extendZero_outside K f x hx,indicator_of_notMem hx,norm_zero]

/-- Zero extension is an actual full-plane L2 class, not an abstract completion. -/
def extendL2 (K : Set Plane) (hK : IsCompact K) (f : K →ᵇ ℝ) : L2 :=
  (extendZero_memLp K hK f).toLp (extendZero K f)

theorem extendL2_ae (K : Set Plane) (hK : IsCompact K) (f : K →ᵇ ℝ) :
    extendL2 K hK f =ᵐ[volume] extendZero K f := MemLp.coeFn_toLp _

/-- Uniform distance controls the genuine L2 distance through the compact indicator mass. -/
theorem extendL2_dist (K : Set Plane) (hK : IsCompact K) (f g : K →ᵇ ℝ) :
    dist (extendL2 K hK f) (extendL2 K hK g) ≤
      dist f g * ‖(memLp_indicator_const (μ := (volume : Measure Plane)) 2 hK.isClosed.measurableSet.nullMeasurableSet
        (1 : ℝ) (Or.inr hK.measure_lt_top.ne)).toLp (K.indicator (fun _ => (1 : ℝ)))‖ := by
  let J : L2 := (memLp_indicator_const (μ := (volume : Measure Plane)) 2 hK.isClosed.measurableSet.nullMeasurableSet
    (1 : ℝ) (Or.inr hK.measure_lt_top.ne)).toLp (K.indicator (fun _ => (1 : ℝ)))
  rw [dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul (g := J)
  filter_upwards [Lp.coeFn_sub (extendL2 K hK f) (extendL2 K hK g),
    extendL2_ae K hK f,extendL2_ae K hK g,MemLp.coeFn_toLp
      (memLp_indicator_const (μ := (volume : Measure Plane)) 2 hK.isClosed.measurableSet.nullMeasurableSet
        (1 : ℝ) (Or.inr hK.measure_lt_top.ne))] with x hx hf hg hj
  rw [hx,Pi.sub_apply,hf,hg]
  change ‖extendZero K f x-extendZero K g x‖ ≤ dist f g*‖J x‖
  change J x = _ at hj
  rw [hj]
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK,norm_one,mul_one]
    have hf' := extendZero_inside K f ⟨x,hxK⟩
    have hg' := extendZero_inside K g ⟨x,hxK⟩
    rw [hf',hg',← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) (⟨x,hxK⟩ : K)
  · rw [extendZero_outside K f x hxK,extendZero_outside K g x hxK,
      indicator_of_notMem hxK,sub_self,norm_zero,mul_zero]

theorem extendL2_continuous (K : Set Plane) (hK : IsCompact K) :
    Continuous (extendL2 K hK) := by
  let J : L2 := (memLp_indicator_const (μ := (volume : Measure Plane)) 2 hK.isClosed.measurableSet.nullMeasurableSet
    (1 : ℝ) (Or.inr hK.measure_lt_top.ne)).toLp (K.indicator (fun _ => (1 : ℝ)))
  apply (LipschitzWith.of_dist_le_mul (K := ‖J‖₊) ?_).continuous
  intro f g
  simpa only [MeasureTheory.Lp.coe_nnNorm,J,mul_comm] using extendL2_dist K hK f g

/-- A common compact support, pointwise bound and Lipschitz constant give actual L2 compactness. -/
theorem supported_family_compact {ι : Type*} (F : ι → Plane → ℝ) (H : ι → L2)
    (hF : ∀ i, Continuous (F i)) (hae : ∀ i, H i =ᵐ[volume] F i)
    (K : Set Plane) (hK : IsCompact K) (hs : ∀ i, tsupport (F i) ⊆ K)
    (R : ℝ) (hR : 0 ≤ R) (hb : ∀ i x, ‖F i x‖ ≤ R)
    (L : ℝ≥0) (hL : ∀ i, LipschitzWith L (F i)) :
    ∃ S : Set L2, IsCompact S ∧ ∀ i, H i ∈ S := by
  letI := isCompact_iff_compactSpace.mp hK
  let Q : ι → (K →ᵇ ℝ) := fun i =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => F i x,(hF i).comp continuous_subtypeVal⟩
  let A : Set (K →ᵇ ℝ) := Set.range Q
  have hQA (q : K →ᵇ ℝ) (x : K) (hq : q ∈ A) : q x ∈ Icc (-R) R := by
    obtain ⟨i,rfl⟩ := hq
    have hi : |F i (x : Plane)| ≤ R := by simpa only [Real.norm_eq_abs] using hb i x
    change -R ≤ F i x ∧ F i x ≤ R
    exact abs_le.mp hi
  have hLip (q : A) : LipschitzWith L (fun x : K => q.val x) := by
    obtain ⟨i,hi⟩ := q.property
    have he : q.val = Q i := hi.symm
    rw [he]
    change LipschitzWith L (fun x : K => F i (x : Plane))
    simpa only [mul_one,Function.comp_def] using (hL i).comp (LipschitzWith.subtypeVal K)
  have heq : Equicontinuous (fun q : A => fun x : K => q.val x) :=
    (LipschitzWith.uniformEquicontinuous _ L hLip).equicontinuous
  have hc := BoundedContinuousFunction.arzela_ascoli (Icc (-R) R) isCompact_Icc A hQA heq
  refine ⟨extendL2 K hK '' closure A,hc.image (extendL2_continuous K hK),?_⟩
  intro i
  have he : extendL2 K hK (Q i) = H i := by
    apply Lp.ext
    filter_upwards [extendL2_ae K hK (Q i),hae i] with x hx hy
    rw [hx,hy]
    by_cases hxK : x ∈ K
    · exact extendZero_inside K (Q i) ⟨x,hxK⟩
    · rw [extendZero_outside K (Q i) x hxK]
      exact (image_eq_zero_of_notMem_tsupport (fun hx => hxK (hs i hx))).symm
  exact ⟨Q i,subset_closure ⟨i,rfl⟩,he⟩

/-- The two genuine coordinate derivatives bound the operator norm for the installed product norm. -/
theorem plane_opNorm_le (A : Plane →L[ℝ] ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h1 : ‖A (1,0)‖ ≤ B) (h2 : ‖A (0,1)‖ ≤ D) : ‖A‖ ≤ B+D := by
  apply A.opNorm_le_bound (add_nonneg hB hD)
  intro v
  have he : v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) := by ext <;> simp
  calc
    ‖A v‖ = ‖v.1 • A (1,0)+v.2 • A (0,1)‖ := by
      conv_lhs => rw [he,map_add,map_smul,map_smul]
    _ ≤ ‖v.1‖*‖A (1,0)‖+‖v.2‖*‖A (0,1)‖ := by
      simpa only [norm_smul] using norm_add_le (v.1 • A (1,0)) (v.2 • A (0,1))
    _ ≤ ‖v‖*B+‖v‖*D := add_le_add
      (mul_le_mul (norm_fst_le v) h1 (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le v) h2 (norm_nonneg _) (norm_nonneg _))
    _ = (B+D)*‖v‖ := by ring

/-- Genuine compact approximants with uniform metric error give compact closure in a complete space. -/
theorem compact_closure_of_approximants {E : Type*} [MetricSpace E] [CompleteSpace E]
    {ι : Type*} (F : ι → E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ S : Set E, IsCompact S ∧
      ∀ i, ∃ y ∈ S, dist (F i) y < ε) : IsCompact (closure (Set.range F)) := by
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨S,hS,hSF⟩ := h (ε/2) (by positivity)
  obtain ⟨t,ht,htS⟩ := Metric.totallyBounded_iff.mp hS.totallyBounded (ε/2) (by positivity)
  refine ⟨t,ht,?_⟩
  rintro x ⟨i,rfl⟩
  obtain ⟨y,hy,hiy⟩ := hSF i
  obtain ⟨q,hq,hyq⟩ := Set.mem_iUnion₂.mp (htS hy)
  apply Set.mem_iUnion₂.mpr ⟨q,hq,?_⟩
  have hh := dist_triangle (F i) y q
  change dist (F i) q < ε
  change dist y q < ε/2 at hyq
  linarith

open scoped UpperHalfPlane Manifold
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
variable (C : ThinPartAmbientL2.Cover Γ h) (z : ℍ) (a : Plane → ℝ)
variable (ha' : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
variable (hs : tsupport a ⊆ (localChart Γ h z).target)

include hs in
/-- Every fixed genuine mollifier maps each actual H1 bounded ball into an actual compact L2 set. -/
theorem localized_mollify_compact (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    letI := scalarNormedGroup C ha
    ∃ S : Set L2, IsCompact S ∧ ∀ u : ScalarH1 C ha, ‖u‖ ≤ R →
      mollify n (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u) ∈ S := by
  letI := scalarNormedGroup C ha
  let k := (ThinPartLocalRigidity.bump n).normed volume
  have hk : ContDiff ℝ 1 k := (ThinPartLocalRigidity.bump n).contDiff_normed
  have hkc : HasCompactSupport k := (ThinPartLocalRigidity.bump n).hasCompactSupport_normed
  obtain ⟨B,hB,hb⟩ := localized_convolution_bounded Γ h ha C z a ha' hc hs (1,0) k hk hkc
  obtain ⟨D,hD,hd⟩ := localized_convolution_bounded Γ h ha C z a ha' hc hs (0,1) k hk hkc
  let U := {u : ScalarH1 C ha // ‖u‖ ≤ R}
  let F : U → Plane → ℝ := fun u => ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u.val ⋆[M,volume] k
  let H : U → L2 := fun u => mollify n (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u.val)
  have hC (u : U) : ContDiff ℝ 1 (F u) := (mollify_contDiff n _).of_le (by norm_num)
  have hv (u : U) (x : Plane) : ‖F u x‖ ≤ B*R := by
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      ((hb u.val x).trans (mul_le_mul_of_nonneg_left u.property hB))
  have hder (u : U) (x : Plane) : ‖fderiv ℝ (F u) x‖ ≤ (B+D)*R := by
    have h1 : ‖fderiv ℝ (F u) x (1,0)‖ ≤ B*R :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans
        ((hb u.val x).trans (mul_le_mul_of_nonneg_left u.property hB))
    have h2 : ‖fderiv ℝ (F u) x (0,1)‖ ≤ D*R :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans
        ((hd u.val x).trans (mul_le_mul_of_nonneg_left u.property hD))
    have hh := plane_opNorm_le (fderiv ℝ (F u) x) (B*R) (D*R)
      (mul_nonneg hB hR) (mul_nonneg hD hR) h1 h2
    nlinarith
  let L : ℝ≥0 := ⟨(B+D)*R,mul_nonneg (add_nonneg hB hD) hR⟩
  have hLip (u : U) : LipschitzWith L (F u) :=
    lipschitzWith_of_nnNorm_fderiv_le ((hC u).differentiable one_ne_zero)
      (fun x => by exact_mod_cast hder u x)
  obtain ⟨S,hS,hSH⟩ := supported_family_compact F H (fun u => (hC u).continuous)
    (fun u => mollify_ae n _) (tsupport k+tsupport a) (hkc.isCompact.add hc)
    (fun u => localized_convolution_support Γ h ha C z a ha' hc u.val k hkc)
    (B*R) (mul_nonneg hB hR) hv L hLip
  exact ⟨S,hS,fun u hu => hSH ⟨u,hu⟩⟩

include hs in
/-- Uniform mollifier error and the actual compact smoothing sets prove localized Rellich. -/
theorem localized_ball_compact_closure (R : ℝ) (hR : 0 ≤ R) :
    letI := scalarNormedGroup C ha
    IsCompact (closure (Set.range (fun u : {u : ScalarH1 C ha // ‖u‖ ≤ R} =>
      ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u.val))) := by
  letI := scalarNormedGroup C ha
  apply compact_closure_of_approximants
  intro ε hε
  let δ := ε/(2*(R+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hid : δ*(R+1) = ε/2 := by dsimp [δ]; field_simp
  have hsmall : δ*R < ε := by nlinarith
  obtain ⟨N,hN⟩ := ThinPartMollifierError.localized_mollify_uniform Γ h ha C z a ha' hc hs δ hδ
  obtain ⟨S,hS,hSN⟩ := localized_mollify_compact Γ h ha C z a ha' hc hs N R hR
  refine ⟨S,hS,?_⟩
  intro u
  refine ⟨mollify N (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u.val),
    hSN u.val u.property,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact ((hN N le_rfl u.val).trans (mul_le_mul_of_nonneg_left u.property hδ.le)).trans_lt hsmall

/-- Actual cyclic nonzero data belong to one of the constructed compact smoothing sets. -/
theorem genuine_cyclic_compact_smoothing :
    let Γ := periodGroup 1
    let h := ThinPartAmbientCharts.cyclic_localDisjoint 1
    let ha := ThinPartAmbientCharts.cyclic_analytic 1
    let C := ThinPartAmbientL2.canonicalCover Γ h
    ∃ (z : ℍ) (a : Plane → ℝ) (ha' : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
      (hs : tsupport a ⊆ (localChart Γ h z).target) (u : ScalarH1 C ha) (n : ℕ)
      (S : Set L2), IsCompact S ∧
      mollify n (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u) ∈ S ∧
      mollify n (ThinPartEuclideanH1.localizedValue Γ h ha C z a ha' hc u) ≠ 0 := by
  obtain ⟨z,a,ha',hc,hs,u,n,hn⟩ := genuine_cyclic_mollification
  let Γ := periodGroup 1
  let h := ThinPartAmbientCharts.cyclic_localDisjoint 1
  let ha := ThinPartAmbientCharts.cyclic_analytic 1
  let C := ThinPartAmbientL2.canonicalCover Γ h
  letI := scalarNormedGroup C ha
  obtain ⟨S,hS,hSu⟩ := localized_mollify_compact Γ h ha C z a ha' hc hs n ‖u‖ (norm_nonneg _)
  exact ⟨z,a,ha',hc,hs,u,n,S,hS,hSu u le_rfl,hn⟩

end Bolza.ThinPartLocalizedCompactness
