/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartNativeMinimum

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartProjectiveThin
open Topology Set MeasureTheory Bundle
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold Bundle
open ThinPartFermi ThinPartFermiQuotient ThinPartEmbeddedCollar ThinPartAmbientCharts
open ThinPartUniformizingAction ThinPartIsometryAnalytic ThinPartHyperbolicNormalForm
open ThinPartAxisSeparation ThinPartMinimizingAxis
local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)

/-- Compact free native geometry identifies a trace-two lift as +I, even with both central signs allowed. -/
theorem trace_two_identity (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (a : SL(2,ℝ)) (ha : nativeSL2 a∈Γ) (ht : trace a=2) : a=1 := by
  have hn : nativeSL2 a=1 := by
    by_contra hn
    have hh := ThinPartCoherentLift.compact_trace Γ h a ha hn
    rw [ht] at hh
    norm_num at hh
  rcases (ThinPartSurfaceLift.kernel_iff a).mp hn with hp | hp
  · exact hp
  · rw [hp] at ht
    norm_num [trace] at ht

/-- Every actual matrix representative has the absolute trace margin, including ±I. -/
theorem trace_ge (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (a : SL(2,ℝ)) (ha : nativeSL2 a∈Γ) : 2 ≤ |trace a| := by
  by_cases hn : nativeSL2 a=1
  · rcases (ThinPartSurfaceLift.kernel_iff a).mp hn with hp | hp <;> rw [hp] <;> norm_num [trace]
  · exact (ThinPartCoherentLift.compact_trace Γ h a ha hn).le

/-- The two native trace products stay in the native group without coherent matrix choices. -/
theorem trace_products_native (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (ell : ℝ)
    (hp : nativeSL2 (periodMatrix ell)∈Γ) (a : SL(2,ℝ)) (ha : nativeSL2 a∈Γ) :
    nativeSL2 (periodCommutator ell a)∈Γ ∧ nativeSL2 (periodPair ell a)∈Γ := by
  constructor
  · simpa only [periodCommutator,map_mul,map_inv] using
      Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hp ha) (Γ.inv_mem hp)) (Γ.inv_mem ha)
  · simpa only [periodPair,map_mul,map_inv] using
      Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hp ha) hp) (Γ.inv_mem ha)

/-- Disjoint actual axes and native compact trace gaps exclude both boundary products. -/
theorem strict_noninterlacing_native (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (ell : ℝ) (hell : 0<ell)
    (hp : nativeSL2 (periodMatrix ell)∈Γ) (g : SL(2,ℝ)) (hg : nativeSL2 g∈Γ)
    (hd : Disjoint (nativeSL2 g '' nativeAxis) nativeAxis) :
    g 0 1*g 1 0 < -1 ∨ 0 < g 0 1*g 1 0 := by
  obtain ⟨hP,hQ⟩ := trace_products_native Γ ell hp g hg
  have hbad (he : nativeSL2 g UpperHalfPlane.I ∈ nativeAxis) : False :=
    Set.disjoint_left.mp hd ⟨UpperHalfPlane.I,by simp [nativeAxis],rfl⟩ he
  have hn0 : g 0 1*g 1 0 ≠ 0 := by
    intro hm
    have he : trace (periodCommutator ell g) = 2 := by rw [commutator_trace,hm]; ring
    exact hbad (axis_origin_of_entries g (Or.inl
      (commutator_identity_entries ell hell g (trace_two_identity Γ h _ hP he))))
  have hn1 : g 0 1*g 1 0 ≠ -1 := by
    intro hm
    have had : g 0 0*g 1 1 = 0 := by linarith [determinant g]
    have he : trace (periodPair ell g) = 2 := by rw [pair_trace,had]; ring
    exact hbad (axis_origin_of_entries g (Or.inr
      (pair_identity_entries ell hell g (trace_two_identity Γ h _ hQ he))))
  rcases noninterlacing_product g hd with hm | hm
  · exact Or.inl (by rcases lt_or_eq_of_le hm with hh | hh; exact hh; exact False.elim (hn1 hh))
  · exact Or.inr (by rcases lt_or_eq_of_le hm with hh | hh; exact hh; exact False.elim (hn0 hh.symm))


/-- The classical open collar separation uses only actual elementwise matrix representatives. -/
theorem separated_of_core (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ, ∃ a : SL(2,ℝ), nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (ell W : ℝ) [NeZero ell] (hell : 0<ell) (hW : 0<W)
    (hΓ : periodGroup ell ≤ Γ) (hc : Function.Injective (coreCircle ell Γ hΓ))
    (hcollar : Real.sinh (ell/2)*Real.sinh W<1) : Separated ell Γ W := by
  have hp : nativeSL2 (periodMatrix ell)∈Γ := by
    rw [periodMatrix_native]
    apply hΓ
    exact (periodGroup_iff ell _).mpr ⟨1,by simp⟩
  intro f hf hne
  obtain ⟨g,hg⟩ := rep ⟨f,hf⟩
  change nativeSL2 g=f at hg
  have hm : nativeSL2 g∈Γ := by rw [hg]; exact hf
  have hd := noncyclic_axes_disjoint ell Γ hΓ h hc f hf hne
  rw [← hg] at hd
  have hn := strict_noninterlacing_native Γ h ell hell hp g hm hd
  obtain ⟨hP,hQ⟩ := trace_products_native Γ ell hp g hm
  have ha : 0<Real.sinh (ell/2) := by
    simpa only [Real.sinh_zero] using Real.sinh_lt_sinh.mpr (half_pos hell)
  have hmargin : 1 ≤ (Real.sinh (ell/2))^2*(g 0 1*g 1 0) ∨
      1 ≤ (Real.sinh (ell/2))^2*(-1-g 0 1*g 1 0) := by
    apply trace_margin _ _ (sq_pos_of_pos ha) hn
    · simpa only [commutator_trace] using trace_ge Γ h _ hP
    · have hh := trace_ge Γ h _ hQ
      rw [pair_trace] at hh
      have had : g 0 0*g 1 1=g 0 1*g 1 0+1 := by linarith [determinant g]
      simpa only [had,add_comm (g 0 1*g 1 0) 1] using hh
  simpa only [hg] using no_overlap_of_margin ell W hell hW hcollar g hmargin

/-- Elementwise matrix representability is preserved by an actual matrix coordinate change. -/
theorem conjugated_representatives (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (rep : ∀ g : Γ, ∃ a : SL(2,ℝ), nativeSL2 a=(g : ℍ ≃ᵢ ℍ)) (p : SL(2,ℝ)) :
    ∀ g : ThinPartConjugatedAction.conjugated Γ (nativeSL2 p),
      ∃ a : SL(2,ℝ), nativeSL2 a=(g : ℍ ≃ᵢ ℍ) := by
  rintro ⟨g,⟨k,hk,hkg⟩⟩
  change (nativeSL2 p)⁻¹*k*((nativeSL2 p)⁻¹)⁻¹=g at hkg
  obtain ⟨a,ha⟩ := rep ⟨k,hk⟩
  change nativeSL2 a=k at ha
  refine ⟨p⁻¹*a*p,?_⟩
  rw [map_mul,map_mul,map_inv,ha]
  simpa only [inv_inv] using hkg

/-- Native minimization gives the actual full-rectifiable lower bound on the original quotient. -/
theorem rectifiable_minimum_lower (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ell : ℝ)
    (hm : ∀ g : Γ, g≠1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z)) :
    ENNReal.ofReal ell ≤ ThinPartAmbientLengthMetric.rectifiableSystole Γ h (groups_analytic Γ) := by
  apply le_sInf
  rintro L ⟨x,q,hq,hvar,hfin⟩
  rw [← hvar]
  exact ThinPartAmbientLengthMetric.noncontractible_variation_lower Γ h (groups_analytic Γ) ell hm q hq

/-- The canonical sharp native thin bound no longer needs a coherent SL2 lift or a surface relator. -/
theorem firstValue_thin_area_lower (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ, ∃ a : SL(2,ℝ), nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (A : ThinPartAmbientL2.Cover Γ h)
    (hsys : ThinPartAmbientLengthMetric.rectifiableSystole Γ h (groups_analytic Γ) ≤ ENNReal.ofReal (31/20))
    (harea : 4*Real.pi ≤ (ThinPartAmbientVolume.metricVolume Γ h).real univ) :
    letI := finite_volume Γ h (groups_analytic Γ)
    ThinPartAmbientEigenspaces.firstValue A (groups_analytic Γ) < 3823719/1000000 := by
  letI := finite_volume Γ h (groups_analytic Γ)
  obtain ⟨ell,hell,g,hg,a,p,ha,hp,haxis,hm⟩ := ThinPartNativeMinimum.attained_period Γ h rep
  letI : NeZero ell := ⟨ne_of_gt hell⟩
  let Δ := ThinPartConjugatedAction.conjugated Γ (nativeSL2 p)
  let hd := ThinPartConjugatedAction.localDisjoint Γ (nativeSL2 p) h
  let had := groups_analytic Δ
  letI : CompactSpace (Ambient Δ) :=
    (ThinPartConjugatedAction.quotientHomeomorph Γ (nativeSL2 p)).symm.compactSpace
  letI := finite_volume Δ hd had
  have hper : nativeSL2 (periodMatrix ell)∈Δ := by
    rw [← hp]
    exact ThinPartConjugatedAction.conjugated_mem Γ (nativeSL2 p) g g.property
  have hΓ : periodGroup ell ≤ Δ := periodGroup_le_of_generator ell Δ (by rwa [← periodMatrix_native])
  have hmd := ThinPartNativeMinimum.conjugated_minimum Γ (nativeSL2 p) ell hm
  have hc := coreCircle_closedEmbedding ell Δ hΓ hd hell hmd
  have hmax : ell ≤ 31/20 := by
    have hh := (rectifiable_minimum_lower Γ h ell hm).trans hsys
    have ht := ENNReal.toReal_mono (by simp) hh
    simpa only [ENNReal.toReal_ofReal hell.le,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤31/20)] using ht
  obtain ⟨W,hW,hproduct⟩ := ThinPartFermiVolume.exists_larger_width ell hell.le hmax
  have hwpos : 0<W := lt_trans (by norm_num [ThinPartCollar.width]) hW
  have hsep := separated_of_core Δ hd (conjugated_representatives Γ rep p) ell W hell hwpos hΓ hc.injective hproduct
  let B := ThinPartAmbientL2.canonicalCover Δ hd
  letI := chartedSpace Δ hd
  letI := analytic_manifold Δ hd had
  letI : RiemannianBundle (fun q : Ambient Δ => TangentSpace P q) := ThinPartAmbientMetric.bundle Δ hd had
  have harea' : 4*Real.pi ≤ @ThinPartAmbientCentering.area Δ hd := by
    change 4*Real.pi ≤ (ThinPartAmbientVolume.metricVolume Δ hd univ).toReal
    rw [ThinPartConjugatedGeometry.total_volume Γ p h (groups_analytic Γ)]
    exact harea
  have hpos := ThinPartAmbientEigenspaces.firstValue_pos B had
  have hb : ∀ u : ThinPartAmbientScalarH1.ScalarH1 B had,
      (∫ q, ThinPartAmbientScalarH1.value B had u q ∂ThinPartAmbientVolume.metricVolume Δ hd)=0 →
      ThinPartAmbientEigenspaces.firstValue B had*‖ThinPartAmbientScalarH1.value B had u‖^2 ≤
        ∫ q, @norm (TangentSpace P q) _ (ThinPartAmbientScalarH1.gradient B had u q)^2
          ∂ThinPartAmbientVolume.metricVolume Δ hd := by
    intro u hu
    rw [← ThinPartAmbientResolvent.dirichlet_self]
    exact ThinPartAmbientEigenspaces.firstValue_bound B had u ((ThinPartAmbientFirstEigenvalue.meanZero_iff _).mpr hu)
  have ht := (ThinPartAmbientCentering.thin_endpoint_area_lower B had ell hell hmax hΓ W hsep hW harea'
    (ThinPartAmbientEigenspaces.firstValue B had) hpos.le hb).2
  have he := ThinPartAmbientEigenspaces.firstValue_conjugated A (groups_analytic Γ) p B
  exact he.trans_lt ht

/-- The original exact-area native endpoint remains available. -/
theorem firstValue_thin (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)]
    (rep : ∀ g : Γ, ∃ a : SL(2,ℝ), nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (A : ThinPartAmbientL2.Cover Γ h)
    (hsys : ThinPartAmbientLengthMetric.rectifiableSystole Γ h (groups_analytic Γ) ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartAmbientVolume.metricVolume Γ h).real univ=4*Real.pi) :
    letI := finite_volume Γ h (groups_analytic Γ)
    ThinPartAmbientEigenspaces.firstValue A (groups_analytic Γ) < 3823719/1000000 := by
  exact firstValue_thin_area_lower Γ h rep A hsys (by rw [harea])

section Original
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M]
variable [IsManifold P ω M] [MeasurableSpace M] [BorelSpace M]
variable [RiemannianBundle (fun y : M => TangentSpace P y)] [IsRiemannianManifold P M] [CompactSpace M]

/-- The actual original full rectifiable systole and Gram area reach the thin bound without lifting data. -/
theorem original_firstValue_thin_area_lower (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (rep : ∀ g : Γ, ∃ a : SL(2,ℝ), nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (pr : ℍ → M) (e : Ambient Γ ≃ₜ M) (ep : ∀ z, e (ambientProjection Γ z)=pr z)
    (sm : IsLocalDiffeomorph C P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace C z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u)=
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
    (A : ThinPartAmbientL2.Cover Γ h)
    (hsys : ThinPartSourceThin.rectifiableSystole M ≤ ENNReal.ofReal (31/20))
    (harea : 4*Real.pi ≤ (ThinPartSourceVolume.metricVolume (M := M) Γ h e).real univ) :
    ThinPartSourceThin.firstValue (M := M) Γ h e A < 3823719/1000000 := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  have ht : ThinPartAmbientLengthMetric.rectifiableSystole Γ h (groups_analytic Γ) ≤ ENNReal.ofReal (31/20) := by
    rw [← ThinPartSourceThin.source_systole Γ h pr e ep sm hg]
    exact hsys
  have hv : 4*Real.pi ≤ (ThinPartAmbientVolume.metricVolume Γ h).real univ := by
    change 4*Real.pi ≤ ((ThinPartSourceVolume.metricVolume (M := M) Γ h e) univ).toReal at harea
    change 4*Real.pi ≤ ((ThinPartAmbientVolume.metricVolume Γ h) univ).toReal
    rw [ThinPartSourceVolume.total_volume (M := M) Γ h pr e ep sm hg] at harea
    exact harea
  exact firstValue_thin_area_lower Γ h rep A ht hv


/-- The original exact-area source endpoint remains available. -/
theorem original_firstValue_thin (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (rep : ∀ g : Γ, ∃ a : SL(2,ℝ), nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (pr : ℍ → M) (e : Ambient Γ ≃ₜ M) (ep : ∀ z, e (ambientProjection Γ z)=pr z)
    (sm : IsLocalDiffeomorph C P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace C z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u)=
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
    (A : ThinPartAmbientL2.Cover Γ h)
    (hsys : ThinPartSourceThin.rectifiableSystole M ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartSourceVolume.metricVolume (M := M) Γ h e).real univ=4*Real.pi) :
    ThinPartSourceThin.firstValue (M := M) Γ h e A < 3823719/1000000 := by
  exact original_firstValue_thin_area_lower Γ h rep pr e ep sm hg A hsys (by rw [harea])

/-- Actual original orientation and analytic-isometric covering data derive the matrix representatives
and the whole-source thin bound, with no presentation, coherent lift or spectral-principle input. -/
theorem oriented_source_firstValue_thin_area_lower (pr : ℍ → M) (sm : IsLocalDiffeomorph C P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace C z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u)=
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
    (cov : IsCoveringMap pr) (surj : Function.Surjective pr)
    (Ω : ∀ x : M, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
    (hc : Continuous (ThinPartSourceOrientation.formEvaluation Ω))
    (halt : ∀ x v, Ω x v v=0) (hn : ∀ x, Ω x≠0)
    (A : ThinPartAmbientL2.Cover (ThinPartAnalyticDeck.nativeGroup pr sm hg)
      (ThinPartAnalyticDeck.native_localDisjoint pr sm hg cov surj))
    (hsys : ThinPartSourceThin.rectifiableSystole M ≤ ENNReal.ofReal (31/20))
    (harea : 4*Real.pi ≤ (ThinPartSourceVolume.metricVolume (M := M) (ThinPartAnalyticDeck.nativeGroup pr sm hg)
      (ThinPartAnalyticDeck.native_localDisjoint pr sm hg cov surj)
      (ThinPartAnalyticDeck.sourceHomeomorph pr sm hg cov surj)).real univ) :
    ThinPartSourceThin.firstValue (M := M) (ThinPartAnalyticDeck.nativeGroup pr sm hg)
      (ThinPartAnalyticDeck.native_localDisjoint pr sm hg cov surj)
      (ThinPartAnalyticDeck.sourceHomeomorph pr sm hg cov surj) A < 3823719/1000000 :=
  original_firstValue_thin_area_lower (ThinPartAnalyticDeck.nativeGroup pr sm hg)
    (ThinPartAnalyticDeck.native_localDisjoint pr sm hg cov surj)
    (ThinPartNativeClassification.source_elementwise_SL2 pr sm hg Ω hc halt hn)
    pr (ThinPartAnalyticDeck.sourceHomeomorph pr sm hg cov surj)
    (ThinPartAnalyticDeck.sourceHomeomorph_projection pr sm hg cov surj) sm hg A hsys harea

/-- The original oriented exact-area specialization is preserved. -/
theorem oriented_source_firstValue_thin (pr : ℍ → M) (sm : IsLocalDiffeomorph C P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace C z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u)=
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
    (cov : IsCoveringMap pr) (surj : Function.Surjective pr)
    (Ω : ∀ x : M, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
    (hc : Continuous (ThinPartSourceOrientation.formEvaluation Ω))
    (halt : ∀ x v, Ω x v v=0) (hn : ∀ x, Ω x≠0)
    (A : ThinPartAmbientL2.Cover (ThinPartAnalyticDeck.nativeGroup pr sm hg)
      (ThinPartAnalyticDeck.native_localDisjoint pr sm hg cov surj))
    (hsys : ThinPartSourceThin.rectifiableSystole M ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartSourceVolume.metricVolume (M := M) (ThinPartAnalyticDeck.nativeGroup pr sm hg)
      (ThinPartAnalyticDeck.native_localDisjoint pr sm hg cov surj)
      (ThinPartAnalyticDeck.sourceHomeomorph pr sm hg cov surj)).real univ=4*Real.pi) :
    ThinPartSourceThin.firstValue (M := M) (ThinPartAnalyticDeck.nativeGroup pr sm hg)
      (ThinPartAnalyticDeck.native_localDisjoint pr sm hg cov surj)
      (ThinPartAnalyticDeck.sourceHomeomorph pr sm hg cov surj) A < 3823719/1000000 := by
  exact oriented_source_firstValue_thin_area_lower pr sm hg cov surj Ω hc halt hn A hsys (by rw [harea])

end Original

/-- The noncompact cyclic model genuinely satisfies the elementwise premise and collar separation. -/
theorem genuine_cyclic_representatives :
    (∀ g : periodGroup 1, ∃ a : SL(2,ℝ), nativeSL2 a=(g : ℍ ≃ᵢ ℍ)) ∧
      Separated 1 (periodGroup 1) (1/10) := by
  constructor
  · intro g
    exact ⟨ThinPartCoherentLift.cyclicLift g,ThinPartCoherentLift.cyclic_lift_native g⟩
  · exact ThinPartEmbeddedCollar.cyclic_separated 1 (1/10)

end Bolza.ThinPartProjectiveThin
