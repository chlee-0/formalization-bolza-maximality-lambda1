/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeWPCover
public import Bolza.ReflectionDifferential

/-! Metric and native-volume symmetry of the actual antiholomorphic curve reflection.

`GlobalReflection.reflection` is the curve conjugation `(x, y) ↦ (conj x, ± conj y)`. It is
antiholomorphic, so `T3NativeWPCover.metric` (stated for biholomorphic maps) does not apply.
Here the same SAME-G route is used with the native hyperbolic reflection
`ThinPartCayleySchwarz.reflection` (`z ↦ J • z = -conj z`):

* `reflect_conj` (generic): conjugating an analytic self-map of ℍ by `J` keeps it analytic.
* `lift_of_projection` (generic): a continuous map into ℍ with analytic projection is analytic.
* `exists_reflected_lift` (generic): a source homeomorphism `F` with `F ∘ pr ∘ J` and
  `F⁻¹ ∘ pr ∘ J` analytic has a native isometric lift (via `reflected_isometry`).
* `reflected_projection`: for the actual cover, `reflection ∘ G.projection ∘ J` is complex
  analytic. The proof uses the literal chart formula of the reflection
  (`ReflectionDifferential.coordinate_formula`: holomorphic ∘ conjugation ∘ holomorphic).
* `reflection_lift`, `metric`, `native_measurePreserving`, `realDiffeomorph`: the SAME-G
  isometry law, native atlas volume preservation and real analytic diffeomorphism.

No isometry, measure or regularity premise for the reflection is supplied. Not proved here:
its H1 action, `Change` data, Beltrami action, the antipodal composite and character laws. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.T3NativeWPReflection
open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas WPNativeBolzaEvaluation
local notation "CC" => 𝓘(ℂ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-! ### Generic complex analysis on ℍ (Mathlib only) -/

/-- Conjugating both sides of a complex derivative gives a complex derivative. -/
theorem hasDerivAt_conj_conj {H : ℂ → ℂ} {d x : ℂ} (h : HasDerivAt H d (conj x)) :
    HasDerivAt (fun y => conj (H (conj y))) (conj d) x := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  have hc : Tendsto (fun y : ℂ => conj y) (𝓝[≠] x) (𝓝[≠] (conj x)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_conj.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      intro he
      exact hy ((RingHom.injective (starRingEnd ℂ)) he)
  have hs : slope (fun y => conj (H (conj y))) x =
      fun y => conj (slope H (conj x) (conj y)) := by
    funext y
    simp only [slope_def_field, map_div₀, map_sub, Complex.conj_conj]
  rw [hs]
  exact (Complex.continuous_conj.tendsto d).comp (h.comp hc)

theorem differentiableAt_conj_conj {H : ℂ → ℂ} {x : ℂ}
    (h : DifferentiableAt ℂ H (conj x)) :
    DifferentiableAt ℂ (fun y => conj (H (conj y))) x :=
  (hasDerivAt_conj_conj h.hasDerivAt).differentiableAt

/-- The reflected expression `v ↦ -conj (H (-conj v))` is complex differentiable. -/
theorem differentiableAt_reflect {H : ℂ → ℂ} {x : ℂ}
    (h : DifferentiableAt ℂ H (-conj x)) :
    DifferentiableAt ℂ (fun v => -conj (H (-conj v))) x := by
  have h1 : DifferentiableAt ℂ (fun u => -H (-u)) (conj x) := by
    have hn : DifferentiableAt ℂ (fun u : ℂ => -u) (conj x) := differentiableAt_id.neg
    exact ((h.comp (conj x) hn)).neg
  have h2 := differentiableAt_conj_conj h1
  have he : (fun y => conj ((fun u => -H (-u)) (conj y))) = fun v => -conj (H (-conj v)) := by
    funext y
    simp [map_neg]
  rwa [he] at h2

/-- Analytic version: `v ↦ -conj (H (-conj v))` is complex analytic where H is. -/
theorem contDiffAt_reflect {H : ℂ → ℂ} {x : ℂ} (h : ContDiffAt ℂ ω H (-conj x)) :
    ContDiffAt ℂ ω (fun v => -conj (H (-conj v))) x := by
  obtain ⟨t,ht,hto,hxt⟩ := eventually_nhds_iff.mp (h.eventually (by simp))
  have hcont : Continuous (fun v : ℂ => -conj v) := Complex.continuous_conj.neg
  let s : Set ℂ := (fun v : ℂ => -conj v) ⁻¹' t
  have hs : IsOpen s := hto.preimage hcont
  have hxs : x ∈ s := hxt
  have hd : DifferentiableOn ℂ (fun v => -conj (H (-conj v))) s := by
    intro v hv
    exact (differentiableAt_reflect ((ht _ hv).differentiableAt (by simp))).differentiableWithinAt
  exact (hd.contDiffOn hs).contDiffAt (hs.mem_nhds hxs)

theorem contDiffAt_conj_reflect {H : ℂ → ℂ} {x : ℂ} (h : ContDiffAt ℂ ω H (-conj x)) :
    ContDiffAt ℂ ω (fun v => conj (H (-conj v))) x := by
  refine (contDiffAt_reflect h).neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v => ?_)
  simp

/-- ℍ → ℂ maps: analytic gives an analytic `ofComplex` expression. -/
theorem contDiffAt_expr {f : ℍ → ℂ} {z : ℍ} (hf : ContMDiffAt CC CC ω f z) :
    ContDiffAt ℂ ω (fun v => f (UpperHalfPlane.ofComplex v)) (z : ℂ) := by
  have hz : UpperHalfPlane.ofComplex (z : ℂ) = z := UpperHalfPlane.ofComplex_apply z
  have hf' : ContMDiffAt CC CC ω f (UpperHalfPlane.ofComplex (z : ℂ)) := by rw [hz]; exact hf
  exact contMDiffAt_iff_contDiffAt.mp
    (hf'.comp (z : ℂ) (UpperHalfPlane.contMDiffAt_ofComplex z.im_pos))

theorem contMDiffAt_of_expr {f : ℍ → ℂ} {z : ℍ}
    (hf : ContDiffAt ℂ ω (fun v => f (UpperHalfPlane.ofComplex v)) (z : ℂ)) :
    ContMDiffAt CC CC ω f z := by
  have he : f = (fun v => f (UpperHalfPlane.ofComplex v)) ∘ UpperHalfPlane.coe := by
    funext w
    simp [UpperHalfPlane.ofComplex_apply]
  rw [he]
  exact hf.contMDiffAt.comp z (UpperHalfPlane.contMDiff_coe z)

theorem contMDiffAt_of_coe {g : ℍ → ℍ} {z : ℍ}
    (hg : ContMDiffAt CC CC ω (fun w => (g w : ℂ)) z) : ContMDiffAt CC CC ω g z := by
  have he : g = (fun v => (UpperHalfPlane.ofComplex v : ℍ)) ∘ (fun w => (g w : ℂ)) := by
    funext w
    simp [UpperHalfPlane.ofComplex_apply]
  rw [he]
  exact (UpperHalfPlane.contMDiffAt_ofComplex (g z).im_pos).comp z hg

/-- The literal native reflection in coordinates. -/
theorem coe_J (z : ℍ) : ((UpperHalfPlane.J • z : ℍ) : ℂ) = -conj (z : ℂ) :=
  UpperHalfPlane.coe_J_smul z

theorem nreflection_apply (z : ℍ) :
    ThinPartCayleySchwarz.reflection z = UpperHalfPlane.J • z := rfl

/-- Conjugating an analytic self-map of ℍ by the native reflection keeps it analytic. -/
theorem reflect_conj {h : ℍ → ℍ} (hh : ContMDiff CC CC ω h) :
    ContMDiff CC CC ω (fun z => UpperHalfPlane.J • h (UpperHalfPlane.J • z)) := by
  intro z
  apply contMDiffAt_of_coe
  apply contMDiffAt_of_expr
  let H : ℂ → ℂ := fun v => (h (UpperHalfPlane.ofComplex v) : ℂ)
  have hH : ∀ w : ℍ, ContDiffAt ℂ ω H (w : ℂ) := fun w =>
    contDiffAt_expr ((UpperHalfPlane.contMDiff_coe.comp hh) w)
  let U : Set ℂ := {v | 0 < v.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hK : DifferentiableOn ℂ (fun v => -conj (H (-conj v))) U := by
    intro v hv
    have hv' : 0 < (-conj v).im := by simpa [U] using hv
    have hd := (hH ⟨-conj v, hv'⟩).differentiableAt (by simp)
    exact (differentiableAt_reflect hd).differentiableWithinAt
  have hz : (z : ℂ) ∈ U := z.im_pos
  have hc : ContDiffAt ℂ ω (fun v => -conj (H (-conj v))) (z : ℂ) :=
    (hK.contDiffOn hU).contDiffAt (hU.mem_nhds hz)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hz] with v hv
  have hJ : UpperHalfPlane.J • UpperHalfPlane.ofComplex v =
      UpperHalfPlane.ofComplex (-conj v) := by
    have hv0 : 0 < v.im := hv
    have hv' : 0 < (-conj v).im := by simpa using hv0
    apply UpperHalfPlane.ext
    rw [coe_J, UpperHalfPlane.ofComplex_apply_of_im_pos hv0,
      UpperHalfPlane.ofComplex_apply_of_im_pos hv']
  change ((UpperHalfPlane.J • h (UpperHalfPlane.J • UpperHalfPlane.ofComplex v) : ℍ) : ℂ) =
    -conj (H (-conj v))
  rw [coe_J, hJ]

/-! ### Generic reflected lift -/

section Lift
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  (pr : ℍ → M) (sm : IsLocalDiffeomorph CC CC ω pr)

include sm in
/-- A continuous map into ℍ whose projection is analytic is analytic
(local inverse branches of the actual cover). -/
theorem lift_of_projection (Φ : ℍ → ℍ) (hc : Continuous Φ) (Ψ : ℍ → M)
    (hΨ : ContMDiff CC CC ω Ψ) (h : ∀ z, pr (Φ z) = Ψ z) : ContMDiff CC CC ω Φ := by
  intro z
  have hu := (sm (Φ z)).localInverse.open_target.mem_nhds (sm (Φ z)).localInverse_mem_target
  have he : Φ =ᶠ[𝓝 z] (sm (Φ z)).localInverse ∘ Ψ := by
    filter_upwards [hc.continuousAt.tendsto.eventually hu] with w hw
    have hi := (sm (Φ z)).localInverse_left_inv hw
    rw [h] at hi
    exact hi.symm
  have hi := (sm (Φ z)).contMDiffAt_localInverse
  rw [h] at hi
  exact (hi.comp z (hΨ z)).congr_of_eventuallyEq he

variable (cov : IsCoveringMap pr) (surj : Function.Surjective pr)

include sm cov surj in
/-- A source homeomorphism that is analytic after the native reflection on both sides
has a native isometric lift. Schwarz rigidity is used through `reflected_isometry`. -/
theorem exists_reflected_lift (F : M ≃ₜ M)
    (hF : ContMDiff CC CC ω (fun z => F (pr (ThinPartCayleySchwarz.reflection z))))
    (hFs : ContMDiff CC CC ω (fun z => F.symm (pr (ThinPartCayleySchwarz.reflection z)))) :
    ∃ g : ℍ ≃ᵢ ℍ, ∀ z, pr (g z) = F (pr z) := by
  obtain ⟨L,hL⟩ := ThinPartAutomorphismLift.exists_homeomorph pr cov surj F UpperHalfPlane.I
  have hLs : ∀ z, pr (L.symm z) = F.symm (pr z) :=
    ThinPartAutomorphismLift.inverse_projection pr F L hL
  have hf : ContMDiff CC CC ω (fun z => L (ThinPartCayleySchwarz.reflection z)) :=
    lift_of_projection pr sm (fun z => L (ThinPartCayleySchwarz.reflection z))
      (L.continuous.comp ThinPartCayleySchwarz.reflection.continuous)
      (fun z => F (pr (ThinPartCayleySchwarz.reflection z))) hF (fun z => hL _)
  have hs : ContMDiff CC CC ω (fun z => L.symm (ThinPartCayleySchwarz.reflection z)) :=
    lift_of_projection pr sm (fun z => L.symm (ThinPartCayleySchwarz.reflection z))
      (L.symm.continuous.comp ThinPartCayleySchwarz.reflection.continuous)
      (fun z => F.symm (pr (ThinPartCayleySchwarz.reflection z))) hFs (fun z => hLs _)
  have hb : ContMDiff CC CC ω (fun z => ThinPartCayleySchwarz.reflection (L.symm z)) := by
    refine (reflect_conj hs).congr (fun z => ?_)
    change ThinPartCayleySchwarz.reflection (L.symm z) =
      ThinPartCayleySchwarz.reflection (L.symm (ThinPartCayleySchwarz.reflection
        (ThinPartCayleySchwarz.reflection z)))
    rw [ThinPartCayleySchwarz.reflection_involutive]
  exact ⟨⟨L.toEquiv, ThinPartCayleySchwarz.reflected_isometry L hf hb⟩, hL⟩
end Lift

/-! ### The actual curve reflection -/

theorem reflection_ofComplex {v : ℂ} (hv : 0 < v.im) :
    ThinPartCayleySchwarz.reflection (UpperHalfPlane.ofComplex v) =
      UpperHalfPlane.ofComplex (-conj v) := by
  have hv' : 0 < (-conj v).im := by simpa using hv
  apply UpperHalfPlane.ext
  rw [nreflection_apply, coe_J, UpperHalfPlane.ofComplex_apply_of_im_pos hv,
    UpperHalfPlane.ofComplex_apply_of_im_pos hv']

/-- For the SAME actual cover, the curve reflection after the native reflection is
complex analytic. Chart formula: holomorphic ∘ conjugation ∘ holomorphic. -/
theorem reflected_projection (G : Geometry) :
    ContMDiff CC CC ω (fun z => GlobalReflection.reflection
      (G.projection (ThinPartCayleySchwarz.reflection z))) := by
  have sm := T3NativeWPCover.complex_localDiffeo G
  intro z
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (G.projection (ThinPartCayleySchwarz.reflection z))
  obtain ⟨j,l,hq⟩ := CurveAtlas.cover
    (GlobalReflection.reflection (G.projection (ThinPartCayleySchwarz.reflection z)))
  let A : ℂ → ℂ := fun u => chart i k (G.projection (UpperHalfPlane.ofComplex u))
  let u0 : ℂ := -conj (z : ℂ)
  have hu0 : 0 < u0.im := by simpa [u0] using z.im_pos
  have hJz : UpperHalfPlane.ofComplex u0 = ThinPartCayleySchwarz.reflection z := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hu0, nreflection_apply, coe_J]
  -- the chart expression of the projection is analytic at u0
  have hA : ContDiffAt ℂ ω A u0 := by
    have hc : ContMDiffAt CC CC ω (fun w : ℍ => chart i k (G.projection w))
        (ThinPartCayleySchwarz.reflection z) :=
      (contMDiffAt_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I:=CC) (n:=ω) (chart_mem i k)) hp).comp _
        (sm.contMDiff _)
    have h := contDiffAt_expr hc
    rw [nreflection_apply, coe_J] at h
    exact h
  have hAu0 : A u0 = chart i k (G.projection (ThinPartCayleySchwarz.reflection z)) := by
    change chart i k (G.projection (UpperHalfPlane.ofComplex u0)) = _
    rw [hJz]
  have hw0 : A u0 ∈ ReflectionDifferential.coordinateDomain i j k l := by
    rw [hAu0]
    refine ⟨(chart i k).map_source hp, ?_⟩
    rw [(chart i k).left_inv hp]
    exact hq
  obtain ⟨hpar,b,hb,_,hbval,hn⟩ := ReflectionDifferential.coordinate_data i j k l (A u0) hw0
  -- components of the parameter expression
  have hPA : ContDiffAt ℂ ω (fun u => parameter k (A u)) u0 :=
    (analytic_parameter k (A u0) hpar).comp u0 hA
  have h1 : ContDiffAt ℂ ω (fun u => (parameter k (A u)).1) u0 := contDiffAt_fst.comp u0 hPA
  have h2 : ContDiffAt ℂ ω (fun u => (parameter k (A u)).2) u0 := contDiffAt_snd.comp u0 hPA
  have r1 := contDiffAt_conj_reflect (x := (z : ℂ)) h1
  have r2 := contDiffAt_conj_reflect (x := (z : ℂ)) h2
  have hinner : ContDiffAt ℂ ω
      (fun v => GlobalReflection.ambient i (parameter k (A (-conj v)))) (z : ℂ) := by
    cases i
    · exact r1.prodMk r2
    · exact r1.prodMk r2.neg
  have hm := AnalyticAtlas.analytic_move i j _ hn
  have hco := analytic_coordinate l b hb
  rw [hbval] at hco
  have hQ1 : ContDiffAt ℂ ω (AnalyticAtlas.move i j ∘
      fun v => GlobalReflection.ambient i (parameter k (A (-conj v)))) (z : ℂ) :=
    hm.comp (z : ℂ) hinner
  have hQ2 : ContDiffAt ℂ ω (CurveAtlas.coordinate l ∘ (AnalyticAtlas.move i j ∘
      fun v => GlobalReflection.ambient i (parameter k (A (-conj v))))) (z : ℂ) :=
    hco.comp (z : ℂ) hQ1
  have hQ : ContDiffAt ℂ ω (fun v => CurveAtlas.coordinate l (AnalyticAtlas.move i j
      (GlobalReflection.ambient i (parameter k (A (-conj v)))))) (z : ℂ) := hQ2
  -- eventual identification with the actual manifold map
  have hneg : ContinuousAt (fun v : ℂ => -conj v) (z : ℂ) :=
    (Complex.continuous_conj.neg).continuousAt
  have hpr : ContinuousAt (fun u => G.projection (UpperHalfPlane.ofComplex u)) u0 :=
    sm.contMDiff.continuous.continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n := ω) hu0).continuousAt
  have hp' : G.projection (UpperHalfPlane.ofComplex u0) ∈ (chart i k).source := by
    rw [hJz]; exact hp
  have ev1 : ∀ᶠ v in 𝓝 (z : ℂ), 0 < v.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
  have hc2 : ContinuousAt (fun v => G.projection (UpperHalfPlane.ofComplex (-conj v))) (z : ℂ) :=
    ContinuousAt.comp (g := fun u => G.projection (UpperHalfPlane.ofComplex u))
      (f := fun v : ℂ => -conj v) (x := (z : ℂ)) hpr hneg
  have hc3 : ContinuousAt (fun v => A (-conj v)) (z : ℂ) :=
    ContinuousAt.comp (g := A) (f := fun v : ℂ => -conj v) (x := (z : ℂ)) hA.continuousAt hneg
  have ev2 : ∀ᶠ v in 𝓝 (z : ℂ),
      G.projection (UpperHalfPlane.ofComplex (-conj v)) ∈ (chart i k).source :=
    hc2.eventually ((chart i k).open_source.mem_nhds hp')
  have ev3 : ∀ᶠ v in 𝓝 (z : ℂ), A (-conj v) ∈ ReflectionDifferential.coordinateDomain i j k l :=
    hc3.eventually ((ReflectionDifferential.coordinateDomain_open i j k l).mem_nhds hw0)
  let E : ℍ → ℂ := fun w => chart j l (GlobalReflection.reflection
    (G.projection (ThinPartCayleySchwarz.reflection w)))
  have hE : ContMDiffAt CC CC ω E z := by
    apply contMDiffAt_of_expr
    apply hQ.congr_of_eventuallyEq
    filter_upwards [ev1, ev2, ev3] with v hv1 hv2 hv3
    have hf := ReflectionDifferential.coordinate_formula i j k l _ hv3
    change chart j l (GlobalReflection.reflection
      (G.projection (ThinPartCayleySchwarz.reflection (UpperHalfPlane.ofComplex v)))) = _
    rw [← hf, reflection_ofComplex hv1]
    unfold ReflectionDifferential.coordinateMap
    change _ = chart j l (GlobalReflection.reflection ((chart i k).symm
      (chart i k (G.projection (UpperHalfPlane.ofComplex (-conj v))))))
    rw [(chart i k).left_inv hv2]
  have hEz : E z ∈ (chart j l).target := (chart j l).map_source hq
  have hcont : ContinuousAt (fun w => GlobalReflection.reflection
      (G.projection (ThinPartCayleySchwarz.reflection w))) z :=
    (GlobalReflection.reflection.continuous.comp
      (sm.contMDiff.continuous.comp ThinPartCayleySchwarz.reflection.continuous)).continuousAt
  apply ((contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I:=CC) (n:=ω) (chart_mem j l)) hEz).comp z hE).congr_of_eventuallyEq
  filter_upwards [hcont.eventually ((chart j l).open_source.mem_nhds hq)] with w hw
  exact ((chart j l).left_inv hw).symm

/-- The native isometric lift of the actual curve reflection. -/
theorem reflection_lift (G : Geometry) :
    ∃ g : ℍ ≃ᵢ ℍ, ∀ z, G.projection (g z) = GlobalReflection.homeomorph (G.projection z) :=
  exists_reflected_lift G.projection (T3NativeWPCover.complex_localDiffeo G)
    (T3NativeWPCover.covering G) (T3NativeWPCover.surjective G) GlobalReflection.homeomorph
    (reflected_projection G) (reflected_projection G)

/-- SAME-G metric symmetry of the antiholomorphic reflection; no isometry premise. -/
theorem metric (G : Geometry) (p : Space) (v w : TangentSpace P p) :
    letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
    inner ℝ (mfderiv P P GlobalReflection.homeomorph p v)
      (mfderiv P P GlobalReflection.homeomorph p w) = inner ℝ v w := by
  letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
  obtain ⟨g,hg⟩ := reflection_lift G
  exact ThinPartSourceLiftSymmetry.metric G.projection G.localDiffeo (T3NativeWPCover.surjective G)
    GlobalReflection.homeomorph g (fun z => (hg z).symm)
    (LocalMaximalityCurveDensityRegularity.cover_isometry G.metric G.projection
      G.localDiffeo G.pullback) p v w

/-- The actual native atlas volume is preserved by the reflection. -/
theorem native_measurePreserving (G : Geometry) :
    MeasurePreserving GlobalReflection.homeomorph
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric) := by
  letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
  obtain ⟨g,hg⟩ := reflection_lift G
  change MeasurePreserving GlobalReflection.homeomorph
    (ThinPartSourceAtlasVolume.atlasVolume (M:=Space))
    (ThinPartSourceAtlasVolume.atlasVolume (M:=Space))
  exact ThinPartSourceLiftSymmetry.measurePreserving G.projection G.localDiffeo
    (T3NativeWPCover.surjective G) GlobalReflection.homeomorph g (fun z => (hg z).symm)
    (LocalMaximalityCurveDensityRegularity.cover_isometry G.metric G.projection
      G.localDiffeo G.pullback) (T3NativeWPCover.covering G)

/-- The real analytic diffeomorphism on the SAME point map of the reflection. -/
def realDiffeomorph (G : Geometry) : Diffeomorph P P Space Space ω :=
  ThinPartSourceLiftSymmetry.diffeomorph G.projection G.localDiffeo (T3NativeWPCover.surjective G)
    GlobalReflection.homeomorph (reflection_lift G).choose
    (fun z => ((reflection_lift G).choose_spec z).symm)

theorem realDiffeomorph_apply (G : Geometry) (p : Space) :
    realDiffeomorph G p = GlobalReflection.reflection p := rfl

end Bolza.T3NativeWPReflection

run_cmd do
  for n in [
    ``Bolza.T3NativeWPReflection.hasDerivAt_conj_conj,
    ``Bolza.T3NativeWPReflection.contDiffAt_reflect,
    ``Bolza.T3NativeWPReflection.reflect_conj,
    ``Bolza.T3NativeWPReflection.lift_of_projection,
    ``Bolza.T3NativeWPReflection.exists_reflected_lift,
    ``Bolza.T3NativeWPReflection.reflected_projection,
    ``Bolza.T3NativeWPReflection.reflection_lift,
    ``Bolza.T3NativeWPReflection.metric,
    ``Bolza.T3NativeWPReflection.native_measurePreserving,
    ``Bolza.T3NativeWPReflection.realDiffeomorph,
    ``Bolza.T3NativeWPReflection.realDiffeomorph_apply] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.T3NativeWPReflection.hasDerivAt_conj_conj
#print axioms Bolza.T3NativeWPReflection.contDiffAt_reflect
#print axioms Bolza.T3NativeWPReflection.reflect_conj
#print axioms Bolza.T3NativeWPReflection.lift_of_projection
#print axioms Bolza.T3NativeWPReflection.exists_reflected_lift
#print axioms Bolza.T3NativeWPReflection.reflected_projection
#print axioms Bolza.T3NativeWPReflection.reflection_lift
#print axioms Bolza.T3NativeWPReflection.metric
#print axioms Bolza.T3NativeWPReflection.native_measurePreserving
#print axioms Bolza.T3NativeWPReflection.realDiffeomorph
#print axioms Bolza.T3NativeWPReflection.realDiffeomorph_apply
