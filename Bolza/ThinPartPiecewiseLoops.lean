/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartLoopDomains

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartPiecewiseLoops
open Topology Set MeasureTheory Filter Bundle
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartClosedLoops ThinPartLoopDomains
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ))

/-- Actual global C1 curves, constant on neighborhoods of both endpoints. -/
structure FlatCurve (h : LocalDisjoint Γ) (x y : Ambient Γ) where
  curve : ℝ → Ambient Γ
  smooth : letI := chartedSpace Γ h; ContMDiff IR P 1 curve
  source : curve 0 = x
  target : curve 1 = y
  start : curve =ᶠ[nhds 0] (fun _ => x)
  finish : curve =ᶠ[nhds 1] (fun _ => y)

variable {Γ}

def flatPath {h : LocalDisjoint Γ} {x y : Ambient Γ} (f : FlatCurve Γ h x y) : Path x y where
  toFun t := f.curve (t : ℝ)
  continuous_toFun := by
    letI := chartedSpace Γ h
    exact f.smooth.continuous.comp continuous_subtypeVal
  source' := f.source
  target' := f.target

def flatLength {h : LocalDisjoint Γ} (ha : AnalyticAction Γ) {x y : Ambient Γ} (f : FlatCurve Γ h x y) : ℝ≥0∞ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  exact Manifold.pathELength P f.curve 0 1

theorem flatPath_C1 {h : LocalDisjoint Γ} {x y : Ambient Γ} (f : FlatCurve Γ h x y) :
    letI := chartedSpace Γ h
    ContMDiff (𝓡∂ 1) P 1 (flatPath f) := by
  letI := chartedSpace Γ h
  rw [← contMDiffOn_comp_projIcc_iff]
  apply f.smooth.contMDiffOn.congr
  intro t ht
  change f.curve (↑(projIcc 0 1 zero_le_one t) : ℝ) = f.curve t
  exact congrArg f.curve (congrArg Subtype.val (projIcc_of_mem zero_le_one ht))

theorem flatPath_length {h : LocalDisjoint Γ} (ha : AnalyticAction Γ) {x y : Ambient Γ} (f : FlatCurve Γ h x y) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (∫⁻ t : unitInterval, ‖mfderiv (𝓡∂ 1) P (flatPath f) t 1‖ₑ) = flatLength ha f := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [Manifold.lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc]
  apply Manifold.pathELength_congr
  intro t ht
  change f.curve (↑(projIcc 0 1 zero_le_one t) : ℝ) = f.curve t
  exact congrArg f.curve (congrArg Subtype.val (projIcc_of_mem zero_le_one ht))

/-- Literal flat-clock replacement of an actual C1 Path, with the same endpoints. -/
def ofPath (h : LocalDisjoint Γ) {x y : Ambient Γ} (p : Path x y)
    (hp : letI := chartedSpace Γ h; ContMDiff (𝓡∂ 1) P 1 p) : FlatCurve Γ h x y := by
  letI := chartedSpace Γ h
  let g : ℝ → Ambient Γ := p ∘ projIcc 0 1 zero_le_one
  have hg : ContMDiffOn IR P 1 g (Icc 0 1) := contMDiffOn_comp_projIcc_iff.mpr hp
  refine ⟨g ∘ flatTime,flatten_C1 Γ h g hg,?_,?_,?_,?_⟩
  · simp [g,flatTime_zero]
  · simp [g,flatTime_one]
  · filter_upwards [flatTime_germs.1] with t ht
    simp [Function.comp_apply,ht,g]
  · filter_upwards [flatTime_germs.2] with t ht
    simp [Function.comp_apply,ht,g]

theorem ofPath_homotopic (h : LocalDisjoint Γ) {x y : Ambient Γ} (p : Path x y)
    (hp : letI := chartedSpace Γ h; ContMDiff (𝓡∂ 1) P 1 p) : p.Homotopic (flatPath (ofPath h p hp)) := by
  have he : flatPath (ofPath h p hp) = p.reparam flatParameter flatParameter_continuous flatParameter_zero flatParameter_one := by
    ext t
    change p (projIcc 0 1 zero_le_one (flatTime t)) = p (flatParameter t)
    exact congrArg (fun u : unitInterval => p u) (projIcc_of_mem zero_le_one (flatTime_mem t))
  rw [he]
  exact ⟨Path.Homotopy.reparam p flatParameter flatParameter_continuous flatParameter_zero flatParameter_one⟩

theorem ofPath_length (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) {x y : Ambient Γ} (p : Path x y)
    (hp : letI := chartedSpace Γ h; ContMDiff (𝓡∂ 1) P 1 p) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    flatLength ha (ofPath h p hp) = ∫⁻ t : unitInterval, ‖mfderiv (𝓡∂ 1) P p t 1‖ₑ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  exact (flatten_length Γ h ha (p ∘ projIcc 0 1 zero_le_one) (contMDiffOn_comp_projIcc_iff.mpr hp)).trans
    (Manifold.lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc (I := P) (γ := p)).symm

/-- The actual half-interval concatenation of two flattened real curves. -/
def joinCurve {h : LocalDisjoint Γ} {x y z : Ambient Γ} (f : FlatCurve Γ h x y) (g : FlatCurve Γ h y z) : ℝ → Ambient Γ :=
  piecewise (Iic (1/2)) (fun t => f.curve (2*t)) (fun t => g.curve (2*t-1))

theorem join_smooth {h : LocalDisjoint Γ} {x y z : Ambient Γ} (f : FlatCurve Γ h x y) (g : FlatCurve Γ h y z) :
    letI := chartedSpace Γ h
    ContMDiff IR P 1 (joinCurve f g) := by
  letI := chartedSpace Γ h
  have hf : ContMDiff IR IR 1 (fun t : ℝ => 2*t) := by rw [contMDiff_iff_contDiff]; fun_prop
  have hg : ContMDiff IR IR 1 (fun t : ℝ => 2*t-1) := by rw [contMDiff_iff_contDiff]; fun_prop
  apply ContMDiff.piecewise_Iic (f.smooth.comp hf) (g.smooth.comp hg)
  have ht : Tendsto (fun t : ℝ => 2*t) (nhds (1/2)) (nhds 1) := by
    convert (show Continuous (fun t : ℝ => 2*t) by fun_prop).tendsto (1/2) using 1 <;> norm_num
  have hu : Tendsto (fun t : ℝ => 2*t-1) (nhds (1/2)) (nhds 0) := by
    convert (show Continuous (fun t : ℝ => 2*t-1) by fun_prop).tendsto (1/2) using 1 <;> norm_num
  exact (f.finish.comp_tendsto ht).trans (g.start.comp_tendsto hu).symm

/-- Gluing retains flat endpoint neighborhoods; its interior join is genuinely C1. -/
def join {h : LocalDisjoint Γ} {x y z : Ambient Γ} (f : FlatCurve Γ h x y) (g : FlatCurve Γ h y z) : FlatCurve Γ h x z := by
  refine ⟨joinCurve f g,join_smooth f g,?_,?_,?_,?_⟩
  · change (if (0:ℝ) ≤ 1/2 then f.curve (2*0) else g.curve (2*0-1)) = x
    rw [if_pos (by norm_num)]
    simpa using f.source
  · change (if (1:ℝ) ≤ 1/2 then f.curve (2*1) else g.curve (2*1-1)) = z
    rw [if_neg (by norm_num)]
    convert g.target using 1 <;> norm_num
  · have ht : Tendsto (fun t : ℝ => 2*t) (nhds 0) (nhds 0) := by
      convert (show Continuous (fun t : ℝ => 2*t) by fun_prop).tendsto 0 using 1 <;> norm_num
    filter_upwards [Iio_mem_nhds (by norm_num : (0:ℝ)<1/2),f.start.comp_tendsto ht] with t ht hf
    change (if t ≤ 1/2 then f.curve (2*t) else g.curve (2*t-1)) = x
    rw [if_pos (le_of_lt ht)]
    exact hf
  · have ht : Tendsto (fun t : ℝ => 2*t-1) (nhds 1) (nhds 1) := by
      convert (show Continuous (fun t : ℝ => 2*t-1) by fun_prop).tendsto 1 using 1 <;> norm_num
    filter_upwards [Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1),g.finish.comp_tendsto ht] with t ht hg
    change (if t ≤ 1/2 then f.curve (2*t) else g.curve (2*t-1)) = z
    rw [if_neg (not_le.mpr ht)]
    exact hg

/-- No homotopy approximation is hidden in the gluing: its Path is literal Path.trans. -/
theorem join_path {h : LocalDisjoint Γ} {x y z : Ambient Γ} (f : FlatCurve Γ h x y) (g : FlatCurve Γ h y z) :
    flatPath (join f g) = (flatPath f).trans (flatPath g) := by
  ext t
  rw [Path.trans_apply]
  change (if (t:ℝ) ≤ 1/2 then f.curve (2*t) else g.curve (2*t-1)) = _
  split_ifs <;> rfl

/-- Full installed length is the exact sum, including the two flattened plateaux. -/
theorem join_length {h : LocalDisjoint Γ} (ha : AnalyticAction Γ) {x y z : Ambient Γ}
    (f : FlatCurve Γ h x y) (g : FlatCurve Γ h y z) : flatLength ha (join f g) = flatLength ha f + flatLength ha g := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  change Manifold.pathELength P (joinCurve f g) 0 1 = _
  rw [← Manifold.pathELength_add (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)]
  have hf : Manifold.pathELength P (joinCurve f g) 0 (1/2) = flatLength ha f := by
    calc
      _ = Manifold.pathELength P (f.curve ∘ (fun t : ℝ => 2*t)) 0 (1/2) := by
        apply Manifold.pathELength_congr
        intro t ht
        change (if t ≤ 1/2 then f.curve (2*t) else g.curve (2*t-1)) = f.curve (2*t)
        rw [if_pos ht.2]
      _ = flatLength ha f := by
        have hm := Manifold.pathELength_comp_of_monotoneOn (I := P) (γ := f.curve) (f := fun t : ℝ => 2*t)
          (by norm_num : (0:ℝ)≤1/2) (by intro a ha b hb hab; dsimp; linarith)
          (by fun_prop) (f.smooth.mdifferentiable one_ne_zero).mdifferentiableOn
        convert hm using 1 <;> norm_num [flatLength]
  have hg : Manifold.pathELength P (joinCurve f g) (1/2) 1 = flatLength ha g := by
    calc
      _ = Manifold.pathELength P (g.curve ∘ (fun t : ℝ => 2*t-1)) (1/2) 1 := by
        apply Manifold.pathELength_congr_Ioo
        intro t ht
        change (if t ≤ 1/2 then f.curve (2*t) else g.curve (2*t-1)) = g.curve (2*t-1)
        rw [if_neg (not_le.mpr ht.1)]
      _ = flatLength ha g := by
        have hm := Manifold.pathELength_comp_of_monotoneOn (I := P) (γ := g.curve) (f := fun t : ℝ => 2*t-1)
          (by norm_num : (1/2:ℝ)≤1) (by intro a ha b hb hab; dsimp; linarith)
          (by fun_prop) (g.smooth.mdifferentiable one_ne_zero).mdifferentiableOn
        convert hm using 1 <;> norm_num [flatLength]
  rw [hf,hg]

variable (Γ)
/-- Finite actual concatenations of genuine C1 Paths, with their sum of installed piece lengths.
The inductive constructors carry the pieces and actual Path.trans, not a smoothing premise. -/
inductive Pieces (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : {x y : Ambient Γ} → Path x y → ℝ≥0∞ → Prop
  | single {x y} (p : Path x y) (hp : letI := chartedSpace Γ h; ContMDiff (𝓡∂ 1) P 1 p) :
      Pieces h ha p (by
        letI := chartedSpace Γ h
        letI := analytic_manifold Γ h ha
        letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
        exact ∫⁻ t : unitInterval, ‖mfderiv (𝓡∂ 1) P p t 1‖ₑ)
  | trans {x y z} {p : Path x y} {q : Path y z} {L K : ℝ≥0∞} :
      Pieces h ha p L → Pieces h ha q K → Pieces h ha (p.trans q) (L+K)

/-- Every finite C1 concatenation has an actual globally C1 representative of exactly the same
piecewise length, homotopic relative both endpoints. -/
theorem pieces_flat (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) {x y : Ambient Γ} {p : Path x y} {L : ℝ≥0∞}
    (hp : Pieces Γ h ha p L) : ∃ f : FlatCurve Γ h x y, p.Homotopic (flatPath f) ∧ flatLength ha f = L := by
  induction hp with
  | single p hp => exact ⟨ofPath h p hp,ofPath_homotopic h p hp,ofPath_length h ha p hp⟩
  | trans hp hq ihp ihq =>
    rcases ihp with ⟨f,hf,hLf⟩
    rcases ihq with ⟨g,hg,hLg⟩
    refine ⟨join f g,?_,?_⟩
    · rw [join_path]
      exact hf.hcomp hg
    · rw [join_length,hLf,hLg]

/-- Literal sums of installed piece lengths of noncontractible finite C1 concatenations. -/
def piecewiseLoopLengths (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : Set ℝ≥0∞ :=
  {L | ∃ x : Ambient Γ, ∃ p : Path x x, Pieces Γ h ha p L ∧ ¬p.Homotopic (Path.refl x)}

theorem piecewise_lengths_eq (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    piecewiseLoopLengths Γ h ha = pathLoopLengths Γ h ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  apply Set.Subset.antisymm
  · rintro L ⟨x,p,hp,hn⟩
    rcases pieces_flat Γ h ha hp with ⟨f,hf,hlen⟩
    exact ⟨x,flatPath f,flatPath_C1 f,fun hh => hn (hf.trans hh),(flatPath_length ha f).trans hlen⟩
  · rintro L ⟨x,p,hp,hn,rfl⟩
    exact ⟨x,p,Pieces.single p hp,hn⟩

def piecewiseSystole (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) : ℝ≥0∞ := sInf (piecewiseLoopLengths Γ h ha)

theorem piecewiseSystole_eq_path (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    piecewiseSystole Γ h ha = pathSystole Γ h ha := by
  unfold piecewiseSystole pathSystole
  rw [piecewise_lengths_eq Γ h ha]

theorem genuine_cyclic_piecewise :
    piecewiseSystole (periodGroup 1) (cyclic_localDisjoint 1) (cyclic_analytic 1) = 1 := by
  rw [piecewiseSystole_eq_path,genuine_cyclic_path]

/-- Two genuine positive-length cyclic pieces instantiate the actual join construction. -/
theorem genuine_cyclic_join :
    ∃ x : Ambient (periodGroup 1), ∃ f : FlatCurve (periodGroup 1) (cyclic_localDisjoint 1) x x,
      flatLength (cyclic_analytic 1) f = 1 ∧ flatLength (cyclic_analytic 1) (join f f) = 2 := by
  let Γ := periodGroup 1
  let h := cyclic_localDisjoint 1
  let ha := cyclic_analytic 1
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rcases period_mem_pathLengths Γ 1 le_rfl h ha (by norm_num) with ⟨x,p,hp,hn,hlen⟩
  have he : flatLength ha (ofPath h p hp) = 1 := by
    simpa using (ofPath_length h ha p hp).trans hlen
  refine ⟨x,ofPath h p hp,he,?_⟩
  rw [join_length,he]
  norm_num

/-- The actual normalized period is attained also among finite C1 concatenations. -/
theorem period_mem_piecewiseLengths (ell : ℝ) [NeZero ell] (hΓ : periodGroup ell ≤ Γ)
    (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hell : 0 < ell) :
    ENNReal.ofReal ell ∈ piecewiseLoopLengths Γ h ha := by
  rw [piecewise_lengths_eq]
  exact period_mem_pathLengths Γ ell hΓ h ha hell

/-- The native minimum bounds every noncontractible finite C1 concatenation's exact sum. -/
theorem pieces_loop_lower (ell : ℝ) [NeZero ell] (hΓ : periodGroup ell ≤ Γ)
    (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hell : 0 < ell)
    (hmin : ∀ g : Γ, g ≠ 1 → ∀ z : ℍ, ell ≤ dist z ((g : ℍ ≃ᵢ ℍ) z))
    {x : Ambient Γ} {p : Path x x} {L : ℝ≥0∞} (hp : Pieces Γ h ha p L)
    (hn : ¬p.Homotopic (Path.refl x)) : ENNReal.ofReal ell ≤ L := by
  have he := (piecewiseSystole_eq_path Γ h ha).trans ((pathSystole_eq_c1 Γ h ha).trans
    (c1Systole_eq_period Γ ell hΓ h ha hell hmin))
  rw [← he]
  exact sInf_le (show L ∈ piecewiseLoopLengths Γ h ha from ⟨x,p,hp,hn⟩)

/-- The actual compact-source thin endpoint accepts the finite C1 concatenation domain. -/
theorem source_piecewise_thin_endpoint (Λ : Subgroup SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ]
    [CompactSpace (Ambient (ThinPartUniformizingAction.nativeGroup Λ))]
    (A : ThinPartAmbientL2.Cover (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ))
    (hsys : piecewiseSystole (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ) ≤ ENNReal.ofReal (31/20))
    (harea : (ThinPartAmbientVolume.metricVolume (ThinPartUniformizingAction.nativeGroup Λ)
      (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)).real univ = 4*Real.pi)
    (lambda : ℝ) (hlambda : 0 ≤ lambda) :
    letI := chartedSpace (ThinPartUniformizingAction.nativeGroup Λ) (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)
    letI := analytic_manifold (ThinPartUniformizingAction.nativeGroup Λ) (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)
      (ThinPartUniformizingAction.nativeGroup_analytic Λ)
    letI : RiemannianBundle (fun q : Ambient (ThinPartUniformizingAction.nativeGroup Λ) => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ) (ThinPartUniformizingAction.nativeGroup_analytic Λ)
    (∀ u : ThinPartAmbientScalarH1.ScalarH1 A (ThinPartUniformizingAction.nativeGroup_analytic Λ),
      (∫ q, ThinPartAmbientScalarH1.value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u q
        ∂ThinPartAmbientVolume.metricVolume _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) = 0 →
      lambda*‖ThinPartAmbientScalarH1.value A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u‖^2 ≤
        ∫ q, @norm (TangentSpace P q) _ (ThinPartAmbientScalarH1.gradient A (ThinPartUniformizingAction.nativeGroup_analytic Λ) u q)^2
          ∂ThinPartAmbientVolume.metricVolume _ (ThinPartUniformizingAction.nativeGroup_localDisjoint Λ)) →
      lambda < 3823719/1000000 := by
  rw [piecewiseSystole_eq_path] at hsys
  exact source_path_thin_endpoint Λ A hsys harea lambda hlambda

end Bolza.ThinPartPiecewiseLoops
