/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0RegularSectionCoefficients
public import Bolza.WPDiskVolume
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Bolza.WPDiskHarmonicPullback
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane
open GluedCurve CurveAtlas H0ComplexRegularBundle
open Bolza.ThinPartCayleySchwarz
local notation "Ic" => 𝓘(ℂ,ℂ)
local notation "Ir" => 𝓘(ℝ,ℂ)
theorem coefficient_recovery (q : ℂ) (r : ℝ) (hr : r ≠ 0) :
    (r:ℂ)*conj (conj q/(r:ℂ))=q := by
  simp only [map_div₀,Complex.conj_conj,Complex.conj_ofReal]
  field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr]

theorem normalized_covariance (q t d : ℂ) (r a : ℝ) (hr : r ≠ 0) (hd : d ≠ 0)
    (hq : q=t*d^2) (ha : a=r*‖d‖^2) :
    conj t/(r:ℂ)=(conj q/(a:ℂ))*(conj ((‖d‖:ℂ)/d))^2 := by
  have hc : conj d ≠ 0 := by
    intro h
    apply hd
    have hh := congrArg (conj : ℂ → ℂ) h
    simpa only [Complex.conj_conj,map_zero] using hh
  have hn : (‖d‖:ℂ)^2=conj d*d := by
    rw [← Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rw [hq,ha]
  simp only [map_mul,map_pow,map_div₀,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [hn]
  field_simp [hc,hd,show (r:ℂ) ≠ 0 by exact_mod_cast hr]
  all_goals (rw [hn] <;> ring)

theorem normalized_pullback (q a : ℂ) (r : ℝ) (hr : r ≠ 0) (ha : a ≠ 0) :
    conj (q*a^2)/((r*‖a‖^2:ℝ):ℂ)=(conj a/a)*(conj q/(r:ℂ)) := by
  have hn : (‖a‖:ℂ)^2=conj a*a := by
    rw [← Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  simp only [map_mul,map_pow,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [hn]
  field_simp
  <;> ring

theorem phase_norm (a : ℂ) (ha : a ≠ 0) : ‖conj a/a‖=1 := by
  rw [norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr ha)]

theorem norm_normalized_pullback (q a : ℂ) (r : ℝ) (hr : 0<r) (ha : a ≠ 0) :
    ‖conj (q*a^2)/((r*‖a‖^2:ℝ):ℂ)‖=‖conj q/(r:ℂ)‖ := by
  rw [normalized_pullback q a r (ne_of_gt hr) ha,norm_mul,phase_norm a ha,one_mul]

/-- Actual normalized coefficients of any native analytic two-Hom section. -/
def localBeltrami (s : RegularTensorSection)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (i : Bool) (k : Kind)
    (p : FrameRegularity.Patch i k) : ℂ := conj (coefficientAt s i k p)/(rho i k p:ℂ)

theorem localBeltrami_recovery (s : RegularTensorSection)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) (hp : rho i k p ≠ 0) :
    (rho i k p:ℂ)*conj (localBeltrami s rho i k p)=coefficientAt s i k p :=
  coefficient_recovery _ _ hp

theorem localBeltrami_compatible (s : RegularTensorSection)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p, 0<rho i k p) : BeltramiEnergy.Compatible (localBeltrami s rho) := by
  intro i j k l p hp hq
  exact normalized_covariance _ _ _ _ _ (ne_of_gt (hpos j l ⟨p,hq⟩))
    (FrameChange.multiplier_ne_zero i j k l p hp hq)
    (H0RegularSectionCoefficients.coefficientAt_overlap s i j k l p hp hq)
    (hr i j k l p hp hq)

theorem localBeltrami_measurable (s : RegularTensorSection)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hm : ∀ i k, Measurable (rho i k)) (i : Bool) (k : Kind) :
    Measurable (localBeltrami s rho i k) := by
  have hc : Continuous (fun p : FrameRegularity.Patch i k => coefficientAt s i k p) :=
    (H0RegularSectionCoefficients.coefficientAt_regular_on s i k).continuousOn.restrict
  exact hc.star.measurable.div (Complex.measurable_ofReal.comp (hm i k))

theorem selected_measurable (s : RegularTensorSection) (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hm : ∀ i k, Measurable (rho i k)) :
    Measurable (BeltramiEnergy.selected C (localBeltrami s rho)) :=
  BeltramiEnergy.selected_measurable C _ (localBeltrami_measurable s rho hm)

theorem selected_norm_in_chart (s : RegularTensorSection) (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p, 0<rho i k p) (i : Bool) (k : Kind) (p : Space)
    (hp : p∈(chart i k).source) :
    ‖BeltramiEnergy.selected C (localBeltrami s rho) p‖ =
      ‖coefficientAt s i k p‖/rho i k ⟨p,hp⟩ := by
  rw [BeltramiEnergy.selected_norm_in_chart C _ (localBeltrami_compatible s rho hr hpos) i k p hp]
  simp only [localBeltrami,norm_div,norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (hpos i k ⟨p,hp⟩)]

/-- The total zero extension is used only on genuine parameter domains. -/
def recoveredParameter (s : RegularTensorSection)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (i : Bool) (k : Kind) (w : ℂ) : ℂ := by
  classical
  exact if hw : w∈parameters k then
    let p : FrameRegularity.Patch i k := ⟨(chart i k).symm w,(chart i k).map_target (by rw [chart_target]; exact hw)⟩
    (rho i k p:ℂ)*conj (localBeltrami s rho i k p)
  else 0

theorem recoveredParameter_on (s : RegularTensorSection)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hpos : ∀ i k p,0<rho i k p)
    (i : Bool) (k : Kind) (w : ℂ) (hw : w∈parameters k) :
    recoveredParameter s rho i k w=H0RegularSectionCoefficients.parameterCoefficient s i k w := by
  simp only [recoveredParameter,dif_pos hw,H0RegularSectionCoefficients.parameterCoefficient]
  exact localBeltrami_recovery s rho i k _ (ne_of_gt (hpos _ _ _))

theorem recoveredParameter_holomorphic (s : RegularTensorSection)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hpos : ∀ i k p,0<rho i k p)
    (i : Bool) (k : Kind) : DifferentiableOn ℂ (recoveredParameter s rho i k) (parameters k) := by
  apply (H0RegularSectionCoefficients.parameterCoefficient_holomorphic s i k).congr
  intro w hw
  exact recoveredParameter_on s rho hpos i k w hw

/-- Restrict the genuine complex regularity using the SAME original charts. -/
theorem complex_map_real {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {f : ℂ → M} {u : ℂ} (hf : ContMDiffAt Ic Ic ω f u) : ContMDiffAt Ir Ir ω f u := by
  have h := (contMDiffAt_iff_target.mp hf).2.contDiffAt.restrict_scalars ℝ
  apply contMDiffAt_iff_target.mpr
  exact ⟨hf.continuousAt,h.contMDiffAt⟩

/-- Both tensor arguments are the actual complex differential of the map. -/
def pullCoefficient (s : RegularTensorSection) (f : ℂ → Space) (u : ℂ) : ℂ :=
  s (f u) (mfderiv Ic Ic f u (1:ℂ)) (mfderiv Ic Ic f u (1:ℂ))

theorem coordinates_derivative (f : ℂ → Space) (u : ℂ)
    (hf : MDifferentiableAt Ic Ic f u) (i : Bool) (k : Kind)
    (hp : f u∈(chart i k).source) :
    H0ComplexChartTensors.coordinates i k (f u) hp (mfderiv Ic Ic f u (1:ℂ)) =
      deriv ((chart i k) ∘ f) u := by
  have h := mfderiv_comp_apply_of_eq u
    ((mdifferentiable_of_mem_atlas (I := Ic) (chart_mem i k)).mdifferentiableAt hp) hf rfl (1:ℂ)
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℂ ((chart i k) ∘ f) u (1:ℂ) =
    H0ComplexChartTensors.coordinates i k (f u) hp (mfderiv Ic Ic f u (1:ℂ)) at h
  rw [fderiv_eq_deriv_mul,mul_one] at h
  exact h.symm

theorem pullCoefficient_chart (s : RegularTensorSection) (f : ℂ → Space) (u : ℂ)
    (hf : MDifferentiableAt Ic Ic f u) (i : Bool) (k : Kind)
    (hp : f u∈(chart i k).source) :
    pullCoefficient s f u=coefficientAt s i k (f u)*(deriv ((chart i k) ∘ f) u)^2 := by
  unfold pullCoefficient
  rw [H0ComplexContinuous.arbitrary_continuous_reconstruct i k (f u) hp]
  rw [coordinates_derivative f u hf i k hp]
  simp only [coefficientAt,H0ComplexTangentCoordinates.tangentTriv_inverse i k (f u) hp (1:ℂ),pow_two,mul_assoc]

theorem pullCoefficient_holomorphic (s : RegularTensorSection) (f : ℂ → Space) (D : Set ℂ)
    (hD : IsOpen D) (hf : ContMDiffOn Ic Ic ω f D) :
    DifferentiableOn ℂ (pullCoefficient s f) D := by
  intro u hu
  have hfu := hf.contMDiffAt (hD.mem_nhds hu)
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (f u)
  have hc : ContMDiffAt Ic Ic ω (coefficientAt s i k) (f u) :=
    (H0RegularSectionCoefficients.coefficientAt_regular_on s i k).contMDiffAt
      ((chart i k).open_source.mem_nhds hp)
  have ht : ContMDiffAt Ic Ic ω (chart i k) (f u) :=
    (contMDiffOn_of_mem_maximalAtlas (I := Ic) (n := ω)
      (StructureGroupoid.subset_maximalAtlas _ (chart_mem i k))).contMDiffAt
      ((chart i k).open_source.mem_nhds hp)
  have ha := (hc.comp u hfu).contDiffAt.analyticAt
  have hb := (ht.comp u hfu).contDiffAt.analyticAt.deriv
  apply ((ha.mul (hb.pow 2)).differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hD.mem_nhds hu,hfu.continuousAt.preimage_mem_nhds
    ((chart i k).open_source.mem_nhds hp)] with v hv hvp
  exact pullCoefficient_chart s f v
    ((hf.contMDiffAt (hD.mem_nhds hv)).mdifferentiableAt (by simp)) i k hvp

theorem pullCoefficient_germ (s : RegularTensorSection) (f g : ℂ → Space) (u : ℂ)
    (hf : MDifferentiableAt Ic Ic f u) (he : f =ᶠ[𝓝 u] g) :
    pullCoefficient s f u=pullCoefficient s g u := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (f u)
  have hg : MDifferentiableAt Ic Ic g u := he.mdifferentiableAt_iff.mp hf
  have hp' : g u∈(chart i k).source := by rw [← he.eq_of_nhds];exact hp
  rw [pullCoefficient_chart s f u hf i k hp,pullCoefficient_chart s g u hg i k hp']
  have ht : ((chart i k) ∘ f) =ᶠ[𝓝 u] ((chart i k) ∘ g) :=
    he.mono (fun _ h => congrArg (chart i k) h)
  rw [he.eq_of_nhds,ht.deriv_eq]

theorem pullCoefficient_comp (s : RegularTensorSection) (f : ℂ → Space) (g : ℂ → ℂ)
    (u : ℂ) (hf : MDifferentiableAt Ic Ic f (g u)) (hg : DifferentiableAt ℂ g u) :
    pullCoefficient s (f ∘ g) u=pullCoefficient s f (g u)*(deriv g u)^2 := by
  have h := mfderiv_comp_apply_of_eq u hf hg.mdifferentiableAt rfl (1:ℂ)
  rw [mfderiv_eq_fderiv (f := g)] at h
  change mfderiv Ic Ic (f ∘ g) u (1:ℂ) =
    mfderiv Ic Ic f (g u) (fderiv ℂ g u (1:ℂ)) at h
  rw [fderiv_eq_deriv_mul,mul_one] at h
  unfold pullCoefficient
  rw [h]
  have ha : mfderiv Ic Ic f (g u) (deriv g u) =
      (deriv g u) • mfderiv Ic Ic f (g u) (1:ℂ) := by
    simpa only [smul_eq_mul,mul_one] using (mfderiv Ic Ic f (g u)).map_smul (deriv g u) (1:ℂ)
  rw [ha]
  let v : TangentSpace Ic (f (g u)) := mfderiv Ic Ic f (g u) (1:ℂ)
  change s (f (g u)) ((deriv g u) • v) ((deriv g u) • v)=
    s (f (g u)) v v*(deriv g u)^2
  rw [(s (f (g u))).map_smul (deriv g u) v]
  change (deriv g u) • (s (f (g u)) v ((deriv g u) • v)) = _
  rw [(s (f (g u)) v).map_smul (deriv g u) v]
  simp only [smul_eq_mul]
  ring

/-- Actual cover on the genuine upper-half-plane; values elsewhere are totalized. -/
def coverMap (pr : ℍ → Space) (w : ℂ) : Space := pr (UpperHalfPlane.ofComplex w)

theorem coverMap_complex_at (pr : ℍ → Space) (hpr : ContMDiff Ic Ic ω pr)
    (w : ℂ) (hw : 0<w.im) : ContMDiffAt Ic Ic ω (coverMap pr) w :=
  hpr.contMDiffAt.comp w (UpperHalfPlane.contMDiffAt_ofComplex (n := ω) hw)

/-- Complex compatibility is an explicit geometric input, not inferred from real isometry. -/
theorem cover_real_at (pr : ℍ → Space) (hpr : ContMDiff Ic Ic ω pr) (w : ℍ) :
    ContMDiffAt Ir Ir ω pr w := by
  have hc := complex_map_real (coverMap_complex_at pr hpr (w:ℂ) w.im_pos)
  have hh := hc.comp w (Bolza.ThinPartFermiCovering.coe_analytic w)
  simpa only [coverMap,Function.comp_def,UpperHalfPlane.ofComplex_apply] using hh

/-- This uses the actual section and actual complex derivative in BOTH entries. -/
def upstairsQuadratic (s : RegularTensorSection) (pr : ℍ → Space) (w : ℂ) : ℂ :=
  pullCoefficient s (coverMap pr) w

def diskQuadratic (s : RegularTensorSection) (pr : ℍ → Space) (z : ℍ) (u : ℂ) : ℂ :=
  pullCoefficient s (pr ∘ fromDisk z) u

/-- The actual curvature-minus-one upper-half-plane density is 1/(Im w)^2. -/
def upstairsBeltrami (s : RegularTensorSection) (pr : ℍ → Space) (w : ℍ) : ℂ :=
  conj (upstairsQuadratic s pr (w:ℂ))*((w.im^2:ℝ):ℂ)

theorem upstairs_holomorphic (s : RegularTensorSection) (pr : ℍ → Space)
    (hpr : ContMDiff Ic Ic ω pr) :
    DifferentiableOn ℂ (upstairsQuadratic s pr) {w : ℂ | 0<w.im} := by
  apply pullCoefficient_holomorphic s (coverMap pr) _ (isOpen_lt continuous_const Complex.continuous_im)
  intro w hw
  exact (coverMap_complex_at pr hpr w hw).contMDiffWithinAt

theorem disk_holomorphic (s : RegularTensorSection) (pr : ℍ → Space)
    (hpr : ContMDiff Ic Ic ω pr) (z : ℍ) :
    DifferentiableOn ℂ (diskQuadratic s pr z) (ball (0:ℂ) 1) := by
  apply pullCoefficient_holomorphic s (pr ∘ fromDisk z) _ isOpen_ball
  intro u hu
  exact (hpr.contMDiffAt.comp u (fromDisk_analyticAt z u
    (by simpa only [mem_ball,dist_zero_right] using hu))).contMDiffWithinAt

theorem disk_quadratic_square (s : RegularTensorSection) (pr : ℍ → Space)
    (hpr : ContMDiff Ic Ic ω pr) (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    diskQuadratic s pr z u=upstairsQuadratic s pr (fromDisk z u)*
      (((z:ℂ)-conj (z:ℂ))/(1-u)^2)^2 := by
  have he : (pr ∘ fromDisk z) =ᶠ[𝓝 u] (coverMap pr ∘ inverseExpr z) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with v hv
    exact congrArg pr (fromDisk_ofComplex z v hv)
  calc
    _=pullCoefficient s (coverMap pr ∘ inverseExpr z) u :=
      pullCoefficient_germ s _ _ u
        ((hpr.contMDiffAt.comp u (fromDisk_analyticAt z u hu)).mdifferentiableAt (by simp)) he
    _=upstairsQuadratic s pr (inverseExpr z u)*(((z:ℂ)-conj (z:ℂ))/(1-u)^2)^2 := by
      rw [pullCoefficient_comp s (coverMap pr) (inverseExpr z) u
        ((coverMap_complex_at pr hpr _ (inverseExpr_pos z u hu)).mdifferentiableAt (by simp))
        (WPDiskVolume.inverseExpr_hasDerivAt z u hu).differentiableAt,
        (WPDiskVolume.inverseExpr_hasDerivAt z u hu).deriv]
      rfl
    _=_ := by rw [fromDisk_coe z u hu]

theorem coefficient_eq_div (q : ℂ → ℂ) (u : ℂ) :
    WPDiskMeanValue.coefficient q u=conj (q u)/(WPDiskMeanValue.density u:ℂ) := by
  have hi : (WPDiskMeanValue.density u:ℂ)⁻¹=
      (((1-‖u‖^2)^2/4:ℝ):ℂ) := by
    simp only [WPDiskMeanValue.density,Complex.ofReal_div,inv_div]
  rw [div_eq_mul_inv,hi]
  rfl

theorem disk_coefficient_phase (s : RegularTensorSection) (pr : ℍ → Space)
    (hpr : ContMDiff Ic Ic ω pr) (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    WPDiskMeanValue.coefficient (diskQuadratic s pr z) u=
      (conj (((z:ℂ)-conj (z:ℂ))/(1-u)^2)/(((z:ℂ)-conj (z:ℂ))/(1-u)^2))*
        upstairsBeltrami s pr (fromDisk z u) := by
  let w := fromDisk z u
  let a := ((z:ℂ)-conj (z:ℂ))/(1-u)^2
  have hd : (1/w.im^2)*‖a‖^2=WPDiskMeanValue.density u := by
    have h := WPDiskVolume.cayley_density z u hu
    rw [Complex.normSq_eq_norm_sq] at h
    simpa only [a,w,div_eq_mul_inv,mul_comm,one_mul] using h
  rw [coefficient_eq_div,disk_quadratic_square s pr hpr z u hu]
  change conj (upstairsQuadratic s pr (w:ℂ)*a^2)/(WPDiskMeanValue.density u:ℂ)=
    (conj a/a)*upstairsBeltrami s pr w
  rw [← hd,normalized_pullback _ a (1/w.im^2)
    (one_div_ne_zero (pow_ne_zero 2 (ne_of_gt w.im_pos)))
    (WPDiskVolume.inverseExpr_deriv_ne z u hu)]
  congr 1
  unfold upstairsBeltrami
  simp only [Complex.ofReal_div,Complex.ofReal_one,div_div_eq_mul_div,div_one]

theorem disk_norm_upstairs (s : RegularTensorSection) (pr : ℍ → Space)
    (hpr : ContMDiff Ic Ic ω pr) (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    ‖WPDiskMeanValue.coefficient (diskQuadratic s pr z) u‖=
      ‖upstairsBeltrami s pr (fromDisk z u)‖ := by
  rw [disk_coefficient_phase s pr hpr z u hu,norm_mul,
    phase_norm _ (WPDiskVolume.inverseExpr_deriv_ne z u hu),one_mul]

theorem cayley_phase_zero (z : ℍ) :
    conj (((z:ℂ)-conj (z:ℂ))/(1-(0:ℂ))^2)/(((z:ℂ)-conj (z:ℂ))/(1-(0:ℂ))^2)= -1 := by
  have hd := WPDiskVolume.inverseExpr_deriv_ne z (0:ℂ) (by norm_num)
  simp only [sub_zero,one_pow,div_one] at hd ⊢
  have hc : conj ((z:ℂ)-conj (z:ℂ)) = -((z:ℂ)-conj (z:ℂ)) := by
    simp only [map_sub,Complex.conj_conj]
    ring
  rw [hc,neg_div,div_self hd]

theorem disk_coefficient_zero (s : RegularTensorSection) (pr : ℍ → Space)
    (hpr : ContMDiff Ic Ic ω pr) (z : ℍ) :
    WPDiskMeanValue.coefficient (diskQuadratic s pr z) 0= -upstairsBeltrami s pr z := by
  simpa only [cayley_phase_zero,fromDisk_zero,neg_one_mul] using
    disk_coefficient_phase s pr hpr z 0 (by norm_num)

theorem real_coordinates_derivative (f : ℂ → Space) (u : ℂ)
    (hf : ContMDiffAt Ic Ic ω f u) (i : Bool) (k : Kind)
    (hp : f u∈(chart i k).source) :
    LocalConformalFrame.coordinates i k (f u) hp (mfderiv Ir Ir f u (1:ℂ)) =
      deriv ((chart i k) ∘ f) u := by
  have ht : ContMDiffAt Ic Ic ω (chart i k) (f u) :=
    (contMDiffOn_of_mem_maximalAtlas (I := Ic) (n := ω)
      (StructureGroupoid.subset_maximalAtlas _ (chart_mem i k))).contMDiffAt
      ((chart i k).open_source.mem_nhds hp)
  have hd : DifferentiableAt ℂ ((chart i k) ∘ f) u :=
    (ht.comp u hf).contDiffAt.differentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq u
    ((mdifferentiable_of_mem_atlas (I := Ir) (chart_mem i k)).mdifferentiableAt hp)
    ((complex_map_real hf).mdifferentiableAt (by simp)) rfl (1:ℂ)
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ ((chart i k) ∘ f) u (1:ℂ) =
    LocalConformalFrame.coordinates i k (f u) hp (mfderiv Ir Ir f u (1:ℂ)) at h
  rw [hd.fderiv_restrictScalars ℝ] at h
  change fderiv ℂ ((chart i k) ∘ f) u (1:ℂ) =
    LocalConformalFrame.coordinates i k (f u) hp (mfderiv Ir Ir f u (1:ℂ)) at h
  rw [fderiv_eq_deriv_mul,mul_one] at h
  exact h.symm

/-- The same installed original metric and actual real differential give the disk law. -/
theorem disk_real_metric
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (pr : ℍ → Space) (hpr : ContMDiff Ic Ic ω pr)
    (hg : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr z)
      (mfderiv Ir Ir pr z v) (mfderiv Ir Ir pr z w)=
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))
    (z : ℍ) (u v w : ℂ) (hu : ‖u‖<1) :
    g0.g.inner (pr (fromDisk z u))
      (mfderiv Ir Ir (pr ∘ fromDisk z) u v) (mfderiv Ir Ir (pr ∘ fromDisk z) u w)=
      WPDiskMeanValue.density u*(v.re*w.re+v.im*w.im) := by
  have hc (t : ℂ) : mfderiv Ir Ir (pr ∘ fromDisk z) u t=
      mfderiv Ir Ir pr (fromDisk z u) (mfderiv Ir Ir (fromDisk z) u t) :=
    mfderiv_comp_apply_of_eq u ((cover_real_at pr hpr _).mdifferentiableAt (by simp))
      ((WPDiskVolume.fromDisk_real_analyticAt z u hu).mdifferentiableAt (by simp)) rfl t
  rw [hc v,hc w]
  exact (hg (fromDisk z u) _ _).trans (WPDiskVolume.cayley_metric z u v w hu)

/-- This is DERIVED from the actual conformal hbase and cover isometry. -/
theorem disk_chart_density (C : MeasurableFrame.Cover)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (pr : ℍ → Space) (hpr : ContMDiff Ic Ic ω pr)
    (hg : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr z)
      (mfderiv Ir Ir pr z v) (mfderiv Ir Ir pr z w)=
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))
    (z : ℍ) (u : ℂ) (hu : ‖u‖<1) (i : Bool) (k : Kind)
    (hp : pr (fromDisk z u)∈(chart i k).source) :
    rho i k ⟨pr (fromDisk z u),hp⟩ * ‖deriv ((chart i k) ∘ pr ∘ fromDisk z) u‖^2=
      WPDiskMeanValue.density u := by
  have h := disk_real_metric g0 pr hpr hg z u (1:ℂ) (1:ℂ) hu
  have hf := hpr.contMDiffAt.comp u (fromDisk_analyticAt z u hu)
  rw [hbase,FrameChange.assembledMetric_in_chart C rho hr i k _ hp,
    LocalConformalFrame.metric_apply] at h
  have hh : LocalConformalFrame.coordinates i k (pr (fromDisk z u)) hp
      (mfderiv Ir Ir (pr ∘ fromDisk z) u (1:ℂ)) =
        deriv ((chart i k) ∘ pr ∘ fromDisk z) u :=
    real_coordinates_derivative (pr ∘ fromDisk z) u hf i k hp
  rw [hh] at h
  simpa only [real_inner_self_eq_norm_sq,Complex.one_re,Complex.one_im,
    one_mul,mul_zero,add_zero,mul_one] using h

theorem disk_norm_native (s : RegularTensorSection) (C : MeasurableFrame.Cover)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p,0<rho i k p)
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (pr : ℍ → Space) (hpr : ContMDiff Ic Ic ω pr)
    (hg : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr z)
      (mfderiv Ir Ir pr z v) (mfderiv Ir Ir pr z w)=
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))
    (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    ‖WPDiskMeanValue.coefficient (diskQuadratic s pr z) u‖=
      ‖BeltramiEnergy.selected C (localBeltrami s rho) (pr (fromDisk z u))‖ := by
  let f := pr ∘ fromDisk z
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (f u)
  have hf : ContMDiffAt Ic Ic ω f u := hpr.contMDiffAt.comp u (fromDisk_analyticAt z u hu)
  have hd : rho i k ⟨f u,hp⟩ * ‖deriv ((chart i k) ∘ f) u‖^2=WPDiskMeanValue.density u := by
    exact disk_chart_density C rho hr g0 hbase pr hpr hg z u hu i k hp
  have ha : deriv ((chart i k) ∘ f) u ≠ 0 := by
    intro he
    have hz : 0<WPDiskMeanValue.density u := by
      unfold WPDiskMeanValue.density
      have hn := norm_nonneg u
      exact div_pos (by norm_num) (sq_pos_of_ne_zero (by nlinarith))
    change rho i k ⟨f u,hp⟩ * ‖deriv ((chart i k) ∘ f) u‖^2=WPDiskMeanValue.density u at hd
    rw [he,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] at hd
    linarith
  have hs : ‖BeltramiEnergy.selected C (localBeltrami s rho) (pr (fromDisk z u))‖ =
      ‖localBeltrami s rho i k ⟨f u,hp⟩‖ :=
    BeltramiEnergy.selected_norm_in_chart C _ (localBeltrami_compatible s rho hr hpos) i k _ hp
  rw [hs,coefficient_eq_div]
  change ‖conj (pullCoefficient s f u)/(WPDiskMeanValue.density u:ℂ)‖=
    ‖conj (coefficientAt s i k (f u))/(rho i k ⟨f u,hp⟩:ℂ)‖
  rw [pullCoefficient_chart s f u (hf.mdifferentiableAt (by simp)) i k hp,← hd]
  exact norm_normalized_pullback _ _ _ (hpos i k ⟨f u,hp⟩) ha

end Bolza.WPDiskHarmonicPullback

run_cmd do
  for n in [
      ``Bolza.WPDiskHarmonicPullback.coefficient_recovery,
      ``Bolza.WPDiskHarmonicPullback.normalized_covariance,
      ``Bolza.WPDiskHarmonicPullback.normalized_pullback,
      ``Bolza.WPDiskHarmonicPullback.phase_norm,
      ``Bolza.WPDiskHarmonicPullback.norm_normalized_pullback,
      ``Bolza.WPDiskHarmonicPullback.localBeltrami,
      ``Bolza.WPDiskHarmonicPullback.localBeltrami_recovery,
      ``Bolza.WPDiskHarmonicPullback.localBeltrami_compatible,
      ``Bolza.WPDiskHarmonicPullback.localBeltrami_measurable,
      ``Bolza.WPDiskHarmonicPullback.selected_measurable,
      ``Bolza.WPDiskHarmonicPullback.selected_norm_in_chart,
      ``Bolza.WPDiskHarmonicPullback.recoveredParameter,
      ``Bolza.WPDiskHarmonicPullback.recoveredParameter_on,
      ``Bolza.WPDiskHarmonicPullback.recoveredParameter_holomorphic,
      ``Bolza.WPDiskHarmonicPullback.complex_map_real,
      ``Bolza.WPDiskHarmonicPullback.pullCoefficient,
      ``Bolza.WPDiskHarmonicPullback.coordinates_derivative,
      ``Bolza.WPDiskHarmonicPullback.pullCoefficient_chart,
      ``Bolza.WPDiskHarmonicPullback.pullCoefficient_holomorphic,
      ``Bolza.WPDiskHarmonicPullback.pullCoefficient_germ,
      ``Bolza.WPDiskHarmonicPullback.pullCoefficient_comp,
      ``Bolza.WPDiskHarmonicPullback.coverMap,
      ``Bolza.WPDiskHarmonicPullback.coverMap_complex_at,
      ``Bolza.WPDiskHarmonicPullback.cover_real_at,
      ``Bolza.WPDiskHarmonicPullback.upstairsQuadratic,
      ``Bolza.WPDiskHarmonicPullback.diskQuadratic,
      ``Bolza.WPDiskHarmonicPullback.upstairsBeltrami,
      ``Bolza.WPDiskHarmonicPullback.upstairs_holomorphic,
      ``Bolza.WPDiskHarmonicPullback.disk_holomorphic,
      ``Bolza.WPDiskHarmonicPullback.disk_quadratic_square,
      ``Bolza.WPDiskHarmonicPullback.coefficient_eq_div,
      ``Bolza.WPDiskHarmonicPullback.disk_coefficient_phase,
      ``Bolza.WPDiskHarmonicPullback.disk_norm_upstairs,
      ``Bolza.WPDiskHarmonicPullback.cayley_phase_zero,
      ``Bolza.WPDiskHarmonicPullback.disk_coefficient_zero,
      ``Bolza.WPDiskHarmonicPullback.real_coordinates_derivative,
      ``Bolza.WPDiskHarmonicPullback.disk_real_metric,
      ``Bolza.WPDiskHarmonicPullback.disk_chart_density,
      ``Bolza.WPDiskHarmonicPullback.disk_norm_native] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPDiskHarmonicPullback.coefficient_recovery
#print axioms Bolza.WPDiskHarmonicPullback.coefficient_recovery
#print Bolza.WPDiskHarmonicPullback.normalized_covariance
#print axioms Bolza.WPDiskHarmonicPullback.normalized_covariance
#print Bolza.WPDiskHarmonicPullback.normalized_pullback
#print axioms Bolza.WPDiskHarmonicPullback.normalized_pullback
#print Bolza.WPDiskHarmonicPullback.phase_norm
#print axioms Bolza.WPDiskHarmonicPullback.phase_norm
#print Bolza.WPDiskHarmonicPullback.norm_normalized_pullback
#print axioms Bolza.WPDiskHarmonicPullback.norm_normalized_pullback
#print Bolza.WPDiskHarmonicPullback.localBeltrami
#print axioms Bolza.WPDiskHarmonicPullback.localBeltrami
#print Bolza.WPDiskHarmonicPullback.localBeltrami_recovery
#print axioms Bolza.WPDiskHarmonicPullback.localBeltrami_recovery
#print Bolza.WPDiskHarmonicPullback.localBeltrami_compatible
#print axioms Bolza.WPDiskHarmonicPullback.localBeltrami_compatible
#print Bolza.WPDiskHarmonicPullback.localBeltrami_measurable
#print axioms Bolza.WPDiskHarmonicPullback.localBeltrami_measurable
#print Bolza.WPDiskHarmonicPullback.selected_measurable
#print axioms Bolza.WPDiskHarmonicPullback.selected_measurable
#print Bolza.WPDiskHarmonicPullback.selected_norm_in_chart
#print axioms Bolza.WPDiskHarmonicPullback.selected_norm_in_chart
#print Bolza.WPDiskHarmonicPullback.recoveredParameter
#print axioms Bolza.WPDiskHarmonicPullback.recoveredParameter
#print Bolza.WPDiskHarmonicPullback.recoveredParameter_on
#print axioms Bolza.WPDiskHarmonicPullback.recoveredParameter_on
#print Bolza.WPDiskHarmonicPullback.recoveredParameter_holomorphic
#print axioms Bolza.WPDiskHarmonicPullback.recoveredParameter_holomorphic
#print Bolza.WPDiskHarmonicPullback.complex_map_real
#print axioms Bolza.WPDiskHarmonicPullback.complex_map_real
#print Bolza.WPDiskHarmonicPullback.pullCoefficient
#print axioms Bolza.WPDiskHarmonicPullback.pullCoefficient
#print Bolza.WPDiskHarmonicPullback.coordinates_derivative
#print axioms Bolza.WPDiskHarmonicPullback.coordinates_derivative
#print Bolza.WPDiskHarmonicPullback.pullCoefficient_chart
#print axioms Bolza.WPDiskHarmonicPullback.pullCoefficient_chart
#print Bolza.WPDiskHarmonicPullback.pullCoefficient_holomorphic
#print axioms Bolza.WPDiskHarmonicPullback.pullCoefficient_holomorphic
#print Bolza.WPDiskHarmonicPullback.pullCoefficient_germ
#print axioms Bolza.WPDiskHarmonicPullback.pullCoefficient_germ
#print Bolza.WPDiskHarmonicPullback.pullCoefficient_comp
#print axioms Bolza.WPDiskHarmonicPullback.pullCoefficient_comp
#print Bolza.WPDiskHarmonicPullback.coverMap
#print axioms Bolza.WPDiskHarmonicPullback.coverMap
#print Bolza.WPDiskHarmonicPullback.coverMap_complex_at
#print axioms Bolza.WPDiskHarmonicPullback.coverMap_complex_at
#print Bolza.WPDiskHarmonicPullback.cover_real_at
#print axioms Bolza.WPDiskHarmonicPullback.cover_real_at
#print Bolza.WPDiskHarmonicPullback.upstairsQuadratic
#print axioms Bolza.WPDiskHarmonicPullback.upstairsQuadratic
#print Bolza.WPDiskHarmonicPullback.diskQuadratic
#print axioms Bolza.WPDiskHarmonicPullback.diskQuadratic
#print Bolza.WPDiskHarmonicPullback.upstairsBeltrami
#print axioms Bolza.WPDiskHarmonicPullback.upstairsBeltrami
#print Bolza.WPDiskHarmonicPullback.upstairs_holomorphic
#print axioms Bolza.WPDiskHarmonicPullback.upstairs_holomorphic
#print Bolza.WPDiskHarmonicPullback.disk_holomorphic
#print axioms Bolza.WPDiskHarmonicPullback.disk_holomorphic
#print Bolza.WPDiskHarmonicPullback.disk_quadratic_square
#print axioms Bolza.WPDiskHarmonicPullback.disk_quadratic_square
#print Bolza.WPDiskHarmonicPullback.coefficient_eq_div
#print axioms Bolza.WPDiskHarmonicPullback.coefficient_eq_div
#print Bolza.WPDiskHarmonicPullback.disk_coefficient_phase
#print axioms Bolza.WPDiskHarmonicPullback.disk_coefficient_phase
#print Bolza.WPDiskHarmonicPullback.disk_norm_upstairs
#print axioms Bolza.WPDiskHarmonicPullback.disk_norm_upstairs
#print Bolza.WPDiskHarmonicPullback.cayley_phase_zero
#print axioms Bolza.WPDiskHarmonicPullback.cayley_phase_zero
#print Bolza.WPDiskHarmonicPullback.disk_coefficient_zero
#print axioms Bolza.WPDiskHarmonicPullback.disk_coefficient_zero
#print Bolza.WPDiskHarmonicPullback.real_coordinates_derivative
#print axioms Bolza.WPDiskHarmonicPullback.real_coordinates_derivative
#print Bolza.WPDiskHarmonicPullback.disk_real_metric
#print axioms Bolza.WPDiskHarmonicPullback.disk_real_metric
#print Bolza.WPDiskHarmonicPullback.disk_chart_density
#print axioms Bolza.WPDiskHarmonicPullback.disk_chart_density
#print Bolza.WPDiskHarmonicPullback.disk_norm_native
#print axioms Bolza.WPDiskHarmonicPullback.disk_norm_native
