/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexWholeUnitDenominator

/-! A fixed rational source rectangle admitted without Gamma radius budgets.
Complex ellipse thickness and residual sup bounds remain qualitative. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexFixedRectangle
open Set Topology Filter Complex
open ThinPartVertexDensityFactor (z zs A B zeta zetas)
open ThinPartComplexVertex (ofReal)
open ThinPartEllipseDomain (ellipse minor)
open ThinPartVertexEllipseNeighborhood (densityDomain densityDomain_open exists_product_ellipse)
local notation "CP" => ℂ × ℂ

/-- The real source norm estimate does not require any Gamma-dependent radius. -/
theorem source_norm_le_abs (p : ThinPartFermi.Plane) (ht : p.2∈Icc 0 (Real.pi/4)) :
    Real.cos p.2≠0 ∧ ‖z (ofReal p)‖≤|p.1| := by
  have hpi := Real.pi_pos
  have hc : 1/2≤Real.cos p.2 := by
    have hm := Real.antitoneOn_cos ⟨ht.1,by linarith [ht.2]⟩
      (show Real.pi/3∈Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos]) (by linarith [ht.2])
    simpa only [Real.cos_pi_div_three] using hm
  have hcpos : 0<Real.cos p.2 := by linarith
  have hn := ThinPartGnomonicJacobian.H_pos (ThinPartGnomonicJacobian.polarPlane p)
  have hn1 : 1≤ThinPartGnomonicJacobian.H (ThinPartGnomonicJacobian.polarPlane p) := by
    have he := ThinPartGnomonicJacobian.H_sq (ThinPartGnomonicJacobian.polarPlane p)
    nlinarith [sq_nonneg (ThinPartGnomonicJacobian.polarPlane p).1,
      sq_nonneg (ThinPartGnomonicJacobian.polarPlane p).2]
  refine ⟨hcpos.ne',?_⟩
  rw [ThinPartVertexSmallDisk.source_norm p hcpos.ne',ThinPartVertexRealDensity.realR,
    abs_div,abs_div,abs_of_pos hcpos,
    abs_of_pos (by linarith : 0<ThinPartGnomonicJacobian.H (ThinPartGnomonicJacobian.polarPlane p)+1),div_div]
  apply (div_le_iff₀ (mul_pos hcpos (by linarith))).2
  have hd : 1≤Real.cos p.2*(ThinPartGnomonicJacobian.H (ThinPartGnomonicJacobian.polarPlane p)+1) := by nlinarith
  nlinarith [abs_nonneg p.1]

theorem rectangle_inclusion (p : ThinPartFermi.Plane) (hs : |p.1|≤1/10)
    (ht : p.2∈Icc 0 (Real.pi/4)) : Real.cos p.2≠0 ∧ ‖z (ofReal p)‖≤1/10 :=
  ⟨(source_norm_le_abs p ht).1,(source_norm_le_abs p ht).2.trans hs⟩

/-- Literal rational geometry gives all exclusions and strict unit argument slack. -/
theorem disk_conditions (p : ThinPartFermi.Plane) (hp : ‖z (ofReal p)‖≤1/10) :
    A (z (ofReal p))≠0 ∧ B (z (ofReal p))≠0 ∧ z (ofReal p)^4≠1 ∧ ‖zeta (ofReal p)‖≤1/4 :=
  ⟨(ThinPartVertexSmallDisk.exclusions _ hp).1,(ThinPartVertexSmallDisk.exclusions _ hp).2.1,
    (ThinPartVertexSmallDisk.exclusions _ hp).2.2,ThinPartVertexSmallDisk.argument_bound _ hp⟩

theorem disk_denominator_lower (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hp : ‖z (ofReal p)‖≤1/10) :
    ThinPartVertexChartConstants.cA*(11/32)<ThinPartVertexRealDensity.realDenominator p := by
  obtain ⟨ha,hB,hz,ht⟩ := disk_conditions p hp
  exact ThinPartVertexWholeUnitDenominator.real_denominator_lower p hc
    (ThinPartVertexDensityFactor.g_ne _ ha hz) (by linarith)

theorem disk_density_pos (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hp : ‖z (ofReal p)‖≤1/10) : 0<(ThinPartVertexHypergeometric.density (ofReal p)).re := by
  obtain ⟨ha,hB,hz,ht⟩ := disk_conditions p hp
  exact ThinPartVertexWholeUnitDenominator.density_pos p hc ha hz hB (by linarith)

theorem disk_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : ThinPartFermi.Plane)
    (hc : Real.cos p.2≠0) (hp : ‖z (ofReal p)‖≤1/10) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (ofReal p) := by
  obtain ⟨ha,hB,hz,ht⟩ := disk_conditions p hp
  exact ThinPartVertexWholeUnitDenominator.finite_residual_analytic s coef a b c d i j k sigma p hc ha hz hB (by linarith)

theorem disk_density_analytic (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hp : ‖z (ofReal p)‖≤1/10) : AnalyticAt ℂ ThinPartVertexHypergeometric.density (ofReal p) := by
  obtain ⟨ha,hB,hz,ht⟩ := disk_conditions p hp
  have hs : ‖zs (ofReal p)‖≤1/10 := by
    simpa only [ThinPartVertexRealDensity.partners_conj,Complex.norm_conj] using hp
  have hAs := (ThinPartVertexSmallDisk.exclusions _ hs).1
  have hts : ‖zetas (ofReal p)‖≤1/4 := by
    simpa only [ThinPartVertexRealDensity.arguments_conj,Complex.norm_conj] using ht
  obtain ⟨hg,hcut⟩ := ThinPartVertexRealDensity.real_component_cuts p ha hz hB
  exact ThinPartVertexHypergeometric.density_analytic _ (ThinPartComplexVertex.ofReal_safe p hc)
    ha hAs hg hcut (by linarith) (by linarith)
    (ThinPartVertexWholeUnitDenominator.denominator_ne p hc ha hz (by linarith))

theorem rectangle_denominator_lower (p : ThinPartFermi.Plane) (hs : |p.1|≤1/10)
    (ht : p.2∈Icc 0 (Real.pi/4)) :
    ThinPartVertexChartConstants.cA*(11/32)<ThinPartVertexRealDensity.realDenominator p :=
  disk_denominator_lower p (rectangle_inclusion p hs ht).1 (rectangle_inclusion p hs ht).2

theorem rectangle_density_pos (p : ThinPartFermi.Plane) (hs : |p.1|≤1/10)
    (ht : p.2∈Icc 0 (Real.pi/4)) : 0<(ThinPartVertexHypergeometric.density (ofReal p)).re :=
  disk_density_pos p (rectangle_inclusion p hs ht).1 (rectangle_inclusion p hs ht).2

theorem rectangle_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : ThinPartFermi.Plane)
    (hs : |p.1|≤1/10) (ht : p.2∈Icc 0 (Real.pi/4)) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (ofReal p) :=
  disk_residual_analytic s coef a b c d i j k sigma p
    (rectangle_inclusion p hs ht).1 (rectangle_inclusion p hs ht).2

theorem rectangle_residual_integrable {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) :
    MeasureTheory.IntegrableOn (fun p : ThinPartFermi.Plane =>
      ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
        (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) (ofReal p))
      (Icc (-(1/10)) (1/10) ×ˢ Icc 0 (Real.pi/4)) := by
  have hr : Continuous (ofReal : ThinPartFermi.Plane → CP) := by unfold ThinPartComplexVertex.ofReal;fun_prop
  have hcont : ContinuousOn (fun p : ThinPartFermi.Plane =>
      ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
        (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) (ofReal p))
      (Icc (-(1/10)) (1/10) ×ˢ Icc 0 (Real.pi/4)) := by
    intro p hp
    exact ((rectangle_residual_analytic s coef a b c d i j k sigma p (abs_le.mpr hp.1) hp.2).continuousAt.comp
      hr.continuousAt).continuousWithinAt
  exact hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- Both previous clipped Gamma radii are contained; no strict increase is asserted. -/
theorem prior_radii_le : ThinPartVertexSmallDisk.diskRadius≤1/10 ∧
    ThinPartVertexUnitDenominator.diskRadius≤1/10 := ⟨min_le_left _ _,min_le_left _ _⟩

theorem nonvertex_model : z (ofReal (1/20,0))≠0 ∧
    ThinPartVertexChartConstants.cA*(11/32)<ThinPartVertexRealDensity.realDenominator (1/20,0) ∧
    0<(ThinPartVertexHypergeometric.density (ofReal (1/20,0))).re := by
  refine ⟨?_,rectangle_denominator_lower _ (by norm_num) ⟨le_rfl,by positivity⟩,
    rectangle_density_pos _ (by norm_num) ⟨le_rfl,by positivity⟩⟩
  apply norm_pos_iff.mp
  rw [ThinPartVertexSmallDisk.source_norm _ (by norm_num)]
  apply abs_pos.mpr
  unfold ThinPartVertexRealDensity.realR
  dsimp only
  apply div_ne_zero
  · norm_num
  · linarith [ThinPartGnomonicJacobian.H_pos (ThinPartGnomonicJacobian.polarPlane (1/20,0))]

theorem real_rectangle_subset : (Complex.ofReal '' Icc (-(1/10)) (1/10)) ×ˢ
    (Complex.ofReal '' Icc 0 (Real.pi/4)) ⊆ densityDomain := by
  rintro p ⟨⟨s,hs,he⟩,⟨theta,ht,hf⟩⟩
  have hp : p=ofReal (s,theta) := Prod.ext he.symm hf.symm
  rw [hp]
  have hi := rectangle_inclusion (s,theta) (abs_le.mpr hs) ht
  have hn := rectangle_density_pos (s,theta) (abs_le.mpr hs) ht
  refine ⟨ThinPartComplexVertex.ofReal_safe _ hi.1,disk_density_analytic _ hi.1 hi.2,?_⟩
  intro he
  rw [he,Complex.zero_re] at hn
  exact lt_irrefl _ hn

theorem exists_density_ellipse : ∃ rho : ℝ,1<rho ∧
    ellipse (-(1/10)) (1/10) rho ×ˢ ellipse 0 (Real.pi/4) rho ⊆ densityDomain :=
  exists_product_ellipse _ _ _ _ (by norm_num) (by positivity)
    densityDomain densityDomain_open real_rectangle_subset

theorem exists_common_residual_ellipse : ∃ rho : ℝ,1<rho ∧
    (let D := ellipse (-(1/10)) (1/10) rho ×ˢ ellipse 0 (Real.pi/4) rho
     D⊆ThinPartComplexVertex.safe ∧ AnalyticOnNhd ℂ ThinPartVertexHypergeometric.density D ∧
     (∀ p∈D,ThinPartVertexHypergeometric.density p≠0) ∧
     ∀ {ι : Type*} (s : Finset ι) (coef : ι → ℂ) (a b : ι → ℕ) (c d : ι → Fin 2)
       (i j k : Fin 3) (sigma : ℂ),AnalyticOnNhd ℂ
       (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
         (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) D) := by
  obtain ⟨rho,hr,hD⟩ := exists_density_ellipse
  refine ⟨rho,hr,?_,?_,?_,?_⟩
  · intro p hp;exact (hD hp).1
  · intro p hp;exact (hD hp).2.1
  · intro p hp;exact (hD hp).2.2
  · intro ι s coef a b c d i j k sigma
    exact ThinPartVertexResidualDensity.finite_residual_on s coef a b c d i j k _ sigma _
      (fun p hp => (hD hp).1) (fun p hp => (hD hp).2.1) (fun p hp => (hD hp).2.2)

/-- The actual full filled ellipse product used below. -/
def productDomain (rho : ℝ) : Set CP :=
  ellipse (-(1/10:ℝ)) (1/10:ℝ) rho ×ˢ
    ellipse 0 (Real.pi/4) rho

theorem product_compact (rho : ℝ) (hr : 1<rho) : IsCompact (productDomain rho) := by
  have hd : -(1/10:ℝ)<(1/10:ℝ) := by
    linarith [(by norm_num : (0:ℝ)<1/10)]
  have hp : (0:ℝ)<Real.pi/4 := by positivity
  exact (Metric.isCompact_of_isClosed_isBounded
    (ThinPartEllipseCorrection.ellipse_closed _ _ rho hd hr)
    (ThinPartEllipseCorrection.ellipse_bounded _ _ rho hd hr)).prod
    (Metric.isCompact_of_isClosed_isBounded
      (ThinPartEllipseCorrection.ellipse_closed _ _ rho hp hr)
      (ThinPartEllipseCorrection.ellipse_bounded _ _ rho hp hr))

/-- A genuine nonreal point lies in every strictly enlarged actual product. -/
theorem nonreal_model (rho : ℝ) (hr : 1<rho) :
    ∃ p∈productDomain rho,0<p.1.im := by
  let m := minor (-(1/10:ℝ)) (1/10:ℝ) rho
  have hm : 0<m := mul_pos (by linarith [(by norm_num : (0:ℝ)<1/10)])
    (sub_pos.mpr ((inv_lt_one₀ (by linarith : 0<rho)).mpr hr |>.trans hr))
  refine ⟨(I*(m:ℂ),(Real.pi/8:ℂ)),⟨?_,?_⟩,?_⟩
  · refine ⟨0,1,by norm_num,?_,?_⟩ <;> simp [m]
  · refine ⟨0,0,by norm_num,?_,?_⟩ <;> simp <;> ring
  · simpa using hm

/-- A true finite sup bound exists for each residual on the common full domain;
the same M controls the exact upper-angle endpoint correction. -/
theorem residual_control (rho : ℝ) (hr : 1<rho) (hD : productDomain rho⊆densityDomain)
    {ι : Type*} (s : Finset ι) (coef : ι → ℂ) (a b : ι → ℕ) (c d : ι → Fin 2)
    (i j k : Fin 3) (sigma : ℂ) :
    let F := ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)
    ∃ M : ℝ,0≤M ∧ (∀ p∈productDomain rho,‖F p‖≤M) ∧
      ∀ t : ℝ,|t-Real.pi/4|≤ThinPartEllipseEndpoint.margin 0 (Real.pi/4) rho →
      ‖(∫ x in (-(1/10:ℝ))..(1/10:ℝ),
          ∫ y in (0:ℝ)..t,F (x,y))-
        (∫ x in (-(1/10:ℝ))..(1/10:ℝ),
          ∫ y in (0:ℝ)..(Real.pi/4),F (x,y))‖≤
        |t-Real.pi/4| *((1/10:ℝ)-(-(1/10:ℝ)))*M := by
  dsimp only
  let F := ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
    (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)
  have hF : AnalyticOnNhd ℂ F (productDomain rho) :=
    ThinPartVertexResidualDensity.finite_residual_on s coef a b c d i j k _ sigma _
      (fun p hp => (hD hp).1) (fun p hp => (hD hp).2.1) (fun p hp => (hD hp).2.2)
  obtain ⟨M,hM⟩ := (product_compact rho hr).exists_bound_of_continuousOn hF.continuousOn
  have hb : ∀ p∈productDomain rho,‖F p‖≤max M 0 := fun p hp => (hM p hp).trans (le_max_left _ _)
  refine ⟨max M 0,le_max_right _ _,hb,?_⟩
  intro t ht
  have hd : -(1/10:ℝ)<(1/10:ℝ) := by
    linarith [(by norm_num : (0:ℝ)<1/10)]
  have hp : (0:ℝ)<Real.pi/4 := by positivity
  have hmix : (Complex.ofReal '' Icc (-(1/10:ℝ)) (1/10:ℝ)) ×ˢ
      ellipse 0 (Real.pi/4) rho⊆productDomain rho := by
    rintro p ⟨⟨x,hx,he⟩,hy⟩
    exact ⟨he ▸ ThinPartEllipseDomain.real_segment _ _ rho x hd hr hx,hy⟩
  exact ThinPartVertexResidualDensity.finite_residual_correction s coef a b c d i j k _ sigma
    _ _ _ _ rho t (max M 0) hd hp hr
    (fun p hp => (hD (hmix hp)).1) (fun p hp => (hD (hmix hp)).2.1)
    (fun p hp => (hD (hmix hp)).2.2)
    (fun x hx z hz => hb (x,z) ⟨ThinPartEllipseDomain.real_segment _ _ rho x hd hr hx,
      (ThinPartEllipseCorrection.ellipse_closed _ _ rho hp hr).frontier_subset hz⟩) ht

end Bolza.ThinPartVertexFixedRectangle
