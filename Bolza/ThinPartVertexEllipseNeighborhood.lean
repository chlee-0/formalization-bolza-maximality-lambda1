/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexSmallDisk

/-! Qualitative full product ellipses for the actual local density and all finite
residuals. No effective numerical radius is selected. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexEllipseNeighborhood
open Set Complex Filter Topology
open ThinPartEllipseDomain (ellipse major minor)
local notation "Plane" => ThinPartFermi.Plane
local notation "CP" => ℂ × ℂ
local notation "Q" => Plane × Plane

/-- The actual filled-ellipse affine map, also defined on its bounding square. -/
def ellipseMap (a b rho : ℝ) (q : Plane) : ℂ :=
  (((a+b)/2+major a b rho*q.1 : ℝ):ℂ)+I*(minor a b rho*q.2 : ℝ)

theorem ellipseMap_one (a b : ℝ) (hab : a<b) (q : Plane) (hq : q.1∈Icc (-1) 1) :
    ellipseMap a b 1 q∈Complex.ofReal '' Icc a b := by
  refine ⟨(a+b)/2+(b-a)/2*q.1,⟨?_,?_⟩,?_⟩
  · nlinarith [mul_nonneg (by linarith : 0≤b-a) (by linarith [hq.1] : 0≤q.1+1)]
  · nlinarith [mul_nonneg (by linarith : 0≤b-a) (by linarith [hq.2] : 0≤1-q.1)]
  · apply Complex.ext <;> simp [ellipseMap,major,minor] <;> ring_nf <;> simp

theorem ellipseMap_covers (a b rho : ℝ) (z : ℂ) (hz : z∈ellipse a b rho) :
    ∃ q∈Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1,ellipseMap a b rho q=z := by
  obtain ⟨x,y,hxy,hx,hy⟩ := hz
  have hx1 := (sq_le_one_iff_abs_le_one x).mp (show x^2≤1 by nlinarith [sq_nonneg y])
  have hy1 := (sq_le_one_iff_abs_le_one y).mp (show y^2≤1 by nlinarith [sq_nonneg x])
  refine ⟨(x,y),⟨abs_le.mp hx1,abs_le.mp hy1⟩,?_⟩
  apply Complex.ext <;> simp [ellipseMap,hx,hy]

/-- Compactness makes the affine collapse at rho=1 uniform over all four real
parameters. The result covers the full filled ellipses, not only their frontiers. -/
theorem exists_product_ellipse (a b c d : ℝ) (hab : a<b) (hcd : c<d)
    (U : Set CP) (hU : IsOpen U)
    (hbase : (Complex.ofReal '' Icc a b) ×ˢ (Complex.ofReal '' Icc c d)⊆U) :
    ∃ rho : ℝ,1<rho ∧ ellipse a b rho ×ˢ ellipse c d rho⊆U := by
  let K : Set Q := (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) ×ˢ (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  let f : ℝ × Q → CP := fun t => (ellipseMap a b t.1 t.2.1,ellipseMap c d t.1 t.2.2)
  have hev : ∀ᶠ rho in 𝓝 (1:ℝ),∀ q∈K,f (rho,q)∈U := by
    apply hK.eventually_forall_of_forall_eventually
    intro q hq
    have hf : ContinuousAt f (1,q) := by
      unfold f ellipseMap major minor
      fun_prop (disch := norm_num)
    apply hf.eventually
    apply hU.mem_nhds
    exact hbase ⟨ellipseMap_one a b hab q.1 hq.1.1,ellipseMap_one c d hcd q.2 hq.2.1⟩
  obtain ⟨eps,heps,hsub⟩ := Metric.mem_nhds_iff.mp hev
  have hm : (1+eps/2:ℝ)∈Metric.ball 1 eps := by
    rw [Metric.mem_ball,Real.dist_eq]
    rw [show 1+eps/2-1=eps/2 by ring,abs_of_pos (by linarith)]
    linarith
  refine ⟨1+eps/2,by linarith,?_⟩
  intro p hp
  obtain ⟨x,hx,he⟩ := ellipseMap_covers a b (1+eps/2) p.1 hp.1
  obtain ⟨y,hy,hf⟩ := ellipseMap_covers c d (1+eps/2) p.2 hp.2
  simpa only [f,he,hf,Prod.eta] using hsub hm (x,y) ⟨hx,hy⟩

/-- The constructed actual density is analytic at every admitted real disk point. -/
theorem disk_density_analytic (p : Plane) (hc : Real.cos p.2≠0)
    (hp : ‖ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p)‖≤ThinPartVertexSmallDisk.diskRadius) :
    AnalyticAt ℂ ThinPartVertexHypergeometric.density (ThinPartComplexVertex.ofReal p) := by
  obtain ⟨ha,hB,hz,ht,hb⟩ := ThinPartVertexSmallDisk.disk_conditions p hc hp
  have hs : ‖ThinPartVertexDensityFactor.zs (ThinPartComplexVertex.ofReal p)‖≤1/10 := by
    rw [ThinPartVertexRealDensity.partners_conj,Complex.norm_conj]
    exact hp.trans (min_le_left _ _)
  have hAs := (ThinPartVertexSmallDisk.exclusions _ hs).1
  have hts : ‖ThinPartVertexDensityFactor.zetas (ThinPartComplexVertex.ofReal p)‖≤1/4 := by
    rw [ThinPartVertexRealDensity.arguments_conj,Complex.norm_conj]
    exact ht
  obtain ⟨hg,hcut⟩ := ThinPartVertexRealDensity.real_component_cuts p ha hz hB
  exact ThinPartVertexHypergeometric.density_analytic _ (ThinPartComplexVertex.ofReal_safe p hc)
    ha hAs hg hcut (by linarith) (by linarith) (ThinPartVertexDenominator.denominator_ne _ ht hts hb)

/-- A common open density domain, independent of every finite trial. -/
def densityDomain : Set CP := {p | p∈ThinPartComplexVertex.safe ∧
  AnalyticAt ℂ ThinPartVertexHypergeometric.density p ∧ ThinPartVertexHypergeometric.density p≠0}

theorem densityDomain_open : IsOpen densityDomain := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hs := ThinPartComplexVertex.safe_open.mem_nhds hp.1
  have ha := hp.2.1.eventually_analyticAt
  have hn := hp.2.1.continuousAt.eventually_ne hp.2.2
  filter_upwards [hs,ha,hn] with q hsq haq hnq
  exact ⟨hsq,haq,hnq⟩

theorem real_rectangle_subset :
    (Complex.ofReal '' Icc (-ThinPartVertexSmallDisk.diskRadius) ThinPartVertexSmallDisk.diskRadius) ×ˢ
      (Complex.ofReal '' Icc 0 (Real.pi/4)) ⊆ densityDomain := by
  rintro p ⟨⟨s,hs,he⟩,⟨theta,ht,hf⟩⟩
  have hp : p=ThinPartComplexVertex.ofReal (s,theta) := Prod.ext he.symm hf.symm
  rw [hp]
  have hi := ThinPartVertexSmallDisk.rectangle_inclusion (s,theta) (abs_le.mpr hs) ht
  have hn := ThinPartVertexSmallDisk.rectangle_density_pos (s,theta) (abs_le.mpr hs) ht
  refine ⟨ThinPartComplexVertex.ofReal_safe _ hi.1,disk_density_analytic _ hi.1 hi.2,?_⟩
  intro he
  rw [he,Complex.zero_re] at hn
  exact lt_irrefl _ hn

/-- One full product ellipse admits the actual nonzero density uniformly. -/
theorem exists_density_ellipse : ∃ rho : ℝ,1<rho ∧
    ellipse (-ThinPartVertexSmallDisk.diskRadius) ThinPartVertexSmallDisk.diskRadius rho ×ˢ
      ellipse 0 (Real.pi/4) rho ⊆ densityDomain :=
  exists_product_ellipse _ _ _ _ (by linarith [ThinPartVertexSmallDisk.diskRadius_pos]) (by positivity)
    densityDomain densityDomain_open real_rectangle_subset

/-- The same ellipse works for all finite trials, coefficients and shifts. -/
theorem exists_common_residual_ellipse : ∃ rho : ℝ,1<rho ∧
    (let D := ellipse (-ThinPartVertexSmallDisk.diskRadius) ThinPartVertexSmallDisk.diskRadius rho ×ˢ
      ellipse 0 (Real.pi/4) rho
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
  ellipse (-ThinPartVertexSmallDisk.diskRadius) ThinPartVertexSmallDisk.diskRadius rho ×ˢ
    ellipse 0 (Real.pi/4) rho

theorem product_compact (rho : ℝ) (hr : 1<rho) : IsCompact (productDomain rho) := by
  have hd : -ThinPartVertexSmallDisk.diskRadius<ThinPartVertexSmallDisk.diskRadius := by
    linarith [ThinPartVertexSmallDisk.diskRadius_pos]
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
  let m := minor (-ThinPartVertexSmallDisk.diskRadius) ThinPartVertexSmallDisk.diskRadius rho
  have hm : 0<m := mul_pos (by linarith [ThinPartVertexSmallDisk.diskRadius_pos])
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
      ‖(∫ x in (-ThinPartVertexSmallDisk.diskRadius)..ThinPartVertexSmallDisk.diskRadius,
          ∫ y in (0:ℝ)..t,F (x,y))-
        (∫ x in (-ThinPartVertexSmallDisk.diskRadius)..ThinPartVertexSmallDisk.diskRadius,
          ∫ y in (0:ℝ)..(Real.pi/4),F (x,y))‖≤
        |t-Real.pi/4| *(ThinPartVertexSmallDisk.diskRadius-(-ThinPartVertexSmallDisk.diskRadius))*M := by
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
  have hd : -ThinPartVertexSmallDisk.diskRadius<ThinPartVertexSmallDisk.diskRadius := by
    linarith [ThinPartVertexSmallDisk.diskRadius_pos]
  have hp : (0:ℝ)<Real.pi/4 := by positivity
  have hmix : (Complex.ofReal '' Icc (-ThinPartVertexSmallDisk.diskRadius) ThinPartVertexSmallDisk.diskRadius) ×ˢ
      ellipse 0 (Real.pi/4) rho⊆productDomain rho := by
    rintro p ⟨⟨x,hx,he⟩,hy⟩
    exact ⟨he ▸ ThinPartEllipseDomain.real_segment _ _ rho x hd hr hx,hy⟩
  exact ThinPartVertexResidualDensity.finite_residual_correction s coef a b c d i j k _ sigma
    _ _ _ _ rho t (max M 0) hd hp hr
    (fun p hp => (hD (hmix hp)).1) (fun p hp => (hD (hmix hp)).2.1)
    (fun p hp => (hD (hmix hp)).2.2)
    (fun x hx z hz => hb (x,z) ⟨ThinPartEllipseDomain.real_segment _ _ rho x hd hr hx,
      (ThinPartEllipseCorrection.ellipse_closed _ _ rho hp hr).frontier_subset hz⟩) ht

end Bolza.ThinPartVertexEllipseNeighborhood
