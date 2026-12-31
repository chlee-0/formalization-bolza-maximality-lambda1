/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexHTail

/-! Actual two-argument unit-disk denominator control from the proved Gauss tails.
Value bounds include the boundary; analytic residuals still require open arguments. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexUnitDenominator
open Set Topology Filter Complex
open ThinPartVertexHypergeometric (h H)
local notation "CP" => ℂ × ℂ

/-- The independent complex arguments and root are kept explicit. -/
theorem two_argument_lower (u v R : ℂ) (hu : ‖u‖≤1) (hv : ‖v‖≤1) :
    ThinPartVertexChartConstants.cA*(487/504)^2-
      |ThinPartVertexChartConstants.cB| *‖R‖*(809/648)^2 ≤
    ‖(ThinPartVertexChartConstants.cA:ℂ)*h u*h v+
      (ThinPartVertexChartConstants.cB:ℂ)*R*H u*H v‖ := by
  let A : ℂ := ThinPartVertexChartConstants.cA*h u*h v
  let B : ℂ := ThinPartVertexChartConstants.cB*R*H u*H v
  have hA : ThinPartVertexChartConstants.cA*(487/504)^2≤‖A‖ := by
    calc
      _ = ThinPartVertexChartConstants.cA*(487/504)*(487/504) := by ring
      _ ≤ ThinPartVertexChartConstants.cA*‖h u‖*‖h v‖ := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (ThinPartVertexCoefficientTail.h_norm_bounds u hu).1
            ThinPartVertexChartConstants.cA_pos.le)
          (ThinPartVertexCoefficientTail.h_norm_bounds v hv).1 (by norm_num)
          (mul_nonneg ThinPartVertexChartConstants.cA_pos.le (norm_nonneg _))
      _ = _ := by simp [A,norm_mul,abs_of_pos ThinPartVertexChartConstants.cA_pos]
  have hB : ‖B‖≤|ThinPartVertexChartConstants.cB| *‖R‖*(809/648)^2 := by
    simp only [B,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ |ThinPartVertexChartConstants.cB| *‖R‖*(809/648)*(809/648) := by
        gcongr
        · exact (ThinPartVertexHTail.H_norm_bounds u hu).2
        · exact (ThinPartVertexHTail.H_norm_bounds v hv).2
      _ = _ := by ring
  have ht : ‖A‖-‖B‖≤‖A+B‖ := by
    simpa only [norm_neg,sub_neg_eq_add] using norm_sub_norm_le A (-B)
  change ThinPartVertexChartConstants.cA*(487/504)^2-
    |ThinPartVertexChartConstants.cB| *‖R‖*(809/648)^2≤‖A+B‖
  linarith

theorem two_argument_ne (u v R : ℂ) (hu : ‖u‖≤1) (hv : ‖v‖≤1)
    (hb : |ThinPartVertexChartConstants.cB| *‖R‖<ThinPartVertexChartConstants.cA*(4383/5663)^2) :
    (ThinPartVertexChartConstants.cA:ℂ)*h u*h v+
      (ThinPartVertexChartConstants.cB:ℂ)*R*H u*H v≠0 := by
  apply norm_pos_iff.mp
  have hl := two_argument_lower u v R hu hv
  have hp : 0<ThinPartVertexChartConstants.cA*(487/504)^2-
      |ThinPartVertexChartConstants.cB| *‖R‖*(809/648)^2 := by nlinarith
  exact hp.trans_le hl

/-- Literal actual denominator, with independently bounded partner arguments. -/
theorem denominator_lower (p : CP)
    (hz : ‖ThinPartVertexDensityFactor.zeta p‖≤1)
    (hs : ‖ThinPartVertexDensityFactor.zetas p‖≤1) :
    ThinPartVertexChartConstants.cA*(487/504)^2-
      |ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot p‖*(809/648)^2 ≤
    ‖ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB h H p‖ :=
  two_argument_lower _ _ _ hz hs

theorem denominator_ne (p : CP)
    (hz : ‖ThinPartVertexDensityFactor.zeta p‖≤1)
    (hs : ‖ThinPartVertexDensityFactor.zetas p‖≤1)
    (hb : |ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot p‖<
      ThinPartVertexChartConstants.cA*(4383/5663)^2) :
    ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB h H p≠0 :=
  two_argument_ne _ _ _ hz hs hb

/-- The old quarter-disk root budget strictly fits inside the new allowance. -/
theorem quarter_budget_implies_unit (R : ℂ)
    (hb : 4*|ThinPartVertexChartConstants.cB| *‖R‖<ThinPartVertexChartConstants.cA) :
    |ThinPartVertexChartConstants.cB| *‖R‖<ThinPartVertexChartConstants.cA*(4383/5663)^2 := by
  nlinarith [ThinPartVertexChartConstants.cA_pos]

/-- The explicit norm budget replaces the opaque denominator exclusion in the
actual complex finite-residual endpoint. -/
theorem finite_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : CP)
    (hp : p∈ThinPartComplexVertex.safe)
    (ha : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.z p)≠0)
    (has : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.zs p)≠0)
    (hz : ThinPartVertexDensityFactor.z p^4≠1) (hs : ThinPartVertexDensityFactor.zs p^4≠1)
    (hB : ThinPartVertexDensityFactor.B (ThinPartVertexDensityFactor.z p)≠0)
    (hBs : ThinPartVertexDensityFactor.B (ThinPartVertexDensityFactor.zs p)≠0)
    (hg : ThinPartVertexDensityFactor.gg p∈slitPlane)
    (hc : ThinPartVertexDensityFactor.cutProduct p∈slitPlane)
    (ht : ‖ThinPartVertexDensityFactor.zeta p‖<1)
    (hts : ‖ThinPartVertexDensityFactor.zetas p‖<1)
    (hb : |ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot p‖<
      ThinPartVertexChartConstants.cA*(4383/5663)^2) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) p :=
  ThinPartVertexHypergeometric.finite_residual_analytic s coef a b c d i j k sigma p hp ha has hz hs hB hBs hg hc
    (by linarith) (by linarith) (denominator_ne p ht.le hts.le hb)

/-- On real parameters, the partner and cut obligations are derived as before. -/
theorem finite_real_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : ThinPartFermi.Plane)
    (hc : Real.cos p.2≠0)
    (ha : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (hz : ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p)^4≠1)
    (hB : ThinPartVertexDensityFactor.B (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (ht : ‖ThinPartVertexDensityFactor.zeta (ThinPartComplexVertex.ofReal p)‖<1)
    (hb : |ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot
      (ThinPartComplexVertex.ofReal p)‖<ThinPartVertexChartConstants.cA*(4383/5663)^2) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (ThinPartComplexVertex.ofReal p) := by
  have hts : ‖ThinPartVertexDensityFactor.zetas (ThinPartComplexVertex.ofReal p)‖<1 := by
    simpa only [ThinPartVertexRealDensity.arguments_conj,Complex.norm_conj] using ht
  exact ThinPartVertexRealDensity.finite_real_residual_analytic s coef a b c d i j k sigma p hc ha hz hB
    (by linarith) (denominator_ne _ ht.le hts.le hb)


/-- The same explicit budget gives strict real density positivity without a
supplied denominator exclusion. -/
theorem real_density_pos (p : ThinPartFermi.Plane)
    (ha : ThinPartVertexDensityFactor.A (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (hz : ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p)^4≠1)
    (hB : ThinPartVertexDensityFactor.B (ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p))≠0)
    (ht : ‖ThinPartVertexDensityFactor.zeta (ThinPartComplexVertex.ofReal p)‖≤1)
    (hb : |ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot
      (ThinPartComplexVertex.ofReal p)‖<ThinPartVertexChartConstants.cA*(4383/5663)^2) :
    0<(ThinPartVertexHypergeometric.density (ThinPartComplexVertex.ofReal p)).re := by
  have hts : ‖ThinPartVertexDensityFactor.zetas (ThinPartComplexVertex.ofReal p)‖≤1 := by
    simpa only [ThinPartVertexRealDensity.arguments_conj,Complex.norm_conj] using ht
  exact ThinPartVertexRealDensity.density_re_pos p ha hz hB (denominator_ne _ ht hts hb)

/-- Actual nonvertex source admission from the preserved explicit rectangle. -/
theorem nonvertex_source_model :
    let p := ThinPartComplexVertex.ofReal (ThinPartVertexSmallDisk.diskRadius/2,0)
    ThinPartVertexDensityFactor.z p≠0 ∧
    |ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot p‖<
      ThinPartVertexChartConstants.cA*(4383/5663)^2 ∧
    ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB h H p≠0 ∧
    0<(ThinPartVertexHypergeometric.density p).re := by
  dsimp only
  have hi := ThinPartVertexSmallDisk.rectangle_inclusion
    (ThinPartVertexSmallDisk.diskRadius/2,0)
    (by dsimp;rw [abs_of_pos (by linarith [ThinPartVertexSmallDisk.diskRadius_pos])];
        linarith [ThinPartVertexSmallDisk.diskRadius_pos])
    ⟨le_rfl,by positivity⟩
  obtain ⟨ha,hB,hz,ht,hb⟩ := ThinPartVertexSmallDisk.disk_conditions _ hi.1 hi.2
  have hts : ‖ThinPartVertexDensityFactor.zetas (ThinPartComplexVertex.ofReal
      (ThinPartVertexSmallDisk.diskRadius/2,0))‖≤1 := by
    rw [ThinPartVertexRealDensity.arguments_conj,Complex.norm_conj]
    linarith
  have hbudget := quarter_budget_implies_unit _ hb
  exact ⟨ThinPartVertexSmallDisk.nonvertex_model.1,hbudget,
    denominator_ne _ (by linarith) hts hbudget,
    real_density_pos _ ha hz hB (by linarith) hbudget⟩

/-- A strictly larger algebraic root budget, at genuine nonreal boundary arguments.
This independent-argument model is not asserted to arise from actual source p. -/
theorem boundary_half_budget_model :
    let R : ℂ := ((ThinPartVertexChartConstants.cA/(2*|ThinPartVertexChartConstants.cB|):ℝ):ℂ)
    |ThinPartVertexChartConstants.cB| *‖R‖<ThinPartVertexChartConstants.cA*(4383/5663)^2 ∧
    ¬4*|ThinPartVertexChartConstants.cB| *‖R‖<ThinPartVertexChartConstants.cA ∧
    (ThinPartVertexChartConstants.cA:ℂ)*h I*h (-I)+
      (ThinPartVertexChartConstants.cB:ℂ)*R*H I*H (-I)≠0 := by
  dsimp only
  have hc := ThinPartVertexChartConstants.cA_pos
  have hb : 0 < |ThinPartVertexChartConstants.cB| := abs_pos.mpr ThinPartVertexChartConstants.cB_neg.ne
  have he : |ThinPartVertexChartConstants.cB| *
      ‖((ThinPartVertexChartConstants.cA/(2*|ThinPartVertexChartConstants.cB|):ℝ):ℂ)‖=
      ThinPartVertexChartConstants.cA/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hc (by positivity))]
    field_simp
  have hbudget : |ThinPartVertexChartConstants.cB| *
      ‖((ThinPartVertexChartConstants.cA/(2*|ThinPartVertexChartConstants.cB|):ℝ):ℂ)‖<
      ThinPartVertexChartConstants.cA*(4383/5663)^2 := by rw [he];nlinarith
  exact ⟨hbudget,by rw [mul_assoc,he];nlinarith,
    two_argument_ne I (-I) _ (by norm_num) (by norm_num) hbudget⟩


open ThinPartVertexDensityFactor (z A B zeta zetas pairedRoot)

/-- Enlarged explicit source radius, still clipped by the proved rational disk. -/
def diskRadius : ℝ := min (1/10) (ThinPartVertexChartConstants.cA/(8*|ThinPartVertexChartConstants.cB|))

theorem diskRadius_pos : 0<diskRadius := by
  unfold diskRadius
  exact lt_min (by norm_num) (div_pos ThinPartVertexChartConstants.cA_pos
    (mul_pos (by norm_num) (abs_pos.mpr ThinPartVertexChartConstants.cB_neg.ne)))

theorem old_radius_le : ThinPartVertexSmallDisk.diskRadius≤diskRadius := by
  apply le_min (min_le_left _ _) ?_
  have hb : 0 < |ThinPartVertexChartConstants.cB| := abs_pos.mpr ThinPartVertexChartConstants.cB_neg.ne
  have he := (le_div_iff₀ (by positivity : 0<32*|ThinPartVertexChartConstants.cB|)).mp
    (min_le_right (1/10:ℝ) (ThinPartVertexChartConstants.cA/(32*|ThinPartVertexChartConstants.cB|)))
  apply (le_div_iff₀ (by positivity : 0<8*|ThinPartVertexChartConstants.cB|)).2
  change ThinPartVertexSmallDisk.diskRadius*(8*|ThinPartVertexChartConstants.cB|)≤_
  change ThinPartVertexSmallDisk.diskRadius*(32*|ThinPartVertexChartConstants.cB|)≤_ at he
  nlinarith [ThinPartVertexSmallDisk.diskRadius_pos]

/-- All needed source admissions plus a quantitative root allowance. -/
theorem disk_conditions (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hp : ‖z (ThinPartComplexVertex.ofReal p)‖≤diskRadius) :
    A (z (ThinPartComplexVertex.ofReal p))≠0 ∧ B (z (ThinPartComplexVertex.ofReal p))≠0 ∧
    z (ThinPartComplexVertex.ofReal p)^4≠1 ∧ ‖zeta (ThinPartComplexVertex.ofReal p)‖≤1/4 ∧
    |ThinPartVertexChartConstants.cB| *‖pairedRoot (ThinPartComplexVertex.ofReal p)‖≤
      ThinPartVertexChartConstants.cA/2 := by
  have hz : ‖z (ThinPartComplexVertex.ofReal p)‖≤1/10 := hp.trans (min_le_left _ _)
  have hr := hp.trans (min_le_right _ _)
  have hab : 0 < |ThinPartVertexChartConstants.cB| := abs_pos.mpr ThinPartVertexChartConstants.cB_neg.ne
  have he := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<8) hab)).mp hr
  have ht := ThinPartVertexSmallDisk.pairedRoot_bound p hc hz
  have hm := mul_le_mul_of_nonneg_left ht hab.le
  exact ⟨(ThinPartVertexSmallDisk.exclusions _ hz).1,(ThinPartVertexSmallDisk.exclusions _ hz).2.1,
    (ThinPartVertexSmallDisk.exclusions _ hz).2.2,ThinPartVertexSmallDisk.argument_bound _ hz,by nlinarith⟩

theorem disk_budget (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hp : ‖z (ThinPartComplexVertex.ofReal p)‖≤diskRadius) :
    |ThinPartVertexChartConstants.cB| *‖pairedRoot (ThinPartComplexVertex.ofReal p)‖<
      ThinPartVertexChartConstants.cA*(4383/5663)^2 := by
  have he := (disk_conditions p hc hp).2.2.2.2
  nlinarith [ThinPartVertexChartConstants.cA_pos]

/-- Positive uniform margin on the entire enlarged closed real disk. -/
theorem disk_denominator_margin (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hp : ‖z (ThinPartComplexVertex.ofReal p)‖≤diskRadius) :
    ThinPartVertexChartConstants.cA/8≤
      ‖ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
        ThinPartVertexChartConstants.cB h H (ThinPartComplexVertex.ofReal p)‖ := by
  obtain ⟨ha,hB,hz,ht,hb⟩ := disk_conditions p hc hp
  have hts : ‖zetas (ThinPartComplexVertex.ofReal p)‖≤1 := by
    rw [ThinPartVertexRealDensity.arguments_conj,Complex.norm_conj];linarith
  have hl := denominator_lower _ (by linarith : ‖zeta (ThinPartComplexVertex.ofReal p)‖≤1) hts
  nlinarith [ThinPartVertexChartConstants.cA_pos]

theorem disk_density_pos (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hp : ‖z (ThinPartComplexVertex.ofReal p)‖≤diskRadius) :
    0<(ThinPartVertexHypergeometric.density (ThinPartComplexVertex.ofReal p)).re := by
  obtain ⟨ha,hB,hz,ht,hb⟩ := disk_conditions p hc hp
  exact real_density_pos p ha hz hB (by linarith) (disk_budget p hc hp)

theorem disk_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : ThinPartFermi.Plane)
    (hc : Real.cos p.2≠0) (hp : ‖z (ThinPartComplexVertex.ofReal p)‖≤diskRadius) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (ThinPartComplexVertex.ofReal p) := by
  obtain ⟨ha,hB,hz,ht,hb⟩ := disk_conditions p hc hp
  exact finite_real_residual_analytic s coef a b c d i j k sigma p hc ha hz hB (by linarith)
    (disk_budget p hc hp)

/-- A closed real parameter rectangle lies inside the explicit source disk. -/
theorem rectangle_inclusion (p : ThinPartFermi.Plane)
    (hs : |p.1|≤diskRadius) (ht : p.2∈Icc 0 (Real.pi/4)) :
    Real.cos p.2≠0 ∧ ‖z (ThinPartComplexVertex.ofReal p)‖≤diskRadius := by
  have hpi := Real.pi_pos
  have hc : 1/2≤Real.cos p.2 := by
    have hm := Real.antitoneOn_cos ⟨ht.1,by linarith [ht.2]⟩
      (show Real.pi/3∈Icc 0 Real.pi by constructor <;> linarith) (by linarith [ht.2])
    simpa only [Real.cos_pi_div_three] using hm
  have hcpos : 0<Real.cos p.2 := by linarith
  have hn := ThinPartGnomonicJacobian.H_pos (ThinPartGnomonicJacobian.polarPlane p)
  have hn1 : 1≤ThinPartGnomonicJacobian.H (ThinPartGnomonicJacobian.polarPlane p) := by
    have he := ThinPartGnomonicJacobian.H_sq (ThinPartGnomonicJacobian.polarPlane p)
    nlinarith [sq_nonneg (ThinPartGnomonicJacobian.polarPlane p).1,
      sq_nonneg (ThinPartGnomonicJacobian.polarPlane p).2]
  refine ⟨hcpos.ne',?_⟩
  rw [ThinPartVertexSmallDisk.source_norm p hcpos.ne',ThinPartVertexRealDensity.realR,abs_div,abs_div,
    abs_of_pos hcpos,abs_of_pos (by linarith : 0<ThinPartGnomonicJacobian.H (ThinPartGnomonicJacobian.polarPlane p)+1),div_div]
  apply le_trans _ hs
  apply (div_le_iff₀ (mul_pos hcpos (by linarith))).2
  have hd : 1≤Real.cos p.2*(ThinPartGnomonicJacobian.H (ThinPartGnomonicJacobian.polarPlane p)+1) := by nlinarith
  nlinarith [abs_nonneg p.1]

theorem rectangle_density_pos (p : ThinPartFermi.Plane)
    (hs : |p.1|≤diskRadius) (ht : p.2∈Icc 0 (Real.pi/4)) :
    0<(ThinPartVertexHypergeometric.density (ThinPartComplexVertex.ofReal p)).re :=
  disk_density_pos p (rectangle_inclusion p hs ht).1 (rectangle_inclusion p hs ht).2

theorem rectangle_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (p : ThinPartFermi.Plane)
    (hs : |p.1|≤diskRadius) (ht : p.2∈Icc 0 (Real.pi/4)) :
    AnalyticAt ℂ (ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) (ThinPartComplexVertex.ofReal p) :=
  disk_residual_analytic s coef a b c d i j k sigma p (rectangle_inclusion p hs ht).1 (rectangle_inclusion p hs ht).2

theorem nonvertex_model :
    z (ThinPartComplexVertex.ofReal (diskRadius/2,0))≠0 ∧
    0<(ThinPartVertexHypergeometric.density (ThinPartComplexVertex.ofReal (diskRadius/2,0))).re := by
  have hs : |diskRadius/2|≤diskRadius := by rw [abs_of_pos (by linarith [diskRadius_pos])];linarith [diskRadius_pos]
  have ht : (0:ℝ)∈Icc 0 (Real.pi/4) := ⟨le_rfl,by positivity⟩
  refine ⟨?_,rectangle_density_pos _ hs ht⟩
  apply norm_pos_iff.mp
  rw [ThinPartVertexSmallDisk.source_norm _ (by norm_num)]
  apply abs_pos.mpr
  unfold ThinPartVertexRealDensity.realR
  dsimp only
  apply div_ne_zero
  · apply div_ne_zero (by linarith [diskRadius_pos]) (by norm_num)
  · linarith [ThinPartGnomonicJacobian.H_pos (ThinPartGnomonicJacobian.polarPlane (diskRadius/2,0))]

/-- The explicit closed rectangle has an actual integrable continued residual,
not merely an identity of totalized integrals. -/
theorem rectangle_residual_integrable {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) :
    MeasureTheory.IntegrableOn (fun p : ThinPartFermi.Plane =>
      ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
        (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) (ThinPartComplexVertex.ofReal p))
      (Icc (-diskRadius) diskRadius ×ˢ Icc 0 (Real.pi/4)) := by
  have hr : Continuous (ThinPartComplexVertex.ofReal : ThinPartFermi.Plane → ℂ × ℂ) := by
    unfold ThinPartComplexVertex.ofReal
    fun_prop
  have hcont : ContinuousOn (fun p : ThinPartFermi.Plane =>
      ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
        (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) (ThinPartComplexVertex.ofReal p))
      (Icc (-diskRadius) diskRadius ×ˢ Icc 0 (Real.pi/4)) := by
    intro p hp
    have habs : |p.1|≤diskRadius := abs_le.mpr hp.1
    exact ((rectangle_residual_analytic s coef a b c d i j k sigma p habs hp.2).continuousAt.comp
      hr.continuousAt).continuousWithinAt
  exact hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem rectangle_denominator_margin (p : ThinPartFermi.Plane)
    (hs : |p.1|≤diskRadius) (ht : p.2∈Icc 0 (Real.pi/4)) :
    ThinPartVertexChartConstants.cA/8≤
      ‖ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
        ThinPartVertexChartConstants.cB h H (ThinPartComplexVertex.ofReal p)‖ :=
  disk_denominator_margin p (rectangle_inclusion p hs ht).1 (rectangle_inclusion p hs ht).2


open ThinPartEllipseDomain (ellipse)
open ThinPartVertexEllipseNeighborhood (densityDomain densityDomain_open exists_product_ellipse)

/-- The constructed actual density is analytic at every admitted real disk point. -/
theorem disk_density_analytic (p : ThinPartFermi.Plane) (hc : Real.cos p.2≠0)
    (hp : ‖ThinPartVertexDensityFactor.z (ThinPartComplexVertex.ofReal p)‖≤diskRadius) :
    AnalyticAt ℂ ThinPartVertexHypergeometric.density (ThinPartComplexVertex.ofReal p) := by
  obtain ⟨ha,hB,hz,ht,hb⟩ := disk_conditions p hc hp
  have hs : ‖ThinPartVertexDensityFactor.zs (ThinPartComplexVertex.ofReal p)‖≤1/10 := by
    rw [ThinPartVertexRealDensity.partners_conj,Complex.norm_conj]
    exact hp.trans (min_le_left _ _)
  have hAs := (ThinPartVertexSmallDisk.exclusions _ hs).1
  have hts : ‖ThinPartVertexDensityFactor.zetas (ThinPartComplexVertex.ofReal p)‖≤1/4 := by
    rw [ThinPartVertexRealDensity.arguments_conj,Complex.norm_conj]
    exact ht
  obtain ⟨hg,hcut⟩ := ThinPartVertexRealDensity.real_component_cuts p ha hz hB
  exact ThinPartVertexHypergeometric.density_analytic _ (ThinPartComplexVertex.ofReal_safe p hc)
    ha hAs hg hcut (by linarith) (by linarith) (denominator_ne _ (by linarith) (by linarith) (disk_budget p hc hp))

theorem real_rectangle_subset :
    (Complex.ofReal '' Icc (-diskRadius) diskRadius) ×ˢ
      (Complex.ofReal '' Icc 0 (Real.pi/4)) ⊆ densityDomain := by
  rintro p ⟨⟨s,hs,he⟩,⟨theta,ht,hf⟩⟩
  have hp : p=ThinPartComplexVertex.ofReal (s,theta) := Prod.ext he.symm hf.symm
  rw [hp]
  have hi := rectangle_inclusion (s,theta) (abs_le.mpr hs) ht
  have hn := rectangle_density_pos (s,theta) (abs_le.mpr hs) ht
  refine ⟨ThinPartComplexVertex.ofReal_safe _ hi.1,disk_density_analytic _ hi.1 hi.2,?_⟩
  intro he
  rw [he,Complex.zero_re] at hn
  exact lt_irrefl _ hn

/-- One full product ellipse admits the actual nonzero density uniformly. -/
theorem exists_density_ellipse : ∃ rho : ℝ,1<rho ∧
    ellipse (-diskRadius) diskRadius rho ×ˢ
      ellipse 0 (Real.pi/4) rho ⊆ densityDomain :=
  exists_product_ellipse _ _ _ _ (by linarith [diskRadius_pos]) (by positivity)
    densityDomain densityDomain_open real_rectangle_subset

/-- The same ellipse works for all finite trials, coefficients and shifts. -/
theorem exists_common_residual_ellipse : ∃ rho : ℝ,1<rho ∧
    (let D := ellipse (-diskRadius) diskRadius rho ×ˢ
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

end Bolza.ThinPartVertexUnitDenominator
