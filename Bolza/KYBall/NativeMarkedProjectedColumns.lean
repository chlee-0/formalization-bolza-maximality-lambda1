/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedFirstResidual
import Bolza.KYBall.NativeMarkedTrialAntipodal
import Bolza.SpectralTrace.FirstMultiplicityJoin

/-! The three aligned projections have one common positive normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedProjectedColumns

open GluedCurve MeasureTheory
open scoped InnerProductSpace BigOperators
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialC1 (trial)
open NativeMarkedTrialAdmission (exists_trial_h1)
open NativeMarkedFirstResidual (errors_of_marked_column_of_gap)
open NativeRotationSector (RhoCovariant rhoCovariant_iff)
open NativeTraceCovariance (axes)
open NativeQuarterCovariance (framePerm)
open FormTrialProjection (proj)

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H₁" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "M" => Reference.mass G A
local notation "D" => Reference.energy G A

private theorem mass_smul_diag (a : ℝ) (v : H₁) : M (a • v) (a • v) = a ^ 2 * M v v := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private theorem mass_diag (v : H₁) : 0 ≤ M v v := by
  change 0 ≤ inner ℝ (val v) (val v)
  rw [real_inner_self_eq_norm_sq]
  exact sq_nonneg _

private theorem covariant_smul (a : ℝ) (u : Fin 3 → H₁) (hu : RhoCovariant G A u) :
    RhoCovariant G A (fun j => a • u j) := by
  obtain ⟨hg, hq⟩ := (rhoCovariant_iff G A u).mp hu
  apply (rhoCovariant_iff G A _).mpr
  constructor
  · intro g j
    have hmp : MeasurePreserving (g.homeomorph : Space → Space) μ μ :=
      T3NativeTrialLaws.generator_measurePreserving G g
    have hv := hmp.quasiMeasurePreserving.ae
      (Lp.coeFn_smul a (val (u j)))
    filter_upwards [hv, Lp.coeFn_smul a (val (u (axes g j))), hg g j] with x h₁ h₂ h₃
    change (a • val (u j) : Lp ℝ 2 μ) (g.homeomorph x) =
      _ * (a • val (u (axes g j)) : Lp ℝ 2 μ) x
    rw [h₁, h₂]
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h₃ ⊢
    have he : val (u j) (g.homeomorph x) =
        NativeTraceCovariance.trialSign g j * val (u (axes g j)) x := h₃
    exact (congrArg (a * ·) he).trans (by ring)
  · intro j
    have hmp : MeasurePreserving (GlobalQuarter.homeomorph : Space → Space) μ μ :=
      T3NativeQuarter.quarter_measurePreserving G
    have hv := hmp.quasiMeasurePreserving.ae
      (Lp.coeFn_smul a (val (u j)))
    filter_upwards [hv, Lp.coeFn_smul a (val (u (framePerm j))), hq j] with x h₁ h₂ h₃
    change (a • val (u j) : Lp ℝ 2 μ) (GlobalQuarter.homeomorph x) =
      _ * (a • val (u (framePerm j)) : Lp ℝ 2 μ) x
    rw [h₁, h₂]
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h₃ ⊢
    have he : val (u j) (GlobalQuarter.homeomorph x) =
        NativeQuarterCovariance.frameSign j * val (u (framePerm j)) x := h₃
    exact (congrArg (a * ·) he).trans (by ring)

private theorem span_first (p : Fin 3 → H₁)
    (hp : ∀ j, val (p j) ∈ BolzaSpectralInput.eigenspace G A)
    (hON : Orthonormal ℝ (fun j => val (p j))) :
    Submodule.span ℝ (Set.range fun j => val (p j)) = BolzaSpectralInput.eigenspace G A := by
  let E := BolzaSpectralInput.eigenspace G A
  let S := Submodule.span ℝ (Set.range fun j => val (p j))
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hp j)
  · let v : Fin 3 → E := fun j => ⟨val (p j), hp j⟩
    have hv : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [Submodule.coe_inner]
      exact orthonormal_iff_ite.mp hON i j
    let b := basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent
      (by change Fintype.card (Fin 3) = Module.finrank ℝ (BolzaSpectralInput.eigenspace G A)
          rw [SpectralTrace.FirstMultiplicityJoin.first_multiplicity G A]; simp)
    intro x hx
    let y : E := ⟨x, hx⟩
    have he : ((∑ j, b.repr y j • b j : E) : Lp ℝ 2 μ) = x :=
      congrArg Subtype.val (b.sum_repr y)
    rw [Submodule.coe_sum] at he
    rw [← he]
    apply S.sum_mem
    intro j _
    rw [Submodule.coe_smul]
    apply S.smul_mem
    have hj : ((b j : E) : Lp ℝ 2 μ) = val (p j) := by
      simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, v]
    rw [hj]
    exact Submodule.subset_span ⟨j, rfl⟩

/-- The error estimates hold simultaneously on the same signed native first
frame, in Z, X, Y order. The three unit trial columns share a common scale. -/
theorem exists_projected_columns_and_parity_of_gap (gap : TheoryTop.Marked.Gap.NativeGap G A) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F) :
    ∃ (c : ℝ) (p h : Fin 3 → H₁) (φ : Fin 3 → Space → ℝ), 0 < c ∧
      RhoCovariant G A p ∧ Orthonormal ℝ (fun i => val (p i)) ∧
      Submodule.span ℝ (Set.range fun i => val (p i)) = BolzaSpectralInput.eigenspace G A ∧
      (∀ v ∈ BolzaSpectralInput.eigenspace G A, HOddPullback.pullback G A v = -v) ∧
      ∀ i, (fun x => c * trial G F hc hm i x) =ᵐ[μ] (val (h i) : Space → ℝ) ∧
        M (h i) (h i) = 1 ∧ Continuous (φ i) ∧ φ i =ᵐ[μ] (val (p i) : Space → ℝ) ∧
        M (h i - p i) (h i - p i) ≤ (25 / 1000000000 : ℝ) ^ 2 ∧
        D (h i - p i) (h i - p i) ≤ (7 / 100000000 : ℝ) ^ 2 ∧
        sSup (Set.range (fun x => |c * trial G F hc hm i x - φ i x|)) < (1 / 10000000 : ℝ) := by
  obtain ⟨E, hE, _, hON⟩ := T3NativeBaselineActual.orthonormal_eigenframe_of_finrank G A
    (SpectralTrace.FirstMultiplicityJoin.first_multiplicity G A)
  have hAt (i : Fin 3) := errors_of_marked_column_of_gap G A gap F hc hm E hE hON (i + 2)
  have hIndex (i : Fin 3) : (i + 2) + 1 = i := by fin_cases i <;> rfl
  simp only [hIndex] at hAt
  choose c p h φ hcpos hRep hh hpDef hpE hpUnit hφ hφAE hmErr hdErr hsErr using hAt
  obtain ⟨u, hu⟩ := exists_trial_h1 G F hc hm A
  have hScale (i : Fin 3) : h i = c i • u i := by
    apply Subtype.ext
    change val (h i) = (c i • val (u i) : Lp ℝ 2 μ)
    apply Lp.ext
    filter_upwards [(hRep i).symm, Lp.coeFn_smul (c i) (val (u i)), hu i] with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃]
  have huC := NativeMarkedTrialSector.covariant G A F hc hm u hu
  have hUG := (NativeRotationSectorFrame.covariant_gram G A u huC).1
  have hUUnit (i : Fin 3) : c i ^ 2 * M (u 0) (u 0) = 1 := by
    have hi : M (u i) (u i) = M (u 0) (u 0) := by rw [hUG i i, if_pos rfl]
    rw [← hi]
    calc
      _ = M (c i • u i) (c i • u i) := (mass_smul_diag G A (c i) (u i)).symm
      _ = 1 := by rw [← hScale i, hh i]
  have huPos : 0 < M (u 0) (u 0) := by
    by_contra! h₀
    have hle := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (c 0)) h₀
    linarith [hUUnit 0]
  have hcEq (i : Fin 3) : c i = c 0 := by
    apply (sq_eq_sq₀ (hcpos i).le (hcpos 0).le).mp
    apply mul_right_cancel₀ huPos.ne'
    rw [hUUnit i, hUUnit 0]
  let q (i : Fin 3) := proj M E (u i)
  have hqC : RhoCovariant G A q := NativeRotationSectorFrame.proj_covariant_of_finrank G A
    (SpectralTrace.FirstMultiplicityJoin.first_multiplicity G A) E hE hON u huC
  have hqG := (NativeRotationSectorFrame.covariant_gram G A q hqC).1
  have hqScale (i : Fin 3) : proj M E (h i) = c i • q i := by
    rw [hScale i]
    simp only [q, proj, map_smul, smul_eq_mul, Finset.smul_sum, smul_smul, mul_comm]
  have hqne : M (q 0) (q 0) ≠ 0 := by
    intro hzero
    have he := hpUnit 0
    have heq : M (proj M E (h 0)) (proj M E (h 0)) = 0 := by
      rw [hqScale 0, mass_smul_diag, hzero, mul_zero]
    rw [hpDef 0, heq, Real.sqrt_zero, inv_zero, zero_smul, map_zero] at he
    exact zero_ne_one he
  have hqPos : 0 < M (q 0) (q 0) := lt_of_le_of_ne (mass_diag G A _) hqne.symm
  have hqDiag (i : Fin 3) : M (q i) (q i) = M (q 0) (q 0) := by rw [hqG i i, if_pos rfl]
  let k := Real.sqrt (M (q 0) (q 0))
  have hk : 0 < k := Real.sqrt_pos.mpr hqPos
  have hpScale (i : Fin 3) : p i = k⁻¹ • q i := by
    rw [hpDef i, hqScale i, mass_smul_diag, hqDiag i, Real.sqrt_mul (sq_nonneg (c i)),
      Real.sqrt_sq_eq_abs, abs_of_pos (hcpos i), smul_smul]
    change ((c i * k)⁻¹ * c i) • q i = k⁻¹ • q i
    congr 1
    field_simp [(hcpos i).ne', hk.ne']
  have hpC : RhoCovariant G A p := by
    rw [show p = fun i => k⁻¹ • q i from funext hpScale]
    exact covariant_smul G A _ q hqC
  have hpON : Orthonormal ℝ (fun i => val (p i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    change M (p i) (p j) = _
    by_cases he : i = j
    · subst j
      rw [if_pos rfl, hpUnit]
    · rw [hpScale i, hpScale j]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hqG i j, if_neg he, mul_zero]
  have hpOdd (i : Fin 3) : HOddPullback.pullback G A (val (p i)) = -(val (p i)) := by
    have huOdd := NativeMarkedTrialAntipodal.marked_value_odd G A F hc hm i (hu i)
    have hqOdd := NativeMarkedTrialAntipodal.proj_odd G A E hE hON (u i) huOdd
    rw [hpScale i]
    change HOddPullback.pullback G A (k⁻¹ • val (q i)) = -(k⁻¹ • val (q i))
    rw [map_smul, hqOdd, smul_neg]
  have hSpan := span_first G A p hpE hpON
  refine ⟨c 0, p, h, φ, hcpos 0, hpC, hpON, hSpan,
    fun _ hv => NativeMarkedTrialAntipodal.odd_of_span G A p hSpan hpOdd hv, ?_⟩
  intro i
  rw [← hcEq i]
  exact ⟨hRep i, hh i, hφ i, hφAE i, hmErr i, hdErr i, hsErr i⟩

/-- The error estimates hold simultaneously on the same signed native first
frame, in Z, X, Y order. The three unit trial columns share a common scale. -/
theorem exists_projected_columns_of_gap (gap : TheoryTop.Marked.Gap.NativeGap G A) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F) :
    ∃ (c : ℝ) (p h : Fin 3 → H₁) (φ : Fin 3 → Space → ℝ), 0 < c ∧
      RhoCovariant G A p ∧ Orthonormal ℝ (fun i => val (p i)) ∧
      Submodule.span ℝ (Set.range fun i => val (p i)) = BolzaSpectralInput.eigenspace G A ∧
      ∀ i, (fun x => c * trial G F hc hm i x) =ᵐ[μ] (val (h i) : Space → ℝ) ∧
        M (h i) (h i) = 1 ∧ Continuous (φ i) ∧ φ i =ᵐ[μ] (val (p i) : Space → ℝ) ∧
        M (h i - p i) (h i - p i) ≤ (25 / 1000000000 : ℝ) ^ 2 ∧
        D (h i - p i) (h i - p i) ≤ (7 / 100000000 : ℝ) ^ 2 ∧
        sSup (Set.range (fun x => |c * trial G F hc hm i x - φ i x|)) < (1 / 10000000 : ℝ) := by
  obtain ⟨c, p, h, φ, hc, hCov, hON, hSpan, _, hErr⟩ :=
    exists_projected_columns_and_parity_of_gap G A gap F hc hm
  exact ⟨c, p, h, φ, hc, hCov, hON, hSpan, hErr⟩

end Bolza.KYBall.NativeMarkedProjectedColumns

set_option pp.fullNames true in
#print axioms Bolza.KYBall.NativeMarkedProjectedColumns.exists_projected_columns_of_gap
set_option pp.fullNames true in
#print axioms Bolza.KYBall.NativeMarkedProjectedColumns.exists_projected_columns_and_parity_of_gap
