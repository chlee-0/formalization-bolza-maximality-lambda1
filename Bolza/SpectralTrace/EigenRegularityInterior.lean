/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.EigenRegularityCoordinates
public import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.LowerOrder
import TauCeti.Analysis.PDE.EnergyForm.TestFunction
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.LocalRepresentative
import Mathlib.MeasureTheory.Measure.Restrict

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenRegularityInterior

open Filter InnerProductSpace Laplacian MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace
open TauCeti TauCeti.PDE
open EigenRegularityCoordinates

private theorem potential_bound {Ω : Opens Plane}
    (hcompact : IsCompact (closure (Ω : Set Plane)))
    (hΩ : closure (Ω : Set Plane) ⊆ upper) (e : ℝ) :
    ∃ B : ℝ, ∀ x ∈ (Ω : Set Plane), ‖potential e x‖ ≤ B := by
  have hc := ((potential_smooth e).mono hΩ).continuousOn
  obtain ⟨B, hB⟩ := (hcompact.image_of_continuousOn hc).isBounded.exists_norm_le
  exact ⟨B, fun x hx => hB _ ⟨x, subset_closure hx, rfl⟩⟩

private theorem principal_test_eq {Ω : Opens Plane} (u : W1p volume Ω 2) (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      -(∫ x in (Ω : Set Plane), Δ (φ : Plane → ℝ) x * W1p.value u x) := by
  have h := (W1p.hasWeakFDerivOn u).integral_laplacian_smul_eq_neg_integral_inner φ
  have hl : (∫ x in (Ω : Set Plane), Δ (φ : Plane → ℝ) x * W1p.value u x) =
      ∫ x, Δ (φ : Plane → ℝ) x * W1p.value u x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [TauCeti.laplacian_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)), zero_mul]
  have hr : (∫ x in (Ω : Set Plane), ⟪∇ (φ : Plane → ℝ) x, W1p.gradient u x⟫_ℝ) =
      ∫ x, ⟪∇ (φ : Plane → ℝ) x, W1p.gradient u x⟫_ℝ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [gradient_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)), inner_zero_left]
  rw [energyFormH1_test_eq_setIntegral]
  have hm (a b : Plane) : matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ) a b =
      ⟪a, b⟫_ℝ := by
    rw [matrixBilinearForm_one_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]
  simp only [hm, hl, hr]
  simpa only [smul_eq_mul, neg_neg] using (congrArg Neg.neg h).symm

private theorem energy_test_zero {Ω : Opens Plane} (e : ℝ) {u : W1p volume Ω 2}
    (hc : MemLp (potential e) ⊤ (volume.restrict (Ω : Set Plane)))
    (hw : WeakEigenEquation Ω e (W1p.value u)) (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 (potential e) u
      (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := by
  have ha := uniformlyEllipticOn_const_one_one (n := Fin 2) (Ω : Set Plane)
  have hb : MemLp (0 : Plane → Plane) ⊤ (volume.restrict (Ω : Set Plane)) := MemLp.zero
  rw [energyFormH1_eq_principal_add_setIntegral
      (ha.memLp_energyIntegrand_zero_zero aestronglyMeasurable_const) hb hc,
    principal_test_eq u φ, hw φ]
  have hr : (∫ x in (Ω : Set Plane),
      (⟪(0 : Plane → Plane) x, W1p.gradient u x⟫_ℝ + potential e x * W1p.value u x) *
        W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x) =
      ∫ x in (Ω : Set Plane), φ x * (potential e x * W1p.value u x) := by
    apply integral_congr_ae
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
    change (⟪(0 : Plane → Plane) x, W1p.gradient u x⟫_ℝ + potential e x * W1p.value u x) *
        W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x =
      φ x * (potential e x * W1p.value u x)
    rw [hx, Pi.zero_apply, inner_zero_left, zero_add, mul_comm]
  rw [hr, neg_add_cancel]

/-- Interior regularity for the upper-half-plane equation on one relatively compact open set. -/
theorem smooth_of_local_weak {Ω : Opens Plane}
    (hcompact : IsCompact (closure (Ω : Set Plane)))
    (hΩ : closure (Ω : Set Plane) ⊆ upper)
    {e : ℝ} {u : Plane → ℝ} (hw : WeakEigenEquation Ω e u)
    (v : W1p volume Ω 2) (hv : W1p.value v =ᵐ[volume.restrict (Ω : Set Plane)] u) :
    ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g Ω ∧ u =ᵐ[volume.restrict (Ω : Set Plane)] g := by
  have ha := uniformlyEllipticOn_const_one_one (n := Fin 2) (Ω : Set Plane)
  obtain ⟨B, hB⟩ := potential_bound hcompact hΩ e
  have hsub : (Ω : Set Plane) ⊆ upper := subset_closure.trans hΩ
  have hm := ((potential_smooth e).mono hsub).continuousOn.aestronglyMeasurable
    (μ := volume) Ω.isOpen.measurableSet
  have hc := memLp_top_of_bound hm B ((ae_restrict_mem Ω.isOpen.measurableSet).mono hB)
  have hcoeff := ha.memLp_energyIntegrand_zero_drift aestronglyMeasurable_const hm hB
  have hw' : WeakEigenEquation Ω e (W1p.value v) := weak_congr hv.symm hw
  have h₀ := forall_energyFormH1_eq_zero_of_forall_testFunction hcoeff
    (energy_test_zero e hc hw')
  obtain ⟨g, hg, hvg⟩ := ha.exists_contDiffOn_ae_eq_of_contDiffOn
    (u := v) (fun _ _ => contDiffOn_const) (b := 0) contDiffOn_const
    ((potential_smooth e).mono (subset_closure.trans hΩ)) (f := 0)
    (fun x hx => ⟨Ω, hx, fun k => ⟨0, Wkp.value_zero_ae k⟩⟩)
    (fun w => by simpa using h₀ w)
  exact ⟨g, hg, hv.symm.trans hvg⟩

/-- Local upper-half-plane data required from the native cover. -/
def LocalWeakData (e : ℝ) (u : Plane → ℝ) : Prop :=
  ∀ x ∈ upper, ∃ Ω : Opens Plane, x ∈ Ω ∧
    IsCompact (closure (Ω : Set Plane)) ∧ closure (Ω : Set Plane) ⊆ upper ∧
    ∃ v : W1p volume Ω 2, W1p.value v =ᵐ[volume.restrict (Ω : Set Plane)] u ∧
      WeakEigenEquation Ω e u

/-- Glue local representatives and recover the pointwise equation on the whole coordinate half-plane. -/
theorem smooth_of_local_data {e : ℝ} {u : Plane → ℝ} (h : LocalWeakData e u) :
    ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g upper ∧ u =ᵐ[volume.restrict upper] g ∧
      EqOn (Δ g) (fun x => potential e x * g x) upper := by
  obtain ⟨g, hg, hug⟩ := exists_contDiffOn_ae_eq_of_locally (𝕜 := ℝ) (n := ∞)
    (μ := volume) (Ω := upper) (u := u) (fun x hx => by
      obtain ⟨Ω, hxΩ, hk, hΩ, v, hv, hw⟩ := h x hx
      obtain ⟨g, hg, hae⟩ := smooth_of_local_weak hk hΩ hw v hv
      exact ⟨Ω, Ω.isOpen.mem_nhds hxΩ, g, hg, hae⟩)
  refine ⟨g, hg, hug, fun x hx => ?_⟩
  obtain ⟨Ω, hxΩ, _, hΩ, _, _, hw⟩ := h x hx
  have hs : (Ω : Set Plane) ⊆ upper := subset_closure.trans hΩ
  exact pointwise_of_smooth_weak hs ((hg.mono hs).of_le (by simp))
    (weak_congr (ae_restrict_of_ae_restrict_of_subset hs hug) hw) hxΩ

end Bolza.SpectralTrace.EigenRegularityInterior
