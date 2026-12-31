/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientCentering
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientResolvent
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
local notation "P" => 𝓘(ℝ, Plane)
variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {h : LocalDisjoint Γ}
variable (C : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)
local instance : NormedAddCommGroup (ScalarH1 C ha) := scalarNormedGroup C ha
local instance : InnerProductSpace ℝ (ScalarH1 C ha) := scalarInnerProduct C ha
local instance : CompleteSpace (ScalarH1 C ha) := scalar_complete C ha

/-- The actual scalar H1 inclusion into actual scalar L2, with its derived bound. -/
def inclusion : ScalarH1 C ha →L[ℝ] ThinPartAmbientWeakGraph.Scalar Γ h :=
  (ThinPartAmbientWeakGraph.valueMap C ha).comp
    (scalarIsometry C ha).toContinuousLinearEquiv.toContinuousLinearMap

theorem inclusion_apply (u : ScalarH1 C ha) : inclusion C ha u = value C ha u :=
  value_graph C ha u

theorem inclusion_injective : Function.Injective (inclusion C ha) := by
  intro u v huv
  apply Subtype.ext
  simpa only [inclusion_apply,value] using huv

theorem inclusion_norm : ‖inclusion C ha‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul,inclusion_apply] using value_bound C ha u

/-- The Dirichlet pairing on the actual complete scalar weak domain. -/
def dirichlet (u v : ScalarH1 C ha) : ℝ :=
  inner ℝ u v - inner ℝ (value C ha u) (value C ha v)

open scoped Bundle in
/-- The form is the installed geometric gradient pairing, not a finite matrix form. -/
theorem dirichlet_integral (u v : ScalarH1 C ha) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    dirichlet C ha u v = ∫ q, @inner ℝ (TangentSpace P q) _ (gradient C ha u q) (gradient C ha v q)
      ∂ThinPartAmbientVolume.metricVolume Γ h := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let s := (scalarH1Equiv C ha).symm u
  let t := (scalarH1Equiv C ha).symm v
  change dirichlet C ha u v = ∫ q, @inner ℝ (TangentSpace P q) _
    (C.realization ha (ThinPartAmbientWeakGraph.gradientSlots Γ h s) q)
    (C.realization ha (ThinPartAmbientWeakGraph.gradientSlots Γ h t) q)
      ∂ThinPartAmbientVolume.metricVolume Γ h
  rw [← C.realization_inner ha]
  have hu : value C ha u = (s : ThinPartAmbientWeakGraph.State Γ h) 0 := (value_graph C ha u).symm
  have hv : value C ha v = (t : ThinPartAmbientWeakGraph.State Γ h) 0 := (value_graph C ha v).symm
  change inner ℝ (s : ThinPartAmbientWeakGraph.State Γ h) (t : ThinPartAmbientWeakGraph.State Γ h) -
      inner ℝ (value C ha u) (value C ha v) =
    inner ℝ (ThinPartAmbientWeakGraph.gradientSlots Γ h s) (ThinPartAmbientWeakGraph.gradientSlots Γ h t)
  rw [hu,hv]
  simp [PiLp.inner_apply,ThinPartAmbientWeakGraph.gradientSlots,Fin.sum_univ_succ]
  <;> ring

open scoped Bundle in
theorem dirichlet_self (u : ScalarH1 C ha) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    dirichlet C ha u u = ∫ q, @norm (TangentSpace P q) _ (gradient C ha u q)^2
      ∂ThinPartAmbientVolume.metricVolume Γ h := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [dirichlet_integral]
  simp only [real_inner_self_eq_norm_sq]

theorem dirichlet_nonneg (u : ScalarH1 C ha) : 0 ≤ dirichlet C ha u u := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [dirichlet_self]
  exact integral_nonneg (fun _ => sq_nonneg _)

/-- Riesz solution of the actual shifted weak equation, from an arbitrary L2 load. -/
def solve : ThinPartAmbientWeakGraph.Scalar Γ h →L[ℝ] ScalarH1 C ha :=
  (inclusion C ha).adjoint

/-- Scalar L2 realization of the shifted weak solution. -/
def resolvent : ThinPartAmbientWeakGraph.Scalar Γ h →L[ℝ] ThinPartAmbientWeakGraph.Scalar Γ h :=
  (inclusion C ha).comp (solve C ha)

theorem resolvent_apply (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    resolvent C ha f = value C ha (solve C ha f) := inclusion_apply C ha _

theorem solve_weak (f : ThinPartAmbientWeakGraph.Scalar Γ h) (v : ScalarH1 C ha) :
    inner ℝ (value C ha (solve C ha f)) (value C ha v) + dirichlet C ha (solve C ha f) v =
      inner ℝ f (value C ha v) := by
  have he := (inclusion C ha).adjoint_inner_left v f
  simpa only [solve,dirichlet,inclusion_apply,add_sub_cancel] using he

theorem solve_unique (f : ThinPartAmbientWeakGraph.Scalar Γ h) (u : ScalarH1 C ha)
    (hu : ∀ v, inner ℝ (value C ha u) (value C ha v) + dirichlet C ha u v =
      inner ℝ f (value C ha v)) : u = solve C ha f := by
  apply ext_inner_right ℝ
  intro v
  have hs := solve_weak C ha f v
  simpa only [dirichlet,add_sub_cancel] using (hu v).trans hs.symm

theorem solve_norm : ‖solve C ha‖ ≤ 1 := by
  change ‖(ContinuousLinearMap.adjoint (inclusion C ha))‖ ≤ 1
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact inclusion_norm C ha

theorem solve_bound (f : ThinPartAmbientWeakGraph.Scalar Γ h) : ‖solve C ha f‖ ≤ ‖f‖ := by
  exact ((solve C ha).le_opNorm f).trans (by nlinarith [norm_nonneg f,solve_norm C ha])

theorem resolvent_bound (f : ThinPartAmbientWeakGraph.Scalar Γ h) : ‖resolvent C ha f‖ ≤ ‖f‖ :=
  by
    rw [resolvent_apply]
    exact (value_bound C ha (solve C ha f)).trans (solve_bound C ha f)

theorem resolvent_pairing (f g : ThinPartAmbientWeakGraph.Scalar Γ h) :
    inner ℝ (resolvent C ha f) g = inner ℝ (solve C ha f) (solve C ha g) := by
  exact ((inclusion C ha).adjoint_inner_right (solve C ha f) g).symm

theorem resolvent_symmetric (f g : ThinPartAmbientWeakGraph.Scalar Γ h) :
    inner ℝ (resolvent C ha f) g = inner ℝ f (resolvent C ha g) := by
  calc
    _ = inner ℝ (solve C ha f) (solve C ha g) := resolvent_pairing C ha f g
    _ = inner ℝ (solve C ha g) (solve C ha f) := real_inner_comm _ _
    _ = inner ℝ (resolvent C ha g) f := (resolvent_pairing C ha g f).symm
    _ = _ := real_inner_comm _ _

theorem resolvent_positive (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    inner ℝ (resolvent C ha f) f = ‖solve C ha f‖^2 := by
  rw [resolvent_pairing,real_inner_self_eq_norm_sq]

/-- The exact energy balance uses every H1 competitor and arbitrary actual L2 data. -/
theorem solve_energy (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    ‖value C ha (solve C ha f)‖^2 + dirichlet C ha (solve C ha f) (solve C ha f) =
      inner ℝ f (resolvent C ha f) := by
  simpa only [real_inner_self_eq_norm_sq,resolvent_apply] using solve_weak C ha f (solve C ha f)

/-- The form equation gives the Euler equation of the full H1 quadratic functional. -/
theorem solve_minimizes (f : ThinPartAmbientWeakGraph.Scalar Γ h) (u : ScalarH1 C ha) :
    ‖u‖^2 - 2*inner ℝ f (value C ha u) =
      ‖solve C ha f‖^2 - 2*inner ℝ f (value C ha (solve C ha f)) + ‖u-solve C ha f‖^2 := by
  have hu := solve_weak C ha f u
  have hs := solve_weak C ha f (solve C ha f)
  dsimp only [dirichlet] at hu hs
  rw [norm_sub_sq_real]
  nlinarith [real_inner_self_eq_norm_sq (solve C ha f),real_inner_comm u (solve C ha f)]

variable [IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h)]

theorem dirichlet_constant (c : ℝ) (v : ScalarH1 C ha) :
    dirichlet C ha (ThinPartAmbientCentering.constant C ha c) v = 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [dirichlet_integral]
  apply integral_eq_zero_of_ae
  filter_upwards [ThinPartAmbientCentering.constant_gradient C ha c] with q hq
  simp only [hq,inner_zero_left,Pi.zero_apply]

theorem solve_constant (c : ℝ) : solve C ha (ThinPartAmbientCentering.constantValue (h := h) c) =
    ThinPartAmbientCentering.constant C ha c := by
  symm
  apply solve_unique
  intro v
  rw [dirichlet_constant,add_zero,ThinPartAmbientCentering.constant_value]

theorem resolvent_constant (c : ℝ) :
    resolvent C ha (ThinPartAmbientCentering.constantValue (h := h) c) =
      ThinPartAmbientCentering.constantValue (h := h) c := by
  rw [resolvent_apply,solve_constant,ThinPartAmbientCentering.constant_value]

/-- Mean preservation is derived by testing the actual constant, not postulated. -/
theorem resolvent_integral (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    (∫ q, resolvent C ha f q ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ q, f q ∂ThinPartAmbientVolume.metricVolume Γ h := by
  have he := resolvent_symmetric C ha f (ThinPartAmbientCentering.constantValue (h := h) 1)
  rw [resolvent_constant] at he
  have hp (a : ThinPartAmbientWeakGraph.Scalar Γ h) :
      inner ℝ a (ThinPartAmbientCentering.constantValue (h := h) 1) =
        ∫ q, a q ∂ThinPartAmbientVolume.metricVolume Γ h := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ThinPartAmbientCentering.constantValue_ae (h := h) 1] with q hq
    simp [hq]
  simpa only [hp] using he

theorem resolvent_mean_zero (f : ThinPartAmbientWeakGraph.Scalar Γ h)
    (hf : (∫ q, f q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0) :
    (∫ q, value C ha (solve C ha f) q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 := by
  simpa only [resolvent_apply] using (resolvent_integral C ha f).trans hf

/-- A genuine cyclic load has a nonzero weak solution; no finite-volume cyclic claim. -/
theorem genuine_cyclic_solve :
    let D := ThinPartAmbientL2.canonicalCover (periodGroup 1) (cyclic_localDisjoint 1)
    ∃ f : ThinPartAmbientWeakGraph.Scalar (periodGroup 1) (cyclic_localDisjoint 1),
      solve D (cyclic_analytic 1) f ≠ 0 := by
  let D := ThinPartAmbientL2.canonicalCover (periodGroup 1) (cyclic_localDisjoint 1)
  obtain ⟨u,hu,hm⟩ := genuine_cyclic_scalar
  refine ⟨value D (cyclic_analytic 1) u,?_⟩
  intro hz
  have he := solve_weak D (cyclic_analytic 1) (value D (cyclic_analytic 1) u) u
  rw [hz] at he
  have hv : value D (cyclic_analytic 1) 0 = 0 := by
    simpa only [inclusion_apply] using map_zero (inclusion D (cyclic_analytic 1))
  simp only [hv,inner_zero_left,dirichlet,inner_zero_left,sub_self,add_zero,real_inner_self_eq_norm_sq] at he
  linarith

end Bolza.ThinPartAmbientResolvent
