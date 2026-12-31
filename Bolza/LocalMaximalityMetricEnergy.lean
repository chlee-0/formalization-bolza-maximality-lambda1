/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceMetricAction
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
@[expose] public section
open Topology Filter Bundle Set
open scoped Manifold ContDiff ENNReal
open Bolza.ThinPartFermi
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityMetricEnergy
local notation "P" => 𝓘(ℝ,Plane)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M]

/-- Actual tangent coordinates have a local upper norm bound for the installed metric. -/
theorem coord_upper (g : RiemannianBundle (fun p : M => TangentSpace P p))
    (hg : letI := g; IsContinuousRiemannianBundle Plane (TangentSpace P : M → Type _)) (x : M) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, ∀ v : Plane,
      ‖((trivializationAt Plane (TangentSpace P : M → Type _) x) ⟨y,v⟩).2‖ ≤
        C * Real.sqrt (g.g.inner y v v) := by
  let := g
  let := hg
  obtain ⟨C,hC,H⟩ := eventually_norm_trivializationAt_lt Plane (TangentSpace P : M → Type _) x
  refine ⟨C,hC,?_⟩
  filter_upwards [H,(trivializationAt Plane (TangentSpace P : M → Type _) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy hby
  intro v
  have h := ((trivializationAt Plane (TangentSpace P : M → Type _) x).continuousLinearMapAt ℝ y).le_opNorm (v : TangentSpace P y)
  have hn : @norm (TangentSpace P y) _ v = Real.sqrt (g.g.inner y v v) := @norm_eq_sqrt_real_inner (TangentSpace P y) _ _ v
  rw [hn,Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hby] at h
  exact h.trans (mul_le_mul_of_nonneg_right hy.le (Real.sqrt_nonneg _))

/-- The inverse coordinate map has a local bound in the same installed metric. -/
theorem coord_lower (g : RiemannianBundle (fun p : M => TangentSpace P p))
    (hg : letI := g; IsContinuousRiemannianBundle Plane (TangentSpace P : M → Type _)) (x : M) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, ∀ w : Plane,
      Real.sqrt (g.g.inner y
        ((trivializationAt Plane (TangentSpace P : M → Type _) x).symm y w)
        ((trivializationAt Plane (TangentSpace P : M → Type _) x).symm y w)) ≤ C * ‖w‖ := by
  let := g
  let := hg
  obtain ⟨C,hC,H⟩ := eventually_norm_symmL_trivializationAt_lt Plane (TangentSpace P : M → Type _) x
  refine ⟨C,hC,?_⟩
  filter_upwards [H,(trivializationAt Plane (TangentSpace P : M → Type _) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy hby
  intro w
  have h := ((trivializationAt Plane (TangentSpace P : M → Type _) x).symmL ℝ y).le_opNorm w
  rw [Trivialization.symmL_apply _ hby] at h
  have hn : ‖((trivializationAt Plane (TangentSpace P : M → Type _) x).symm y w : TangentSpace P y)‖ =
      Real.sqrt (g.g.inner y _ _) := norm_eq_sqrt_real_inner _
  rw [hn] at h
  exact h.trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))

/-- Two actual continuous metrics compare on a common tangent trivialization. -/
theorem local_comparison (g0 gh : RiemannianBundle (fun p : M => TangentSpace P p))
    (h0 : letI := g0; IsContinuousRiemannianBundle Plane (TangentSpace P : M → Type _))
    (hh : letI := gh; IsContinuousRiemannianBundle Plane (TangentSpace P : M → Type _)) (x : M) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, ∀ v : Plane,
      Real.sqrt (gh.g.inner y v v) ≤ C * Real.sqrt (g0.g.inner y v v) := by
  obtain ⟨A,hA,HA⟩ := coord_upper g0 h0 x
  obtain ⟨B,hB,HB⟩ := coord_lower gh hh x
  refine ⟨B*A,mul_pos hB hA,?_⟩
  filter_upwards [HA,HB,(trivializationAt Plane (TangentSpace P : M → Type _) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy hz hby
  intro v
  let t := trivializationAt Plane (TangentSpace P : M → Type _) x
  have hi : t.symm y (t ⟨y,v⟩).2 = v := t.symm_apply_apply_mk hby v
  have H := hz (t ⟨y,v⟩).2
  rw [hi] at H
  exact H.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hy v) hB.le)

/-- Compactness gives one memberwise square-energy comparison constant. -/
theorem compact_comparison [CompactSpace M]
    (g0 gh : RiemannianBundle (fun p : M => TangentSpace P p))
    (h0 : letI := g0; IsContinuousRiemannianBundle Plane (TangentSpace P : M → Type _))
    (hh : letI := gh; IsContinuousRiemannianBundle Plane (TangentSpace P : M → Type _)) :
    ∃ C > 0, ∀ y (v : Plane), gh.g.inner y v v ≤ C * g0.g.inner y v v := by
  classical
  choose K hK HK using (fun x : M => local_comparison g0 gh h0 hh x)
  let U := fun x => {y : M | ∀ v : Plane,
    Real.sqrt (gh.g.inner y v v) ≤ K x * Real.sqrt (g0.g.inner y v v)}
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => HK x)
  let C := 1 + ∑ x ∈ t, K x
  have hsum : 0 ≤ ∑ x ∈ t, K x := Finset.sum_nonneg (fun x _ => (hK x).le)
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C ^ 2,pow_pos hC _,?_⟩
  intro y v
  obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  have hKle : K x ≤ C := by
    have H := Finset.single_le_sum (fun x (_ : x ∈ t) => (hK x).le) hx
    dsimp [C]
    linarith
  have H := (hy v).trans (mul_le_mul_of_nonneg_right hKle (Real.sqrt_nonneg _))
  have hn0 : 0 ≤ g0.g.inner y v v := by
    let := g0
    exact @real_inner_self_nonneg (TangentSpace P y) _ _ v
  have hnh : 0 ≤ gh.g.inner y v v := by
    let := gh
    exact @real_inner_self_nonneg (TangentSpace P y) _ _ v
  have Hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC.le (Real.sqrt_nonneg _))).2 H
  simpa only [mul_pow,Real.sq_sqrt hn0,Real.sq_sqrt hnh] using Hs

/-- The actual metric pairing and Cauchy-Schwarz control transformed energy. -/
theorem pairing_energy (g0 gh : RiemannianBundle (fun p : M => TangentSpace P p))
    (J : M → Plane →ₗ[ℝ] Plane)
    (hJ : ∀ p v w, gh.g.inner p (J p v) w = g0.g.inner p v w)
    (K : ℝ) (hK : ∀ p v, g0.g.inner p v v ≤ K * gh.g.inner p v v)
    (p : M) (v : Plane) : gh.g.inner p (J p v) (J p v) ≤ K * g0.g.inner p v v := by
  have hx : 0 ≤ gh.g.inner p (J p v) (J p v) := by
    let := gh
    exact @real_inner_self_nonneg (TangentSpace P p) _ _ (J p v)
  have ha : 0 ≤ g0.g.inner p v v := by
    let := g0
    exact @real_inner_self_nonneg (TangentSpace P p) _ _ v
  have hcs : g0.g.inner p v (J p v) * g0.g.inner p v (J p v) ≤
      g0.g.inner p v v * g0.g.inner p (J p v) (J p v) := by
    let := g0
    exact @real_inner_mul_inner_self_le (TangentSpace P p) _ _ v (J p v)
  rw [← hJ p v (J p v)] at hcs
  have H := mul_le_mul_of_nonneg_left (hK p (J p v)) ha
  by_cases hz : gh.g.inner p (J p v) (J p v) = 0
  · rw [hz]
    have HK := hK p v
    have hv : 0 ≤ gh.g.inner p v v := by
      let := gh
      exact @real_inner_self_nonneg (TangentSpace P p) _ _ v
    by_cases hk : 0 ≤ K
    · exact mul_nonneg hk ha
    · have ha0 : g0.g.inner p v v = 0 := by nlinarith
      rw [ha0,mul_zero]
  · have hp := lt_of_le_of_ne hx (Ne.symm hz)
    nlinarith

/-- Actual continuous metric evaluation sends a Borel total section to measurable energy. -/
theorem energy_measurable [MeasurableSpace M]
    (g : RiemannianBundle (fun p : M => TangentSpace P p))
    (hg : letI := g; IsContinuousRiemannianBundle Plane (TangentSpace P : M → Type _))
    (V : M → Plane)
    (hV : @Measurable M (TangentBundle P M) inferInstance (borel _)
      (fun p => (⟨p,V p⟩ : TangentBundle P M))) :
    Measurable (fun p => g.g.inner p (V p) (V p)) := by
  let := g
  let := hg
  have H : Continuous (fun u : TangentBundle P M => g.g.inner u.proj u.2 u.2) :=
    continuous_id.inner_bundle continuous_id
  exact H.borel_measurable.comp hV

/-- Finite measure domination and actual metric comparison admit transformed square energy. -/
theorem square_energy [CompactSpace M] [MeasurableSpace M]
    (g0 gh : RiemannianBundle (fun p : M => TangentSpace P p))
    (h0 : letI := g0; IsContinuousRiemannianBundle Plane (TangentSpace P : M → Type _))
    (hh : letI := gh; IsContinuousRiemannianBundle Plane (TangentSpace P : M → Type _))
    (J : M → Plane →ₗ[ℝ] Plane)
    (hJ : ∀ p v w, gh.g.inner p (J p v) w = g0.g.inner p v w)
    {mu nu : MeasureTheory.Measure M} {c : ℝ≥0∞} (hc : c ≠ ⊤) (hle : nu ≤ c • mu)
    (V : M → Plane)
    (hV : @Measurable M (TangentBundle P M) inferInstance (borel _)
      (fun p => (⟨p,J p (V p)⟩ : TangentBundle P M)))
    (hE : MeasureTheory.Integrable (fun p => g0.g.inner p (V p) (V p)) mu) :
    MeasureTheory.Integrable (fun p => gh.g.inner p (J p (V p)) (J p (V p))) nu := by
  obtain ⟨K,hK,HK⟩ := compact_comparison gh g0 hh h0
  have H := ((hE.smul_measure hc).mono_measure hle).const_mul K
  refine H.mono' (energy_measurable gh hh _ hV).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro p
  have hn : 0 ≤ gh.g.inner p (J p (V p)) (J p (V p)) := by
    let := gh
    exact @real_inner_self_nonneg (TangentSpace P p) _ _ (J p (V p))
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact pairing_energy g0 gh J hJ K HK p (V p)

end Bolza.LocalMaximalityMetricEnergy
run_cmd do
  for name in [``Bolza.LocalMaximalityMetricEnergy.coord_upper,
      ``Bolza.LocalMaximalityMetricEnergy.coord_lower,
      ``Bolza.LocalMaximalityMetricEnergy.local_comparison,
      ``Bolza.LocalMaximalityMetricEnergy.compact_comparison,
      ``Bolza.LocalMaximalityMetricEnergy.pairing_energy,
      ``Bolza.LocalMaximalityMetricEnergy.energy_measurable,
      ``Bolza.LocalMaximalityMetricEnergy.square_energy] do
    let info ← Lean.getConstInfo name
    if info.type.hasSorry then Lean.throwError m!"{name}: recovery in type"
    match info with
    | .thmInfo thm => if thm.value.hasSorry then Lean.throwError m!"{name}: recovery in proof"
    | _ => Lean.throwError m!"{name}: expected theorem"
