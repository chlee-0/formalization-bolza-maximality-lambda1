/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeBeltramiBounds
public import Bolza.Octahedral

/-! Unit coefficient directions in the real span of `NU` / `I • NU`.

`native_splitting_margin` takes the direction `nu` with four direction premises: a.e. strong
measurability, an a.e. bound `‖nu‖ ≤ Cs` with Cs fixed BEFORE R, the cone decomposition `hdec`
of `nu` in `NU` / `I • NU` with `∑ ys² = Y²`, and `0 ≤ X`, `0 ≤ Y`, `X² + Y² = 1`.
This module discharges all four for EVERY unit coefficient direction
`nu = ∑ x m • NU m + ∑ ys m • (I • NU m)`, `∑ x² + ∑ ys² = 1`, with
`X = √(∑ x²)`, `Y = √(∑ ys²)` and ONE Cs for all of them.

Generic: `sphereDir`, `sphere_hdec`, `sphere_unit`, `coeff_le_one`, `sphere_measurable`,
`sphere_bound`, `scaled_inputs`. Native: `native_uniform_bound` (ONE c for the six actual
columns, from `nu_bounds`) and `native_sphere_inputs`.

Normalization: the coefficient sphere is the source WP unit sphere only up to one positive
scale, because the six-column Gram of the selected source basis is a scalar
(`T3NativeWPGram.six_gram_scalar`). Matching that Gram's columns and measure to `NU` on
`mu0` is not done here. No family realization of the direction, chart/WP coverage, radius or
local maximality follows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeDirectionSphere
open Complex Set Topology MeasureTheory Bundle
open GluedCurve CurveAtlas
open scoped ENNReal Manifold ContDiff

section Generic
variable {X : Type*} [MeasurableSpace X] (vol : Measure X)

/-- The direction with real coefficients x on ν₁ and ys on ν₂. -/
def sphereDir (nu1 nu2 : Fin 3 → X → ℂ) (x ys : Fin 3 → ℝ) : X → ℂ :=
  ∑ m, x m • nu1 m + ∑ m, ys m • nu2 m

omit [MeasurableSpace X] in
theorem sphere_hdec (nu1 nu2 : Fin 3 → X → ℂ) (x ys : Fin 3 → ℝ) (η : ℝ) :
    η * Real.sqrt (∑ m, x m ^ 2) ≤ Real.sqrt (∑ m, ys m ^ 2) →
    ∃ x' ys' : Octahedral.Triple,
      sphereDir nu1 nu2 x ys = ∑ m, x' m • nu1 m + ∑ m, ys' m • nu2 m ∧
      ∑ m, ys' m ^ 2 = Real.sqrt (∑ m, ys m ^ 2) ^ 2 :=
  fun _ => ⟨x, ys, rfl, (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm⟩

theorem sphere_unit (x ys : Fin 3 → ℝ) (h : ∑ m, x m ^ 2 + ∑ m, ys m ^ 2 = 1) :
    0 ≤ Real.sqrt (∑ m, x m ^ 2) ∧ 0 ≤ Real.sqrt (∑ m, ys m ^ 2) ∧
      Real.sqrt (∑ m, x m ^ 2) ^ 2 + Real.sqrt (∑ m, ys m ^ 2) ^ 2 = 1 := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt (Finset.sum_nonneg fun m _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun m _ => sq_nonneg _), h]

theorem coeff_le_one (x ys : Fin 3 → ℝ) (h : ∑ m, x m ^ 2 + ∑ m, ys m ^ 2 = 1) (m : Fin 3) :
    |x m| ≤ 1 ∧ |ys m| ≤ 1 := by
  have hx : x m ^ 2 ≤ ∑ k, x k ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ m)
  have hy : ys m ^ 2 ≤ ∑ k, ys k ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (ys k)) (Finset.mem_univ m)
  have h1 : 0 ≤ ∑ k, x k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h2 : 0 ≤ ∑ k, ys k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  constructor
  · exact (sq_le_one_iff_abs_le_one _).mp (by linarith)
  · exact (sq_le_one_iff_abs_le_one _).mp (by linarith)

theorem sphere_measurable (nu1 nu2 : Fin 3 → X → ℂ)
    (hm1 : ∀ m, AEStronglyMeasurable (nu1 m) vol) (hm2 : ∀ m, AEStronglyMeasurable (nu2 m) vol)
    (x ys : Fin 3 → ℝ) : AEStronglyMeasurable (sphereDir nu1 nu2 x ys) vol := by
  unfold sphereDir
  refine AEStronglyMeasurable.add ?_ ?_
  · exact Finset.aestronglyMeasurable_sum _ fun m _ => (hm1 m).const_smul (x m)
  · exact Finset.aestronglyMeasurable_sum _ fun m _ => (hm2 m).const_smul (ys m)

theorem sphere_bound (nu1 nu2 : Fin 3 → X → ℂ) (c : ℝ)
    (hb1 : ∀ m, ∀ᵐ p ∂vol, ‖nu1 m p‖ ≤ c) (hb2 : ∀ m, ∀ᵐ p ∂vol, ‖nu2 m p‖ ≤ c)
    (x ys : Fin 3 → ℝ) (h : ∑ m, x m ^ 2 + ∑ m, ys m ^ 2 = 1) :
    ∀ᵐ p ∂vol, ‖sphereDir nu1 nu2 x ys p‖ ≤ 6 * c := by
  have h1 : ∀ᵐ p ∂vol, ∀ m, ‖nu1 m p‖ ≤ c := ae_all_iff.mpr hb1
  have h2 : ∀ᵐ p ∂vol, ∀ m, ‖nu2 m p‖ ≤ c := ae_all_iff.mpr hb2
  filter_upwards [h1, h2] with p q1 q2
  have hterm1 : ∀ m, ‖x m • nu1 m p‖ ≤ c := fun m => by
    rw [norm_smul, Real.norm_eq_abs]
    calc |x m| * ‖nu1 m p‖ ≤ 1 * c :=
          mul_le_mul (coeff_le_one x ys h m).1 (q1 m) (norm_nonneg _) zero_le_one
      _ = c := one_mul c
  have hterm2 : ∀ m, ‖ys m • nu2 m p‖ ≤ c := fun m => by
    rw [norm_smul, Real.norm_eq_abs]
    calc |ys m| * ‖nu2 m p‖ ≤ 1 * c :=
          mul_le_mul (coeff_le_one x ys h m).2 (q2 m) (norm_nonneg _) zero_le_one
      _ = c := one_mul c
  have e : sphereDir nu1 nu2 x ys p = ∑ m, x m • nu1 m p + ∑ m, ys m • nu2 m p := by
    simp [sphereDir, Finset.sum_apply]
  rw [e]
  calc ‖∑ m, x m • nu1 m p + ∑ m, ys m • nu2 m p‖
      ≤ ‖∑ m, x m • nu1 m p‖ + ‖∑ m, ys m • nu2 m p‖ := norm_add_le _ _
    _ ≤ ∑ m, ‖x m • nu1 m p‖ + ∑ m, ‖ys m • nu2 m p‖ :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ ∑ _m : Fin 3, c + ∑ _m : Fin 3, c :=
        add_le_add (Finset.sum_le_sum fun m _ => hterm1 m) (Finset.sum_le_sum fun m _ => hterm2 m)
    _ = 6 * c := by simp; ring

/-- The scaled direction `t • nu` keeps measurability and the bound `Cs * t`. -/
theorem scaled_inputs (nu : X → ℂ) (Cs t : ℝ) (ht : 0 ≤ t)
    (hnu : AEStronglyMeasurable nu vol) (hb : ∀ᵐ p ∂vol, ‖nu p‖ ≤ Cs) :
    AEStronglyMeasurable (t • nu) vol ∧ ∀ᵐ p ∂vol, ‖(t • nu) p‖ ≤ Cs * t := by
  refine ⟨hnu.const_smul t, ?_⟩
  filter_upwards [hb] with p hp
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_comm]
  exact mul_le_mul_of_nonneg_right hp ht

end Generic

section Native
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho

/-- ONE bound c for all six actual columns `NU m` and `I • NU m`. -/
theorem native_uniform_bound :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsFiniteMeasure mu0 := LocalMaximalityModelSourceTrial.finite_volume (gC:=G.metric)
      G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG
    ∃ c : ℝ, 0 ≤ c ∧ ∀ m : Fin 3,
      AEStronglyMeasurable (NU m) mu0 ∧ (∀ᵐ p ∂mu0, ‖NU m p‖ ≤ c) ∧
      AEStronglyMeasurable (I • NU m) mu0 ∧ ∀ᵐ p ∂mu0, ‖(I • NU m) p‖ ≤ c := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsFiniteMeasure mu0 := LocalMaximalityModelSourceTrial.finite_volume (gC:=G.metric)
    G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG
  have hm1 : ∀ m : Fin 3, AEStronglyMeasurable (NU m) mu0 := fun m =>
    (NativeBeltramiBounds.nu_bounds G m).1
  have hm2 : ∀ m : Fin 3, AEStronglyMeasurable (I • NU m) mu0 := fun m =>
    (NativeBeltramiBounds.nu_bounds G m).2.2.1
  have hb1 : ∀ m : Fin 3, ∃ c : ℝ, ∀ᵐ p ∂mu0, ‖NU m p‖ ≤ c := fun m =>
    (NativeBeltramiBounds.nu_bounds G m).2.1
  have hb2 : ∀ m : Fin 3, ∃ c : ℝ, ∀ᵐ p ∂mu0, ‖(I • NU m) p‖ ≤ c := fun m =>
    (NativeBeltramiBounds.nu_bounds G m).2.2.2
  choose c1 hc1 using hb1
  choose c2 hc2 using hb2
  refine ⟨∑ m, (|c1 m| + |c2 m|), Finset.sum_nonneg fun m _ => by positivity, fun m => ?_⟩
  have hle1 : c1 m ≤ ∑ k, (|c1 k| + |c2 k|) :=
    (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (Finset.single_le_sum (f := fun k => |c1 k| + |c2 k|) (fun k _ => by positivity)
        (Finset.mem_univ m)))
  have hle2 : c2 m ≤ ∑ k, (|c1 k| + |c2 k|) :=
    (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (Finset.single_le_sum (f := fun k => |c1 k| + |c2 k|) (fun k _ => by positivity)
        (Finset.mem_univ m)))
  refine ⟨hm1 m, ?_, hm2 m, ?_⟩
  · filter_upwards [hc1 m] with p hp using hp.trans hle1
  · filter_upwards [hc2 m] with p hp using hp.trans hle2

/-- ONE Cs serves EVERY unit coefficient direction in `NU` / `I • NU`: the direction
premises of `native_splitting_margin` (measurability, bound, `hdec`, X/Y) and the scaled
premises of `t • nu` hold with `X = √(∑ x²)`, `Y = √(∑ ys²)`. -/
theorem native_sphere_inputs :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsFiniteMeasure mu0 := LocalMaximalityModelSourceTrial.finite_volume (gC:=G.metric)
      G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ x ys : Fin 3 → ℝ, ∑ m, x m ^ 2 + ∑ m, ys m ^ 2 = 1 →
      let nu : Space → ℂ := ∑ m, x m • NU m + ∑ m, ys m • (I • NU m)
      AEStronglyMeasurable nu mu0 ∧ (∀ᵐ p ∂mu0, ‖nu p‖ ≤ Cs) ∧
      (∀ η : ℝ, η * Real.sqrt (∑ m, x m ^ 2) ≤ Real.sqrt (∑ m, ys m ^ 2) →
        ∃ x' ys' : Octahedral.Triple,
          nu = ∑ m, x' m • NU m + ∑ m, ys' m • (I • NU m) ∧
          ∑ m, ys' m ^ 2 = Real.sqrt (∑ m, ys m ^ 2) ^ 2) ∧
      0 ≤ Real.sqrt (∑ m, x m ^ 2) ∧ 0 ≤ Real.sqrt (∑ m, ys m ^ 2) ∧
      Real.sqrt (∑ m, x m ^ 2) ^ 2 + Real.sqrt (∑ m, ys m ^ 2) ^ 2 = 1 ∧
      ∀ t : ℝ, 0 ≤ t →
        AEStronglyMeasurable (t • nu) mu0 ∧ ∀ᵐ p ∂mu0, ‖(t • nu) p‖ ≤ Cs * t := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsFiniteMeasure mu0 := LocalMaximalityModelSourceTrial.finite_volume (gC:=G.metric)
    G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG
  obtain ⟨c, hc, hall⟩ := native_uniform_bound G
  refine ⟨6 * c, by positivity, fun x ys h => ?_⟩
  intro nu
  have hnu : AEStronglyMeasurable nu mu0 :=
    sphere_measurable mu0 NU (fun m => I • NU m) (fun m => (hall m).1) (fun m => (hall m).2.2.1)
      x ys
  have hb : ∀ᵐ p ∂mu0, ‖nu p‖ ≤ 6 * c :=
    sphere_bound mu0 NU (fun m => I • NU m) c (fun m => (hall m).2.1)
      (fun m => (hall m).2.2.2) x ys h
  obtain ⟨u1, u2, u3⟩ := sphere_unit x ys h
  exact ⟨hnu, hb, fun η => sphere_hdec NU (fun m => I • NU m) x ys η, u1, u2, u3,
    fun t ht => scaled_inputs mu0 nu (6 * c) t ht hnu hb⟩

end Native

section Example

/-- Nonvacuous instance of `sphere_bound`: on a point, ν₁ = 1, ν₂ = 0, x = e₀. -/
theorem example_bound :
    ∀ᵐ p ∂(Measure.dirac ()), ‖sphereDir (fun _ _ => (1 : ℂ)) (fun _ _ => 0)
      (Pi.single 0 1) 0 p‖ ≤ 6 * 1 :=
  sphere_bound (Measure.dirac ()) _ _ 1
    (fun _ => Filter.Eventually.of_forall fun _ => by simp)
    (fun _ => Filter.Eventually.of_forall fun _ => by simp) _ _ (by simp [Fin.sum_univ_three])

end Example

end Bolza.NativeDirectionSphere

run_cmd do
  for n in [``Bolza.NativeDirectionSphere.sphere_hdec,
      ``Bolza.NativeDirectionSphere.sphere_unit,
      ``Bolza.NativeDirectionSphere.coeff_le_one,
      ``Bolza.NativeDirectionSphere.sphere_measurable,
      ``Bolza.NativeDirectionSphere.sphere_bound,
      ``Bolza.NativeDirectionSphere.scaled_inputs,
      ``Bolza.NativeDirectionSphere.native_uniform_bound,
      ``Bolza.NativeDirectionSphere.native_sphere_inputs,
      ``Bolza.NativeDirectionSphere.example_bound] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeDirectionSphere.sphere_hdec
#print axioms Bolza.NativeDirectionSphere.sphere_unit
#print axioms Bolza.NativeDirectionSphere.coeff_le_one
#print axioms Bolza.NativeDirectionSphere.sphere_measurable
#print axioms Bolza.NativeDirectionSphere.sphere_bound
#print axioms Bolza.NativeDirectionSphere.scaled_inputs
#print axioms Bolza.NativeDirectionSphere.native_uniform_bound
#print axioms Bolza.NativeDirectionSphere.native_sphere_inputs
#print axioms Bolza.NativeDirectionSphere.example_bound
