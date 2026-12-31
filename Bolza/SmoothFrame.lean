/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.EquivariantDifferential

@[expose] public section
noncomputable section
namespace Bolza.SmoothFrame
open Complex Topology MeasureTheory
open scoped ContDiff Topology Manifold ENNReal ComplexConjugate
open GluedCurve CurveAtlas FrameChange
local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "R" => 𝓘(ℝ, ℝ)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (F : V →ₗ[ℝ] (Space → ℝ)) (hf : ∀ u, ContMDiff Ic R ω (F u))

/-- Actual manifold derivative of a specified coefficient-linear smooth family. -/
def differential (u : V) (p : Space) : TangentSpace Ic p →L[ℝ] ℝ := mfderiv Ic R (F u) p

include hf in
theorem has_differential (u : V) (p : Space) :
    HasMFDerivAt Ic R (F u) p (differential F u p) :=
  (((hf u).mdifferentiable (by simp)) p).hasMFDerivAt

include hf in
theorem tangent_continuous (u : V) : Continuous (tangentMap Ic R (F u)) :=
  (hf u).continuous_tangentMap (by simp)

def directional (Y : ∀ p : Space, TangentSpace Ic p) : V →ₗ[ℝ] (Space → ℝ) where
  toFun u p := differential F u p (Y p)
  map_add' u v := by
    ext p
    change (mfderiv Ic R (F (u + v)) p) (Y p) = _
    rw [map_add, mfderiv_add (((hf u).mdifferentiable (by simp)) p)
      (((hf v).mdifferentiable (by simp)) p)]
    rfl
  map_smul' r u := by
    ext p
    change (mfderiv Ic R (F (r • u)) p) (Y p) = _
    rw [map_smul, const_smul_mfderiv (((hf u).mdifferentiable (by simp)) p) r]
    rfl

/-- Covector coefficients in the already constructed actual local frames. -/
def covector (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (rho : ℝ) (D : TangentSpace Ic p →L[ℝ] ℝ) : ℂ :=
  (1/2 : ℂ) * ((D (LocalConformalFrame.frame i k p hp rho 0) : ℂ) -
    Complex.I * (D (LocalConformalFrame.frame i k p hp rho 1) : ℂ))

theorem covector_change (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source)
    (rho tau : ℝ) (hrho : 0 < rho) (htau : 0 < tau)
    (hc : rho = tau * ‖multiplier i j k l p‖ ^ 2) (D : TangentSpace Ic p →L[ℝ] ℝ) :
    covector j l p hq tau D = phase i j k l p * covector i k p hp rho D := by
  rw [covector, FrameChange.frame_zero i j k l p hp hq rho tau hrho htau hc,
    FrameChange.frame_one i j k l p hp hq rho tau hrho htau hc]
  simp only [map_add, map_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_neg, covector]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem covector_norm_sq (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (rho : ℝ) (D : TangentSpace Ic p →L[ℝ] ℝ) :
    4 * ‖covector i k p hp rho D‖ ^ 2 =
      (D (LocalConformalFrame.frame i k p hp rho 0)) ^ 2 +
      (D (LocalConformalFrame.frame i k p hp rho 1)) ^ 2 := by
  unfold covector
  rw [norm_mul, mul_pow, Complex.sq_norm
    ((D (LocalConformalFrame.frame i k p hp rho 0) : ℂ) -
      Complex.I * (D (LocalConformalFrame.frame i k p hp rho 1) : ℂ)), Complex.normSq_apply]
  norm_num [Complex.mul_re, Complex.mul_im]
  <;> ring

include hf in
theorem differential_in_coordinates (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (u : V) (v : ℂ) :
    differential F u p ((LocalConformalFrame.coordinates i k p hp).symm v) =
      fderiv ℝ (fun z => F u ((chart i k).symm z)) (chart i k p) v := by
  have he := mdifferentiable_of_mem_atlas (I := Ic) (chart_mem i k)
  have h := mfderiv_comp_apply_of_eq (chart i k p)
    (has_differential F hf u p).mdifferentiableAt
    (he.mdifferentiableAt_symm ((chart i k).map_source hp)) ((chart i k).left_inv hp) v
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ (fun z => F u ((chart i k).symm z)) (chart i k p) v =
    differential F u p ((LocalConformalFrame.coordinates i k p hp).symm v) at h
  exact h.symm

include hf in
/-- The density convention is rho |dz|²; the coefficient scales by 1/sqrt(rho). -/
theorem covector_formula (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (rho : ℝ) (u : V) :
    covector i k p hp rho (differential F u p) = ((1 / Real.sqrt rho : ℝ) : ℂ) *
      ((1/2 : ℂ) * ((fderiv ℝ (fun z => F u ((chart i k).symm z)) (chart i k p) 1 : ℂ) -
        Complex.I * (fderiv ℝ (fun z => F u ((chart i k).symm z)) (chart i k p) Complex.I : ℂ))) := by
  unfold covector LocalConformalFrame.frame
  rw [differential_in_coordinates F hf, differential_in_coordinates F hf]
  simp only [map_smul, smul_eq_mul, Complex.coe_orthonormalBasisOneI,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]
  ring

def localComponent (i : Bool) (k : Kind) (rho : FrameRegularity.Patch i k → ℝ)
    (j : Fin 2) (u : V) (p : FrameRegularity.Patch i k) : ℝ :=
  differential F u p.val (LocalConformalFrame.frame i k p.val p.property (rho p) j)

include hf in
theorem localComponent_continuous (i : Bool) (k : Kind) (rho : FrameRegularity.Patch i k → ℝ)
    (hr : Continuous rho) (hp : ∀ p, 0 < rho p) (j : Fin 2) (u : V) :
    Continuous (localComponent F i k rho j u) := by
  have h := (tangentBundleModelSpaceHomeomorph R).continuous.comp
    ((tangent_continuous F hf u).comp (FrameRegularity.frameSection_continuous i k rho hr hp j))
  exact continuous_snd.comp h

include hf in
theorem compact_component_bound (i : Bool) (k : Kind) (rho : FrameRegularity.Patch i k → ℝ)
    (hr : Continuous rho) (hp : ∀ p, 0 < rho p) (j : Fin 2) (u : V)
    (K : Set Space) (hK : IsCompact K) (hs : K ⊆ (chart i k).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : K,
      ‖localComponent F i k rho j u (FrameRegularity.lift i k K hs p)‖ ≤ B := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have ht := (localComponent_continuous F hf i k rho hr hp j u).comp
    (FrameRegularity.lift_continuous i k K hs)
  obtain ⟨B,hB⟩ := (isCompact_range ht.norm).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun p => (hB ⟨p,rfl⟩).trans (le_max_left _ _)⟩

variable (C : MeasurableFrame.Cover) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)

def frameDirectional (j : Fin 2) : V →ₗ[ℝ] (Space → ℝ) :=
  directional F hf (C.field (selectedDensity C rho) j)

theorem directional_of_mem (l : Fin 2) (u : V) {j : Fin C.n} {p : Space} (hp : p ∈ C.cell j) :
    frameDirectional F hf C rho l u p = localComponent F (C.side j) (C.kind j)
      (rho (C.side j) (C.kind j)) l u (C.cellLift j ⟨p,hp⟩) := by
  change differential F u p (C.field (selectedDensity C rho) l p) = _
  rw [C.field_of_mem _ l hp]
  rfl

theorem directional_eq_glue (l : Fin 2) (u : V) :
    frameDirectional F hf C rho l u = C.glue (fun j p =>
      localComponent F (C.side j) (C.kind j) (rho (C.side j) (C.kind j)) l u (C.cellLift j p)) := by
  funext p
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [directional_of_mem F hf C rho l u hj, C.glue_of_mem _ hj]

variable (hcont : ∀ i k, Continuous (rho i k)) (hpos : ∀ i k p, 0 < rho i k p)

include hcont hpos in
theorem directional_measurable (l : Fin 2) (u : V) : Measurable (frameDirectional F hf C rho l u) := by
  rw [directional_eq_glue F hf C rho l u]
  exact C.glue_measurable _ (fun j =>
    ((localComponent_continuous F hf _ _ _ (hcont _ _) (hpos _ _) l u).comp
      (C.cellLift_continuous j)).measurable)

include hcont hpos in
theorem directional_bound (l : Fin 2) (u : V) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖frameDirectional F hf C rho l u p‖ ≤ B := by
  choose B hBpos hB using (fun j => compact_component_bound F hf
    (C.side j) (C.kind j) (rho (C.side j) (C.kind j)) (hcont _ _) (hpos _ _) l u
    (closure (C.region j)) (C.compact_closure j) (C.sub_source j))
  obtain ⟨Q,hQ⟩ := (Set.finite_range B).bddAbove
  refine ⟨max Q 0,le_max_right _ _,?_⟩
  intro p
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [directional_of_mem F hf C rho l u hj]
  exact (hB j ⟨p,subset_closure (C.cell_subset j hj)⟩).trans
    ((hQ ⟨j,rfl⟩).trans (le_max_left _ _))

variable (vol : Measure Space) [IsFiniteMeasure vol]

include hcont hpos in
theorem directional_memLp (l : Fin 2) (u : V) (q : ℝ≥0∞) :
    MemLp (frameDirectional F hf C rho l u) q vol := by
  obtain ⟨B,_,hB⟩ := directional_bound F hf C rho hcont hpos l u
  exact MemLp.of_bound (directional_measurable F hf C rho hcont hpos l u).aestronglyMeasurable
    B (Filter.Eventually.of_forall hB)

/-- Actual normalized differential in the existing derived Borel orthonormal fields. -/
def coefficient : V →ₗ[ℝ] (Space → ℂ) :=
  GradientForm.normalizedGradient (frameDirectional F hf C rho 0) (frameDirectional F hf C rho 1)

theorem coefficient_of_mem (u : V) {j : Fin C.n} {p : Space} (hp : p ∈ C.cell j) :
    coefficient F hf C rho u p = covector (C.side j) (C.kind j) p
      (C.cellLift j ⟨p,hp⟩).property (rho (C.side j) (C.kind j) (C.cellLift j ⟨p,hp⟩))
      (differential F u p) := by
  change (1/2 : ℂ) * ((frameDirectional F hf C rho 0 u p : ℂ) -
    Complex.I * (frameDirectional F hf C rho 1 u p : ℂ)) = _
  rw [directional_of_mem F hf C rho 0 u hp, directional_of_mem F hf C rho 1 u hp]
  rfl

include hcont hpos in
theorem coefficient_memLp (u : V) (q : ℝ≥0∞) : MemLp (coefficient F hf C rho u) q vol :=
  ((directional_memLp F hf C rho hcont hpos vol 0 u q).ofReal.sub
    ((directional_memLp F hf C rho hcont hpos vol 1 u q).ofReal.const_mul Complex.I)).const_mul (1/2)

/-- Constants have zero actual covector in every assembled Borel frame. -/
theorem coefficient_constant (one : V) (t : ℝ) (hone : ∀ p, F one p = t) :
    coefficient F hf C rho one = 0 := by
  funext p
  have he : differential F one p = 0 := by
    change mfderiv Ic R (F one) p = _
    rw [show F one = (fun _ => t) from funext hone]
    exact mfderiv_const
  change (1/2 : ℂ) * ((differential F one p _ : ℂ) - Complex.I * (differential F one p _ : ℂ)) = 0
  rw [he]
  simp

end Bolza.SmoothFrame
