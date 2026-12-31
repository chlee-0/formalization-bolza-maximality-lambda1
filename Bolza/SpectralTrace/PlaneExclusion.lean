/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenfunctionMultiplierDisk
import Bolza.SpectralTrace.PlaneFrame
import Bolza.SpectralTrace.SigmaModeRowsL2
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! A stable plane without stable lines: its traces on the triangle generators, and its unit mode of degree two on a cell. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.PlaneExclusion

open Module MeasureTheory
open scoped UpperHalfPlane ContDiff Matrix InnerProductSpace
open EigenfunctionMultiplierDisk (upperCoordinates)
open PlaneFrame (restricted)
open SmallRepresentation (Stable Relations PlaneTraces plane_traces)

/-! ### The traces -/

section Traces
variable {D W : Type*} [Group D] [AddCommGroup W] [Module ℝ W] (U : Representation ℝ D W) {x y z : D}

/-- A subspace that is stable under two generators of finite order is stable under the group. -/
theorem stable_of_generators (hx : x ^ 8 = 1) (hy : y ^ 3 = 1) (hgen : Subgroup.closure {x, y} = ⊤) {L : Submodule ℝ W}
    (h1 : Stable L (U x)) (h2 : Stable L (U y)) (d : D) : Stable L (U d) := by
  have mul {g h : D} (hg : Stable L (U g)) (hh : Stable L (U h)) : Stable L (U (g * h)) := by
    intro w hw
    rw [map_mul, Module.End.mul_apply]
    exact hg _ (hh w hw)
  have pow {g : D} (hg : Stable L (U g)) (n : ℕ) : Stable L (U (g ^ n)) := by
    induction n with
    | zero => intro w hw; simpa using hw
    | succ n ih => rw [pow_succ]; exact mul ih hg
  have key : Stable L (U d) ∧ Stable L (U d⁻¹) := by
    have hd : d ∈ Subgroup.closure {x, y} := by rw [hgen]; trivial
    induction hd using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | hg
      · refine ⟨h1, ?_⟩
        rw [show g⁻¹ = g ^ 7 from inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact hx)]
        exact pow h1 7
      · rw [Set.mem_singleton_iff.mp hg]
        refine ⟨h2, ?_⟩
        rw [show y⁻¹ = y ^ 2 from inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact hy)]
        exact pow h2 2
    | one => constructor <;> · intro w hw; simpa using hw
    | mul g h _ _ hg hh => exact ⟨mul hg.1 hh.1, by rw [mul_inv_rev]; exact mul hh.2 hg.2⟩
    | inv g _ hg => exact ⟨hg.2, by rw [inv_inv]; exact hg.1⟩
  exact key.1

theorem restricted_pow {S : Submodule ℝ W} (hS : ∀ d, Stable S (U d)) (d : D) (n : ℕ) : (hS (d ^ n)).act = (hS d).act ^ n := by
  ext w
  rw [SmallRepresentation.Stable.act_pow, ← map_pow]
  rfl

/-- The traces of a stable plane if there is no stable line. -/
theorem traces (hx : x ^ 8 = 1) (hy : y ^ 3 = 1) (hz : z ^ 2 = 1) (hp : z * y * x = 1) (hgen : Subgroup.closure {x, y} = ⊤)
    (hline : ∀ L : Submodule ℝ W, (∀ d, Stable L (U d)) → finrank ℝ L ≠ 1)
    {S : Submodule ℝ W} (hS : ∀ d, Stable S (U d)) (hd : finrank ℝ S = 2) :
    PlaneTraces (hS x).act (hS y).act (hS z).act := by
  have R : Relations (U x) (U y) (U z) :=
    ⟨by rw [← map_pow, hx, map_one], by rw [← map_pow, hy, map_one], by rw [← map_pow, hz, map_one],
      by rw [← map_mul, ← map_mul, hp, map_one]⟩
  refine plane_traces (R.restrict (hS x) (hS y)) hd ?_
  rintro ⟨v, hv⟩ hne ⟨s, t, hs, ht⟩
  have hs' : U x v = s • v := congrArg Subtype.val hs
  have ht' : U y v = t • v := congrArg Subtype.val ht
  have line (g : D) (r : ℝ) (h : U g v = r • v) : Stable (Submodule.span ℝ {v}) (U g) := by
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, h, smul_comm]
    exact Submodule.smul_mem _ _ hw
  exact hline _ (stable_of_generators U hx hy hgen (line x s hs') (line y t ht')) (finrank_span_singleton fun h => hne (Subtype.ext h))

end Traces

/-! ### The mode -/

section Mode
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℍ → X} {F : Set ℍ}
  {Γ : Type*} [Group Γ] [MulAction Γ ℍ]

theorem continuous_lift {f : ℍ → ℝ} (hf : ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet) : Continuous f := by
  have h := hf.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun w => w.im_pos
  refine h.congr fun w => ?_
  simp

/-- Lifts of `√24` times an orthonormal basis of the plane give a unit mode on a cell with one forty-eighth of the mass. -/
theorem exists_plane_mode [(volume : Measure ℍ).IsOpenPosMeasure] {b : Fin 2 → Lp ℝ 2 μ} (hb : Orthonormal ℝ b) (χ : Γ →* Matrix.unitaryGroup (Fin 2) ℂ)
    (R : Γ → Matrix (Fin 2) (Fin 2) ℝ) (hχ : ∀ γ, (χ γ).val = (R γ).map Complex.ofReal)
    (hcont : ∀ γ : Γ, Continuous fun z : ℍ => γ • z) (hvol : ∀ γ : Γ, MeasurePreserving (fun z : ℍ => γ • z) volume volume)
    (hdeck : ∀ (γ : Γ) j, (fun z => b j (p (γ • z))) =ᵐ[volume] fun z => ∑ i, R γ j i * b i (p z))
    (hcell : ∀ g : X → ℝ, Integrable g μ → (∀ γ : Γ, (fun z => g (p (γ • z))) =ᵐ[volume] fun z => g (p z)) →
      IntegrableOn (g ∘ p) F ∧ (48 : ℝ) * (∫ z in F, g (p z)) = ∫ x, g x ∂μ)
    {e : ℝ} {f : Fin 2 → ℍ → ℝ}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet)
    (hfb : ∀ j, f j =ᵐ[volume] fun z => Real.sqrt 24 * b j (p z))
    (hfe : ∀ j z, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun w => (f j w : ℂ)) z = (e : ℂ) * (f j z : ℂ)) :
    ∃ (v : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume.restrict F)) (u : ℍ → Fin 2 → ℂ), ‖v‖ = 1 ∧
      (∀ (γ : Γ) w, u (γ • w) = (χ γ).val *ᵥ u w) ∧
      (∀ i, ContDiffOn ℝ 2 (upperCoordinates (fun w => u w i)) UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ i w, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u a i) w = (e : ℂ) * u w i) ∧
      (v : ℍ → EuclideanSpace ℂ (Fin 2)) =ᵐ[volume.restrict F] fun w => WithLp.toLp 2 (u w) := by
  have hc (j) := continuous_lift (hf j)
  have hs : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  -- pointwise equivariance
  have heq (γ : Γ) (j) (z : ℍ) : f j (γ • z) = ∑ i, R γ j i * f i z := by
    have hae : (fun z : ℍ => f j (γ • z)) =ᵐ[volume] fun z => ∑ i, R γ j i * f i z := by
      filter_upwards [(hvol γ).quasiMeasurePreserving.ae (hfb j), ae_all_iff.mpr hfb, hdeck γ j] with z h1 h2 h3
      rw [h1, h3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [h2 i]; ring
    exact congrFun (((hc j).comp (hcont γ)).ae_eq_iff_eq volume (by fun_prop) |>.mp hae) z
  -- the mass
  let g (x : X) : ℝ := ∑ j, b j x ^ 2
  have hgi (j) : Integrable (fun x => b j x ^ 2) μ := (Lp.memLp (b j)).integrable_sq
  have hg : ∫ x, g x ∂μ = 2 := by
    have h (j) : ∫ x, b j x ^ 2 ∂μ = 1 := by
      have h1 : ⟪b j, b j⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb.1 j, one_pow]
      rw [← h1, L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [pow_two])
    rw [integral_finsetSum _ fun j _ => hgi j]
    simp [h]
  have hinv (γ : Γ) : (fun z => g (p (γ • z))) =ᵐ[volume] fun z => g (p z) := by
    have ho : (R γ)ᵀ * R γ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp (χ γ).2
      rw [hχ] at h
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply] at hij
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
      refine Complex.ofReal_injective ?_
      rw [apply_ite Complex.ofReal]
      push_cast
      exact hij
    have h00 := congrFun (congrFun ho 0) 0
    have h01 := congrFun (congrFun ho 0) 1
    have h11 := congrFun (congrFun ho 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h11
    norm_num at h00 h01 h11
    filter_upwards [hdeck γ 0, hdeck γ 1] with z h0 h1
    simp only [g, Fin.sum_univ_two] at h0 h1 ⊢
    rw [h0, h1]
    linear_combination b 0 (p z) ^ 2 * h00 + 2 * b 0 (p z) * b 1 (p z) * h01 + b 1 (p z) ^ 2 * h11
  obtain ⟨hgF, hmass⟩ := hcell g (integrable_finsetSum _ fun j _ => hgi j) hinv
  -- the mode
  let u (z : ℍ) (i : Fin 2) : ℂ := (f i z : ℂ)
  have hnorm (z : ℍ) : ‖(WithLp.toLp 2 (u z) : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = ∑ j, f j z ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by simp [u]
  have hae : (fun z => ‖(WithLp.toLp 2 (u z) : EuclideanSpace ℂ (Fin 2))‖ ^ 2) =ᵐ[volume.restrict F] fun z => 24 * g (p z) := by
    filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hfb)] with z h
    rw [hnorm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h j, mul_pow, hs]
  have huc : Continuous fun z => (WithLp.toLp 2 (u z) : EuclideanSpace ℂ (Fin 2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => Complex.continuous_ofReal.comp (hc j))
  have hmem : MemLp (fun z => (WithLp.toLp 2 (u z) : EuclideanSpace ℂ (Fin 2))) 2 (volume.restrict F) :=
    (memLp_two_iff_integrable_sq_norm huc.aestronglyMeasurable).mpr ((hgF.const_mul 24).congr hae.symm)
  refine ⟨hmem.toLp, u, ?_, fun γ w => ?_, fun i => ?_, fun i w => hfe i w, hmem.coeFn_toLp⟩
  · have h : ‖hmem.toLp‖ ^ 2 = 1 := by
      rw [SigmaModeRowsL2.norm_sq_eq_integral_of_ae _ _ hmem.coeFn_toLp, integral_congr_ae hae, integral_const_mul]
      linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  · funext j
    simp only [u, heq, hχ, Matrix.mulVec, dotProduct, Matrix.map_apply]
    push_cast
    rfl
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn ((hf i).of_le (by simp))

end Mode

end Bolza.SpectralTrace.PlaneExclusion

#print axioms Bolza.SpectralTrace.PlaneExclusion.stable_of_generators
#print axioms Bolza.SpectralTrace.PlaneExclusion.traces
#print axioms Bolza.SpectralTrace.PlaneExclusion.exists_plane_mode
