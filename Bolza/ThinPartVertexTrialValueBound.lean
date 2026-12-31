/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexResidualBound

/-! Actual source coordinate and finite axial trial value majorants.
Bounds for the derivative-defined continued Laplacian remain separate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexTrialValueBound
open Set Complex MeasureTheory
open ThinPartComplexVertex (height data safe root)
local notation "CP" => ℂ × ℂ
local notation "CW" => (Fin 3 → ℂ) × (Fin 3 → ℂ)
local notation "D" => ThinPartVertexEffectiveEllipse.productDomain

theorem source_bounds (p : CP) (hp : p∈D) :
    ‖p.1‖≤1/250 ∧ ‖p.1*tan p.2‖≤2/25 := by
  have hs := ThinPartVertexEffectiveEllipse.radial_ellipse_bound p.1 hp.1
  have ha := ThinPartVertexEffectiveEllipse.angular_ellipse_bounds p.2 hp.2
  have ht := (ThinPartVertexEffectiveEllipse.angle_strip p.2 ha.1 ha.2).2
  refine ⟨hs,?_⟩
  rw [norm_mul]
  have hm := mul_le_mul hs ht (norm_nonneg _) (by norm_num : (0:ℝ)≤1/250)
  nlinarith

/-- Both source square roots have quantitative bounds without a sign substitution. -/
theorem root_bounds (w : ℂ) (hw : ‖w‖≤2/25) :
    1/2≤‖root (1+w^2)‖ ∧ ‖root (1+w^2)‖≤2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg w) hw 2
  have hr : 0<(1+w^2:ℂ).re := by
    have hn := Complex.abs_re_le_norm (w^2)
    rw [norm_pow] at hn
    have he : (1+w^2:ℂ).re=1+(w^2).re := by simp
    nlinarith [(abs_le.mp hn).1]
  have he := congrArg norm (ThinPartComplexVertex.root_sq (1+w^2)
    (Complex.mem_slitPlane_iff.mpr (Or.inl hr)))
  rw [norm_pow] at he
  have hu := norm_add_le (1:ℂ) (w^2)
  rw [norm_one,norm_pow] at hu
  have hl := norm_sub_norm_le (1:ℂ) (1+w^2)
  have hdiff : (1:ℂ)-(1+w^2)= -w^2 := by ring
  rw [norm_one,hdiff,norm_neg,norm_pow] at hl
  constructor <;> nlinarith [norm_nonneg (root (1+w^2))]

theorem height_upper (p : CP) (hp : p∈D) : ‖height p‖≤2 := by
  have hs := source_bounds p hp
  have hs2 := pow_le_pow_left₀ (norm_nonneg _) hs.1 2
  have ht2 := pow_le_pow_left₀ (norm_nonneg _) hs.2 2
  have h1 := norm_add_le (1:ℂ) (p.1^2)
  have h2 := norm_add_le (1+p.1^2) ((p.1*tan p.2)^2)
  rw [norm_one,norm_pow] at h1
  rw [norm_pow] at h2
  have he := congrArg norm (ThinPartComplexVertex.height_sq p
    (ThinPartVertexEffectiveEllipse.product_admission p hp).1)
  rw [norm_pow] at he
  change ‖height p‖^2=‖1+p.1^2+(p.1*tan p.2)^2‖ at he
  nlinarith [norm_nonneg (height p)]

theorem radius_upper (p : CP) (hp : p∈D) :
    ‖ThinPartVertexResidualDensity.radius p‖≤1/125 := by
  have hs := (source_bounds p hp).1
  have hc := ThinPartVertexResidualBound.ellipse_cosine_lower p hp
  rw [ThinPartVertexResidualDensity.radius,norm_div]
  apply (div_le_iff₀ (by linarith : 0<‖cos p.2‖)).2
  nlinarith

/-- Every literal P and Q coordinate has norm at most4 on the full product. -/
theorem coordinate_bounds (p : CP) (hp : p∈D) :
    (∀ i : Fin 3,‖(data p).1 i‖≤4) ∧ (∀ i : Fin 3,‖(data p).2 i‖≤4) := by
  have hs := source_bounds p hp
  have hn := ThinPartVertexResidualBound.ellipse_height_lower p hp
  have hn0 : 0<‖height p‖ := by linarith
  have hroot0 := (root_bounds (p.1*tan p.2) hs.2).2
  have hroot1 := (root_bounds p.1 (by linarith [hs.1])).2
  have hrad := radius_upper p hp
  constructor
  · intro i
    fin_cases i
    · change ‖p.1/height p‖≤4
      rw [norm_div]
      apply (div_le_iff₀ hn0).2
      linarith [hs.1]
    · change ‖p.1*tan p.2/height p‖≤4
      rw [norm_div]
      apply (div_le_iff₀ hn0).2
      linarith [hs.2]
    · change ‖1/height p‖≤4
      rw [norm_div,norm_one]
      apply (div_le_iff₀ hn0).2
      linarith
  · intro i
    fin_cases i
    · change ‖root (1+(p.1*tan p.2)^2)/height p‖≤4
      rw [norm_div]
      apply (div_le_iff₀ hn0).2
      linarith
    · change ‖root (1+p.1^2)/height p‖≤4
      rw [norm_div]
      apply (div_le_iff₀ hn0).2
      linarith
    · change ‖ThinPartVertexResidualDensity.radius p/height p‖≤4
      rw [norm_div]
      apply (div_le_iff₀ hn0).2
      linarith

/-- Only the two unselected source roots are inverted in the regularized operator. -/
theorem unselected_inverse_bounds (p : CP) (hp : p∈D) :
    ‖((data p).2 0)⁻¹‖≤4 ∧ ‖((data p).2 1)⁻¹‖≤4 := by
  have hs := source_bounds p hp
  have hN := height_upper p hp
  have h0 := (root_bounds (p.1*tan p.2) hs.2).1
  have h1 := (root_bounds p.1 (by linarith [hs.1])).1
  constructor
  · change ‖(root (1+(p.1*tan p.2)^2)/height p)⁻¹‖≤4
    rw [inv_div,norm_div]
    apply (div_le_iff₀ (by linarith : 0<‖root (1+(p.1*tan p.2)^2)‖)).2
    nlinarith
  · change ‖(root (1+p.1^2)/height p)⁻¹‖≤4
    rw [inv_div,norm_div]
    apply (div_le_iff₀ (by linarith : 0<‖root (1+p.1^2)‖)).2
    nlinarith

/-- Sum of actual coefficient norms with the exact total axial monomial degree. -/
def valueMajorant {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) : ℝ :=
  ∑ l∈s,‖coef l‖*(4:ℝ)^(2*a l+1+4*b l+(c l:ℕ)+2*(d l:ℕ))

theorem valueMajorant_nonneg {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) : 0≤valueMajorant s coef a b c d := by
  unfold valueMajorant
  exact Finset.sum_nonneg (fun l hl => mul_nonneg (norm_nonneg _) (by positivity))

/-- Exact finiteTrial formula is bounded on any coordinate box with radius4. -/
theorem trial_bound {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (w : CW)
    (hP : ∀ n,‖w.1 n‖≤4) (hQ : ∀ n,‖w.2 n‖≤4) :
    ‖ThinPartComplexResidual.finiteTrial s coef a b c d i j k w‖≤valueMajorant s coef a b c d := by
  unfold ThinPartComplexResidual.finiteTrial valueMajorant
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro l hl
  rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,norm_mul,
    norm_pow,norm_pow,norm_pow,norm_pow,norm_mul]
  have hp : ‖w.1 k‖^(2*a l+1)*(‖w.1 i‖^2*‖w.1 j‖^2)^(b l)*
      ‖w.2 k‖^(c l:ℕ)*(‖w.2 i‖*‖w.2 j‖)^(d l:ℕ)≤
      (4:ℝ)^(2*a l+1)*(4^2*4^2)^(b l)*4^(c l:ℕ)*(4*4)^(d l:ℕ) := by
    gcongr <;> first | exact hP _ | exact hQ _
  have hm := mul_le_mul_of_nonneg_left hp (norm_nonneg (coef l))
  convert hm using 1 <;> simp only [mul_pow,←pow_mul,←pow_add] <;> congr 2 <;> omega

theorem ellipse_trial_bound {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) :
    ∀ p∈D,‖ThinPartComplexResidual.finiteTrial s coef a b c d i j k (data p)‖≤valueMajorant s coef a b c d := by
  intro p hp
  exact trial_bound s coef a b c d i j k (data p) (coordinate_bounds p hp).1 (coordinate_bounds p hp).2

/-- Only the actual continued-Laplacian bound remains as a trial analytic input. -/
theorem finite_residual_bound {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (L0 : ℝ) (hL : 0≤L0)
    (hflat : ∀ p∈D,‖ThinPartComplexResidual.flatExtension (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) p‖≤L0) :
    ∀ p∈D,‖ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) p‖≤
        ThinPartVertexResidualBound.budget sigma L0 (valueMajorant s coef a b c d) :=
  ThinPartVertexResidualBound.finite_residual_bound s coef a b c d i j k sigma L0 _ hL
    (valueMajorant_nonneg s coef a b c d) hflat (ellipse_trial_bound s coef a b c d i j k)

theorem endpoint_correction {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) (L0 : ℝ) (hL : 0≤L0)
    (hflat : ∀ p∈D,‖ThinPartComplexResidual.flatExtension (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) p‖≤L0)
    (t : ℝ) (ht : |t-Real.pi/4|≤Real.pi/1760) :
    let F := ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)
    ‖(∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),∫ y in (0:ℝ)..t,F (x,y))-
      (∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),∫ y in (0:ℝ)..(Real.pi/4),F (x,y))‖≤
      |t-Real.pi/4| *((1/1000:ℝ)-(-(1/1000:ℝ)))*
        ThinPartVertexResidualBound.budget sigma L0 (valueMajorant s coef a b c d) :=
  ThinPartVertexResidualBound.endpoint_correction s coef a b c d i j k sigma L0 _ hL
    (valueMajorant_nonneg s coef a b c d) hflat (ellipse_trial_bound s coef a b c d i j k) t ht

/-- A literal finite axial branch trial with nonzero coefficients. -/
theorem singleton_model :
    let s : Finset Unit := {()}
    let coef : Unit → ℂ := fun _ => 1
    let a : Unit → ℕ := fun _ => 0
    let b : Unit → ℕ := fun _ => 0
    let c : Unit → Fin 2 := fun _ => 1
    let d : Unit → Fin 2 := fun _ => 0
    valueMajorant s coef a b c d=16 ∧
      (∀ w : CW,ThinPartComplexResidual.finiteTrial s coef a b c d 0 1 2 w=w.1 2*w.2 2) ∧
      ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density 0
        (ThinPartComplexResidual.finiteTrial s coef a b c d 0 1 2)
        (ThinPartComplexVertex.ofReal (0,0))≠0 := by
  dsimp only
  have he : ThinPartComplexResidual.finiteTrial ({()}:Finset Unit) (fun _ => 1)
      (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) 0 1 2=
      (fun w : CW => w.1 2*w.2 2) := by
    funext w
    simp [ThinPartComplexResidual.finiteTrial]
  refine ⟨by norm_num [valueMajorant],?_,?_⟩
  · intro w;rw [he]
  · rw [he]
    exact ThinPartVertexResidualBound.vertex_model.1

end Bolza.ThinPartVertexTrialValueBound
