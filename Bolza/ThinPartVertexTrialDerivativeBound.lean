/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexOperatorBound

/-! Actual finite axial coefficient derivative bounds on the preserved complex product. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexTrialDerivativeBound
open Set Complex MeasureTheory
open scoped ContDiff
open ThinPartComplexResidual (Pdir Qdir Pproj Qproj)
local notation "CW" => (Fin 3 → ℂ) × (Fin 3 → ℂ)
local notation "CP" => ℂ × ℂ
local notation "D" => ThinPartVertexEffectiveEllipse.productDomain

/-- Concrete value and actual first/ordered-second norms in every unit direction. -/
def jetBound (F : CW → ℂ) (n : ℕ) (z : CW) : Prop :=
  ‖F z‖≤(4:ℝ)^n ∧
    (∀ u : CW,‖u‖≤1 → ‖fderiv ℂ F z u‖≤(n:ℝ)*4^n) ∧
    (∀ u v : CW,‖u‖≤1 → ‖v‖≤1 →
      ‖fderiv ℂ (fderiv ℂ F) z u v‖≤(n:ℝ)^2*4^n)

theorem first_mul (F G : CW → ℂ) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (z u : CW) :
    fderiv ℂ (fun y => F y*G y) z u=F z*fderiv ℂ G z u+G z*fderiv ℂ F z u := by
  rw [fderiv_fun_mul (hF z) (hG z)]
  simp [add_apply,smul_apply,smul_eq_mul]

/-- Both ordered mixed terms are differentiated; no Hessian symmetry is invoked. -/
theorem second_mul (F G : CW → ℂ) (hF : ContDiff ℂ 2 F) (hG : ContDiff ℂ 2 G)
    (z u v : CW) :
    fderiv ℂ (fderiv ℂ (fun y => F y*G y)) z u v=
      F z*fderiv ℂ (fderiv ℂ G) z u v+
      fderiv ℂ F z u*fderiv ℂ G z v+
      (G z*fderiv ℂ (fderiv ℂ F) z u v+
      fderiv ℂ G z u*fderiv ℂ F z v) := by
  have hf := hF.differentiable (by norm_num)
  have hg := hG.differentiable (by norm_num)
  have he : (fun y => fderiv ℂ (fun x => F x*G x) y v)=
      (fun y => F y*fderiv ℂ G y v+G y*fderiv ℂ F y v) := by
    funext y;exact first_mul F G hf hg y v
  have hp := ThinPartComplexResidual.partial_hasFDerivAt (fun y => F y*G y) z v
    (hF.mul hG).contDiffAt
  have hfp := ThinPartComplexResidual.partial_hasFDerivAt F z v hF.contDiffAt
  have hgp := ThinPartComplexResidual.partial_hasFDerivAt G z v hG.contDiffAt
  have hd := (((hf z).hasFDerivAt.fun_mul hgp).add
    ((hg z).hasFDerivAt.fun_mul hfp)).fderiv
  change fderiv ℂ (fun y => F y*fderiv ℂ G y v+G y*fderiv ℂ F y v) z=_ at hd
  rw [←he,hp.fderiv] at hd
  have hd1 := congrArg (fun L : CW →L[ℂ] ℂ => L u) hd
  simpa [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.flip_apply,mul_comm] using hd1

theorem jet_one (z : CW) : jetBound (fun _ : CW => (1:ℂ)) 0 z := by
  simp [jetBound]

theorem jet_linear (L : CW →L[ℂ] ℂ) (z : CW) (hz : ‖L z‖≤4)
    (hL : ∀ u : CW,‖L u‖≤‖u‖) : jetBound L 1 z := by
  refine ⟨by simpa using hz,?_,?_⟩
  · intro u hu
    have ht := (hL u).trans hu
    simpa using ht.trans (by norm_num : (1:ℝ)≤4)
  · intro u v hu hv
    have he : fderiv ℂ L=(fun _ => L) := funext (fun y => L.fderiv)
    rw [he]
    simp

theorem jet_mul (F G : CW → ℂ) (hF : ContDiff ℂ 2 F) (hG : ContDiff ℂ 2 G)
    (m n : ℕ) (z : CW) (hf : jetBound F m z) (hg : jetBound G n z) :
    jetBound (fun y => F y*G y) (m+n) z := by
  rcases hf with ⟨hf0,hf1,hf2⟩
  rcases hg with ⟨hg0,hg1,hg2⟩
  refine ⟨?_,?_,?_⟩
  · rw [norm_mul,pow_add]
    exact mul_le_mul hf0 hg0 (norm_nonneg _) (by positivity)
  · intro u hu
    rw [first_mul F G (hF.differentiable (by norm_num)) (hG.differentiable (by norm_num))]
    have ha : ‖F z*fderiv ℂ G z u‖≤(4:ℝ)^m*((n:ℝ)*4^n) := by
      rw [norm_mul];exact mul_le_mul hf0 (hg1 u hu) (norm_nonneg _) (by positivity)
    have hb : ‖G z*fderiv ℂ F z u‖≤(4:ℝ)^n*((m:ℝ)*4^m) := by
      rw [norm_mul];exact mul_le_mul hg0 (hf1 u hu) (norm_nonneg _) (by positivity)
    have ht := norm_add_le (F z*fderiv ℂ G z u) (G z*fderiv ℂ F z u)
    push_cast
    rw [pow_add]
    nlinarith
  · intro u v hu hv
    rw [second_mul F G hF hG]
    have ha : ‖F z*fderiv ℂ (fderiv ℂ G) z u v‖≤(4:ℝ)^m*((n:ℝ)^2*4^n) := by
      rw [norm_mul];exact mul_le_mul hf0 (hg2 u v hu hv) (norm_nonneg _) (by positivity)
    have hb : ‖fderiv ℂ F z u*fderiv ℂ G z v‖≤((m:ℝ)*4^m)*((n:ℝ)*4^n) := by
      rw [norm_mul];exact mul_le_mul (hf1 u hu) (hg1 v hv) (norm_nonneg _) (by positivity)
    have hc : ‖G z*fderiv ℂ (fderiv ℂ F) z u v‖≤(4:ℝ)^n*((m:ℝ)^2*4^m) := by
      rw [norm_mul];exact mul_le_mul hg0 (hf2 u v hu hv) (norm_nonneg _) (by positivity)
    have hd : ‖fderiv ℂ G z u*fderiv ℂ F z v‖≤((n:ℝ)*4^n)*((m:ℝ)*4^m) := by
      rw [norm_mul];exact mul_le_mul (hg1 u hu) (hf1 v hv) (norm_nonneg _) (by positivity)
    have ht := norm_add_le
      (F z*fderiv ℂ (fderiv ℂ G) z u v+fderiv ℂ F z u*fderiv ℂ G z v)
      (G z*fderiv ℂ (fderiv ℂ F) z u v+fderiv ℂ G z u*fderiv ℂ F z v)
    have ht1 := norm_add_le (F z*fderiv ℂ (fderiv ℂ G) z u v) (fderiv ℂ F z u*fderiv ℂ G z v)
    have ht2 := norm_add_le (G z*fderiv ℂ (fderiv ℂ F) z u v) (fderiv ℂ G z u*fderiv ℂ F z v)
    push_cast
    rw [pow_add]
    nlinarith

theorem jet_pow (F : CW → ℂ) (hF : ContDiff ℂ 2 F) (m n : ℕ) (z : CW)
    (hf : jetBound F m z) : jetBound (fun y => F y^n) (m*n) z := by
  induction n with
  | zero => simpa using jet_one z
  | succ n ih =>
    have hm := jet_mul (fun y => F y^n) F (hF.pow n) hF (m*n) m z ih hf
    simpa only [pow_succ,Nat.mul_succ] using hm

/-- The six actual coordinate projections satisfy the same norm estimate. -/
theorem coordinate_jets (z : CW) (hP : ∀ i,‖z.1 i‖≤4) (hQ : ∀ i,‖z.2 i‖≤4) :
    (∀ i,jetBound (fun w : CW => w.1 i) 1 z) ∧
    (∀ i,jetBound (fun w : CW => w.2 i) 1 z) := by
  constructor
  · intro i
    exact jet_linear (Pproj i) z (hP i)
      (fun u => (norm_le_pi_norm u.1 i).trans (norm_fst_le u))
  · intro i
    exact jet_linear (Qproj i) z (hQ i)
      (fun u => (norm_le_pi_norm u.2 i).trans (norm_snd_le u))

def degree (a b : ℕ) (c d : Fin 2) : ℕ := 2*a+1+4*b+(c:ℕ)+2*(d:ℕ)

def monomial (a b : ℕ) (c d : Fin 2) (i j k : Fin 3) (z : CW) : ℂ :=
  z.1 k^(2*a+1)*(z.1 i^2*z.1 j^2)^b*z.2 k^(c:ℕ)*(z.2 i*z.2 j)^(d:ℕ)

theorem monomial_smooth (a b : ℕ) (c d : Fin 2) (i j k : Fin 3) :
    ContDiff ℂ 2 (monomial a b c d i j k) := by
  have hP (n : Fin 3) : ContDiff ℂ 2 (fun z : CW => z.1 n) := (Pproj n).contDiff
  have hQ (n : Fin 3) : ContDiff ℂ 2 (fun z : CW => z.2 n) := (Qproj n).contDiff
  exact (((((hP k).pow _).mul ((((hP i).pow 2).mul ((hP j).pow 2)).pow _)).mul
      ((hQ k).pow _)).mul (((hQ i).mul (hQ j)).pow _))

/-- Total degree counts every occurrence, including repeated named axes. -/
theorem monomial_jet (a b : ℕ) (c d : Fin 2) (i j k : Fin 3) (z : CW)
    (hP : ∀ n,‖z.1 n‖≤4) (hQ : ∀ n,‖z.2 n‖≤4) :
    jetBound (monomial a b c d i j k) (degree a b c d) z := by
  have hp := (coordinate_jets z hP hQ).1
  have hq := (coordinate_jets z hP hQ).2
  have hP' (n : Fin 3) : ContDiff ℂ 2 (fun w : CW => w.1 n) := (Pproj n).contDiff
  have hQ' (n : Fin 3) : ContDiff ℂ 2 (fun w : CW => w.2 n) := (Qproj n).contDiff
  have hk := jet_pow _ (hP' k) 1 (2*a+1) z (hp k)
  have hi := jet_pow _ (hP' i) 1 2 z (hp i)
  have hj := jet_pow _ (hP' j) 1 2 z (hp j)
  simp only [one_mul] at hk hi hj
  have hbase := jet_mul _ _ ((hP' i).pow 2) ((hP' j).pow 2) 2 2 z hi hj
  have hb := jet_pow _ (((hP' i).pow 2).mul ((hP' j).pow 2)) 4 b z hbase
  have hc := jet_pow _ (hQ' k) 1 (c:ℕ) z (hq k)
  have hpair := jet_mul _ _ (hQ' i) (hQ' j) 1 1 z (hq i) (hq j)
  have hd := jet_pow _ ((hQ' i).mul (hQ' j)) 2 (d:ℕ) z hpair
  simp only [one_mul] at hc
  exact jet_mul _ _
    ((((hP' k).pow _).mul ((((hP' i).pow 2).mul ((hP' j).pow 2)).pow b)).mul ((hQ' k).pow _))
    (((hQ' i).mul (hQ' j)).pow _) _ _ z
    (jet_mul _ _ (((hP' k).pow _).mul ((((hP' i).pow 2).mul ((hP' j).pow 2)).pow b))
      ((hQ' k).pow _) _ _ z
      (jet_mul _ _ ((hP' k).pow _) ((((hP' i).pow 2).mul ((hP' j).pow 2)).pow b)
        _ _ z hk hb) hc) hd

theorem first_sum {ι : Type*} (s : Finset ι) (coef : ι → ℂ) (F : ι → CW → ℂ)
    (hF : ∀ l∈s,Differentiable ℂ (F l)) (z u : CW) :
    fderiv ℂ (fun y => ∑ l∈s,coef l*F l y) z u=
      ∑ l∈s,coef l*fderiv ℂ (F l) z u := by
  rw [fderiv_fun_sum (fun l hl => ((hF l hl z).const_mul (coef l)))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro l hl
  rw [fderiv_const_mul (hF l hl z)]
  simp [smul_apply,smul_eq_mul]

theorem second_sum {ι : Type*} (s : Finset ι) (coef : ι → ℂ) (F : ι → CW → ℂ)
    (hF : ∀ l∈s,ContDiff ℂ 2 (F l)) (z u v : CW) :
    fderiv ℂ (fderiv ℂ (fun y => ∑ l∈s,coef l*F l y)) z u v=
      ∑ l∈s,coef l*fderiv ℂ (fderiv ℂ (F l)) z u v := by
  have he : (fun y => fderiv ℂ (fun x => ∑ l∈s,coef l*F l x) y v)=
      (fun y => ∑ l∈s,coef l*fderiv ℂ (F l) y v) := by
    funext y
    exact first_sum s coef F (fun l hl => (hF l hl).differentiable (by norm_num)) y v
  have hs : ContDiff ℂ 2 (fun x => ∑ l∈s,coef l*F l x) :=
    ContDiff.sum (fun l hl => contDiff_const.mul (hF l hl))
  have hp := ThinPartComplexResidual.partial_hasFDerivAt _ z v hs.contDiffAt
  have hd := (HasFDerivAt.fun_sum (fun l hl =>
    (ThinPartComplexResidual.partial_hasFDerivAt (F l) z v (hF l hl).contDiffAt).const_mul (coef l))).fderiv
  rw [←he,hp.fderiv] at hd
  have hd1 := congrArg (fun L : CW →L[ℂ] ℂ => L u) hd
  simpa [sum_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.flip_apply] using hd1

/-- Conservative coefficient sums for actual first and ordered-second derivatives. -/
def firstMajorant {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) : ℝ :=
  ∑ l∈s,‖coef l‖*(degree (a l) (b l) (c l) (d l):ℝ)*4^(degree (a l) (b l) (c l) (d l))

def secondMajorant {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) : ℝ :=
  ∑ l∈s,‖coef l‖*(degree (a l) (b l) (c l) (d l):ℝ)^2*4^(degree (a l) (b l) (c l) (d l))

theorem majorants_nonneg {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) :
    0≤firstMajorant s coef a b c d ∧ 0≤secondMajorant s coef a b c d := by
  constructor
  · exact Finset.sum_nonneg (fun l hl => by positivity)
  · exact Finset.sum_nonneg (fun l hl => by positivity)

/-- These are the derivatives of the retained finiteTrial itself, not generated substitutes. -/
theorem finite_derivative_bounds {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (z : CW)
    (hP : ∀ n,‖z.1 n‖≤4) (hQ : ∀ n,‖z.2 n‖≤4) :
    (∀ u : CW,‖u‖≤1 →
      ‖fderiv ℂ (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) z u‖≤firstMajorant s coef a b c d) ∧
    (∀ u v : CW,‖u‖≤1 → ‖v‖≤1 →
      ‖fderiv ℂ (fderiv ℂ (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) z u v‖≤secondMajorant s coef a b c d) := by
  have hm (l : ι) := monomial_jet (a l) (b l) (c l) (d l) i j k z hP hQ
  have hs (l : ι) := monomial_smooth (a l) (b l) (c l) (d l) i j k
  constructor
  · intro u hu
    change ‖fderiv ℂ (fun y => ∑ l∈s,coef l*monomial (a l) (b l) (c l) (d l) i j k y) z u‖≤_
    rw [first_sum s coef _ (fun l hl => (hs l).differentiable (by norm_num))]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro l hl
    rw [norm_mul]
    have ht := mul_le_mul_of_nonneg_left ((hm l).2.1 u hu) (norm_nonneg (coef l))
    simpa only [mul_assoc] using ht
  · intro u v hu hv
    change ‖fderiv ℂ (fderiv ℂ (fun y => ∑ l∈s,coef l*monomial (a l) (b l) (c l) (d l) i j k y)) z u v‖≤_
    rw [second_sum s coef _ (fun l hl => hs l)]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro l hl
    rw [norm_mul]
    have ht := mul_le_mul_of_nonneg_left ((hm l).2.2 u v hu hv) (norm_nonneg (coef l))
    simpa only [mul_assoc] using ht

/-- All actual coordinate unit directions have norm at most one. -/
theorem direction_bounds (i : Fin 3) : ‖Pdir i‖≤1 ∧ ‖Qdir i‖≤1 := by
  simp only [Pdir,Qdir,ThinPartComplexResidual.castW_apply,ThinPartResidualPole.Pdir,ThinPartResidualPole.Qdir]
  constructor <;> rw [Prod.norm_def] <;> apply max_le <;>
    simp only [Pi.zero_apply,Complex.ofReal_zero] <;> try simp
  all_goals apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).2
  all_goals intro j;by_cases h : i=j <;> simp [ThinPartStereographicDerivatives.unit,Pi.single_apply,h]

/-- The actual derivative hypotheses of the retained operator are now derived. -/
theorem ellipse_derivative_bounds {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (p : CP) (hp : p∈D) :
    let F := ThinPartComplexResidual.finiteTrial s coef a b c d i j k
    (∀ n,‖fderiv ℂ F (ThinPartComplexVertex.data p) (Pdir n)‖≤firstMajorant s coef a b c d ∧
      ‖fderiv ℂ F (ThinPartComplexVertex.data p) (Qdir n)‖≤firstMajorant s coef a b c d) ∧
    (∀ n m,‖fderiv ℂ (fderiv ℂ F) (ThinPartComplexVertex.data p) (Pdir n) (Pdir m)‖≤secondMajorant s coef a b c d ∧
      ‖fderiv ℂ (fderiv ℂ F) (ThinPartComplexVertex.data p) (Pdir n) (Qdir m)‖≤secondMajorant s coef a b c d ∧
      ‖fderiv ℂ (fderiv ℂ F) (ThinPartComplexVertex.data p) (Qdir n) (Pdir m)‖≤secondMajorant s coef a b c d ∧
      ‖fderiv ℂ (fderiv ℂ F) (ThinPartComplexVertex.data p) (Qdir n) (Qdir m)‖≤secondMajorant s coef a b c d) := by
  have h := finite_derivative_bounds s coef a b c d i j k _
    (ThinPartVertexTrialValueBound.coordinate_bounds p hp).1
    (ThinPartVertexTrialValueBound.coordinate_bounds p hp).2
  exact ⟨fun n => ⟨h.1 _ (direction_bounds n).1,h.1 _ (direction_bounds n).2⟩,
    fun n m => ⟨h.2 _ _ (direction_bounds n).1 (direction_bounds m).1,
      h.2 _ _ (direction_bounds n).1 (direction_bounds m).2,
      h.2 _ _ (direction_bounds n).2 (direction_bounds m).1,
      h.2 _ _ (direction_bounds n).2 (direction_bounds m).2⟩⟩

/-- No trial derivative or continued-Laplacian estimate is assumed. -/
theorem finite_flat_bound {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) :
    ∀ p∈D,‖ThinPartComplexResidual.flatExtension
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) p‖≤
      (2:ℝ)^24*(firstMajorant s coef a b c d+secondMajorant s coef a b c d) := by
  exact ThinPartVertexOperatorBound.uniform_flat_bound _ _ _
    (majorants_nonneg s coef a b c d).1 (majorants_nonneg s coef a b c d).2
    (fun p hp => (ellipse_derivative_bounds s coef a b c d i j k p hp).1)
    (fun p hp => (ellipse_derivative_bounds s coef a b c d i j k p hp).2)

theorem finite_residual_bound {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) :
    ∀ p∈D,‖ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k) p‖≤
      ThinPartVertexResidualBound.budget sigma
        ((2:ℝ)^24*(firstMajorant s coef a b c d+secondMajorant s coef a b c d))
        (ThinPartVertexTrialValueBound.valueMajorant s coef a b c d) := by
  apply ThinPartVertexTrialValueBound.finite_residual_bound s coef a b c d i j k sigma _
    (mul_nonneg (by positivity) (add_nonneg (majorants_nonneg s coef a b c d).1
      (majorants_nonneg s coef a b c d).2))
  exact finite_flat_bound s coef a b c d i j k

theorem endpoint_correction {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ)
    (t : ℝ) (ht : |t-Real.pi/4|≤Real.pi/1760) :
    let F := ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)
    ‖(∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),∫ y in (0:ℝ)..t,F (x,y))-
      (∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),∫ y in (0:ℝ)..(Real.pi/4),F (x,y))‖≤
      |t-Real.pi/4| *((1/1000:ℝ)-(-(1/1000:ℝ)))*
      ThinPartVertexResidualBound.budget sigma
        ((2:ℝ)^24*(firstMajorant s coef a b c d+secondMajorant s coef a b c d))
        (ThinPartVertexTrialValueBound.valueMajorant s coef a b c d) := by
  apply ThinPartVertexTrialValueBound.endpoint_correction s coef a b c d i j k sigma _
    (mul_nonneg (by positivity) (add_nonneg (majorants_nonneg s coef a b c d).1
      (majorants_nonneg s coef a b c d).2)) _ t ht
  exact finite_flat_bound s coef a b c d i j k

/-- The actual nonzero-coefficient singleton has explicit derivative sums32 and64. -/
theorem singleton_model :
    let s : Finset Unit := {()}
    let coef : Unit → ℂ := fun _ => 1
    let a : Unit → ℕ := fun _ => 0
    let b : Unit → ℕ := fun _ => 0
    let c : Unit → Fin 2 := fun _ => 1
    let d : Unit → Fin 2 := fun _ => 0
    firstMajorant s coef a b c d=32 ∧ secondMajorant s coef a b c d=64 ∧
      (∀ p∈D,‖ThinPartComplexResidual.flatExtension
        (ThinPartComplexResidual.finiteTrial s coef a b c d 0 1 2) p‖≤(2:ℝ)^24*(32+64)) ∧
      ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density 0
        (ThinPartComplexResidual.finiteTrial s coef a b c d 0 1 2)
        (ThinPartComplexVertex.ofReal (0,0))≠0 := by
  dsimp only
  have h1 : firstMajorant ({()}:Finset Unit) (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (fun _ => 1) (fun _ => 0)=32 := by norm_num [firstMajorant,degree]
  have h2 : secondMajorant ({()}:Finset Unit) (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (fun _ => 1) (fun _ => 0)=64 := by norm_num [secondMajorant,degree]
  refine ⟨h1,h2,?_,ThinPartVertexTrialValueBound.singleton_model.2.2⟩
  simpa only [h1,h2] using finite_flat_bound ({()}:Finset Unit) (fun _ => 1)
    (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) 0 1 2

end Bolza.ThinPartVertexTrialDerivativeBound
