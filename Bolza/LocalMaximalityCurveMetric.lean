/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityDeformedMetric
public import Bolza.InverseMetric

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveMetric
open Complex Topology Set Bundle
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate
open GluedCurve CurveAtlas LocalConformalFrame FrameChange
local notation "Ic" => 𝓘(ℝ,ℂ)
variable [g0 : RiemannianBundle (fun p : Space => TangentSpace Ic p)]
variable (mu : ∀ i k, FrameRegularity.Patch i k → ℂ)
  (hc : BeltramiEnergy.Compatible mu) (C : MeasurableFrame.Cover)
local notation "B" => BeltramiTensor.tensor mu C
local notation "d" => fun p => 1 - ‖BeltramiEnergy.selected C mu p‖^2

/-- Continuity on each actual tangent fiber follows from the existing chart tensor formula. -/
def tensorMap (p : Space) : TangentSpace Ic p →L[ℝ] TangentSpace Ic p where
  toLinearMap := B p
  cont := by
    obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
    change Continuous (fun v => B p v)
    rw [BeltramiTensor.tensor_in_chart mu hc C i k p hp]
    change Continuous (fun v => (coordinates i k p hp).symm
      (mu i k ⟨p,hp⟩ * conj (coordinates i k p hp v)))
    fun_prop

def plusMap (p : Space) : TangentSpace Ic p →L[ℝ] TangentSpace Ic p :=
  ContinuousLinearMap.id ℝ _ + tensorMap mu hc C p

def minusMap (p : Space) : TangentSpace Ic p →L[ℝ] TangentSpace Ic p :=
  ContinuousLinearMap.id ℝ _ - tensorMap mu hc C p

/-- The existing two ordered tensor identities give a genuine fiber isomorphism. -/
def distortion (hsmall : ∀ p, ‖BeltramiEnergy.selected C mu p‖ < 1) (p : Space) :
    TangentSpace Ic p ≃L[ℝ] TangentSpace Ic p where
  toLinearEquiv := {
    toFun := InverseMetric.plus (B p)
    invFun := fun v => (d p)⁻¹ • InverseMetric.minus (B p) v
    left_inv := by
      intro v
      change (d p)⁻¹ • InverseMetric.minus (B p) (InverseMetric.plus (B p) v) = v
      rw [InverseMetric.minus_plus _ _ (BeltramiTensor.tensor_square mu hc C p),smul_smul,
        inv_mul_cancel₀ (ne_of_gt (InverseMetric.denominator_pos _ (hsmall p))),one_smul]
    right_inv := by
      intro v
      change InverseMetric.plus (B p) ((d p)⁻¹ • InverseMetric.minus (B p) v) = v
      rw [map_smul,InverseMetric.plus_minus _ _ (BeltramiTensor.tensor_square mu hc C p),
        smul_smul,inv_mul_cancel₀ (ne_of_gt (InverseMetric.denominator_pos _ (hsmall p))),one_smul]
    map_add' := (InverseMetric.plus (B p)).map_add
    map_smul' := (InverseMetric.plus (B p)).map_smul }
  continuous_toFun := (plusMap mu hc C p).continuous
  continuous_invFun := ((d p)⁻¹ • minusMap mu hc C p).continuous

theorem distortion_apply (hsmall : ∀ p, ‖BeltramiEnergy.selected C mu p‖ < 1)
    (p : Space) (v : TangentSpace Ic p) : distortion mu hc C hsmall p v = v + B p v := rfl

def weight (phi : Space → ℝ) (p : Space) : ℝ := Real.exp (2 * phi p)

def bundle (phi : Space → ℝ) (hsmall : ∀ p, ‖BeltramiEnergy.selected C mu p‖ < 1) :
    RiemannianBundle (fun p : Space => TangentSpace Ic p) :=
  LocalMaximalityDeformedMetric.bundle (distortion mu hc C hsmall) (weight phi)
    (fun p => Real.exp_pos _)

variable (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace Ic p), g0.g.inner p v w = assembledMetric C rho p v w)
  (phi : Space → ℝ) (hsmall : ∀ p, ‖BeltramiEnergy.selected C mu p‖ < 1)
include hr hbase

/-- The constructed metric has the literal source Beltrami tensor in every actual curve chart. -/
theorem chart_inner (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (v w : TangentSpace Ic p) :
    letI := bundle mu hc C phi hsmall
    inner ℝ v w = weight phi p * rho i k ⟨p,hp⟩ *
      inner ℝ (coordinates i k p hp v + mu i k ⟨p,hp⟩ * conj (coordinates i k p hp v))
        (coordinates i k p hp w + mu i k ⟨p,hp⟩ * conj (coordinates i k p hp w)) := by
  change LocalMaximalityDeformedMetric.form (g0 := g0) (distortion mu hc C hsmall)
    (weight phi) p v w = _
  rw [LocalMaximalityDeformedMetric.form_apply,distortion_apply,distortion_apply]
  change weight phi p * g0.g.inner p (v+B p v) (w+B p w) = _
  rw [hbase,assembledMetric_in_chart C rho hr i k p hp,metric_apply,
    map_add,map_add,BeltramiTensor.tensor_in_chart mu hc C i k p hp,
    BeltramiTensor.coordinates_local,BeltramiTensor.coordinates_local]
  ring

/-- Its pairing is the existing inverse coefficient with the derived area ratio. -/
theorem inverse_pairing (p : Space) (v w : TangentSpace Ic p) :
    letI := bundle mu hc C phi hsmall
    inner ℝ v w = weight phi p * d p * assembledMetric C rho p (InverseMetric.actualInverse mu C p v) w := by
  change LocalMaximalityDeformedMetric.form (g0 := g0) (distortion mu hc C hsmall)
    (weight phi) p v w = _
  rw [LocalMaximalityDeformedMetric.form_apply,distortion_apply,distortion_apply]
  change weight phi p * g0.g.inner p (v+B p v) (w+B p w) = _
  rw [hbase]
  have hadj := BeltramiTensor.tensor_selfadjoint mu hc C rho hr p v w
  have hadj2 := BeltramiTensor.tensor_selfadjoint mu hc C rho hr p (B p v) w
  simp only [InverseMetric.actualInverse,InverseMetric.inverseCoefficient,InverseMetric.plus,
    LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,
    map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [hadj,hadj2]
  field_simp [ne_of_gt (InverseMetric.denominator_pos _ (hsmall p))]
  <;> ring

/-- Actual curve gradient, using the already authenticated inverse-metric coefficient. -/
def gradient (p : Space) (x : TangentSpace Ic p) : TangentSpace Ic p :=
  (weight phi p * d p)⁻¹ • InverseMetric.actual mu C p x

theorem gradient_pair (p : Space) (x v : TangentSpace Ic p) :
    letI := bundle mu hc C phi hsmall
    inner ℝ (gradient mu C phi p x) v = g0.g.inner p x v := by
  rw [inverse_pairing mu hc C rho hr hbase phi hsmall]
  simp only [gradient,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [InverseMetric.actual_inverse_left mu hc C p (hsmall p) x,← hbase]
  have hd : weight phi p * d p ≠ 0 := ne_of_gt
    (mul_pos (Real.exp_pos _) (InverseMetric.denominator_pos _ (hsmall p)))
  rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul]

/-- The installed new metric energy, weighted by its Gram-volume ratio. -/
theorem weighted_energy (p : Space) (x y : TangentSpace Ic p) :
    letI := bundle mu hc C phi hsmall
    (weight phi p * d p) * inner ℝ (gradient mu C phi p x) (gradient mu C phi p y) =
      assembledMetric C rho p (InverseMetric.actual mu C p x) y := by
  rw [gradient_pair mu hc C rho hr hbase phi hsmall]
  change (weight phi p * d p) * g0.g.inner p x
    ((weight phi p * d p)⁻¹ • InverseMetric.actual mu C p y) = _
  rw [map_smul,smul_eq_mul,hbase,← InverseMetric.actual_selfadjoint mu hc C rho hr p x y]
  have hd : weight phi p * d p ≠ 0 := ne_of_gt
    (mul_pos (Real.exp_pos _) (InverseMetric.denominator_pos _ (hsmall p)))
  rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul]

variable {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)
  (hpos : ∀ i k p, 0 < rho i k p)
include hpos

theorem trial_gradient_pair (u : J → ℝ) (p : Space) (v : TangentSpace Ic p) :
    letI := bundle mu hc C phi hsmall
    inner ℝ (gradient mu C phi p (IntrinsicTrial.gradient s a b c C rho u p)) v =
      TrialDifferential.differential s a b c u p v := by
  rw [gradient_pair mu hc C rho hr hbase phi hsmall,hbase]
  exact IntrinsicTrial.gradient_pairing s a b c C rho hr hpos u p v

theorem trial_energy (u : J → ℝ) (p : Space) :
    letI := bundle mu hc C phi hsmall
    (weight phi p * d p) * ‖gradient mu C phi p (IntrinsicTrial.gradient s a b c C rho u p)‖^2 =
      BeltramiEnergy.density C mu s a b c rho u p := by
  letI := bundle (g0 := g0) mu hc C phi hsmall
  change (weight phi p * d p) *
    ‖gradient mu C phi p (IntrinsicTrial.gradient s a b c C rho u p)‖^2 = _
  rw [← real_inner_self_eq_norm_sq,weighted_energy (g0 := g0) mu hc C rho hr hbase phi hsmall]
  exact InverseMetric.trialPair_diag mu hc C rho hr s a b c hpos u p

/-- Literal Gram matrix in the actual inverse-chart (1,i) tangent basis. -/
def chartGram (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source) :
    Matrix (Fin 2) (Fin 2) ℝ := fun a b =>
  (bundle mu hc C phi hsmall).g.inner p
    ((coordinates i k p hp).symm (Complex.orthonormalBasisOneI a))
    ((coordinates i k p hp).symm (Complex.orthonormalBasisOneI b))

omit hpos in
theorem chartGram_entry (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (a b : Fin 2) :
    chartGram mu hc C phi hsmall i k p hp a b = weight phi p * rho i k ⟨p,hp⟩ *
      inner ℝ (Complex.orthonormalBasisOneI a + mu i k ⟨p,hp⟩ * conj (Complex.orthonormalBasisOneI a))
        (Complex.orthonormalBasisOneI b + mu i k ⟨p,hp⟩ * conj (Complex.orthonormalBasisOneI b)) := by
  change (letI := bundle mu hc C phi hsmall; inner ℝ
    ((coordinates i k p hp).symm (Complex.orthonormalBasisOneI a))
    ((coordinates i k p hp).symm (Complex.orthonormalBasisOneI b))) = _
  rw [chart_inner mu hc C rho hr hbase phi hsmall i k p hp]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

omit hpos in
theorem chartGram_det (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source) :
    (chartGram mu hc C phi hsmall i k p hp).det =
      (weight phi p * rho i k ⟨p,hp⟩ * (1 - ‖mu i k ⟨p,hp⟩‖^2))^2 := by
  rw [Matrix.det_fin_two]
  simp only [chartGram_entry mu hc C rho hr hbase phi hsmall i k p hp,
    Complex.coe_orthonormalBasisOneI,Matrix.cons_val_zero,Matrix.cons_val_one,
    Complex.inner,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

/-- The actual positive Gram density gives the exact area ratio before any integration. -/
theorem chart_density (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source) :
    Real.sqrt (chartGram mu hc C phi hsmall i k p hp).det =
      weight phi p * rho i k ⟨p,hp⟩ * (1 - ‖mu i k ⟨p,hp⟩‖^2) := by
  rw [chartGram_det mu hc C rho hr hbase phi hsmall i k p hp,Real.sqrt_sq]
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hpos i k ⟨p,hp⟩).le)
    (InverseMetric.denominator_pos _ (by
      rw [← BeltramiEnergy.selected_norm_in_chart C mu hc i k p hp]
      exact hsmall p)).le

end Bolza.LocalMaximalityCurveMetric
