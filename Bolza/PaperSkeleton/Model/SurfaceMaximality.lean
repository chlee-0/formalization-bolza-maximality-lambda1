/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeEigenvalueBounds
import Bolza.PaperSkeleton.KYGlobal.AllGenusMaximality
import Bolza.PaperSkeleton.Model.BolzaSurface
import Bolza.PaperSkeleton.Model.SurfaceFirstEigenvalue
import Bolza.PaperSkeleton.Model.SmoothIsometryDistance
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Model.SurfaceMaximality

open Bundle CovariantDerivative Manifold Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "P" => 𝓘(ℝ, Plane)

private theorem bolzaFirstEigenvalue_eq :
    Bolza.firstEigenvalue BolzaSurface = Model.lambda1 bolzaModel := by
  letI := Model.regularMetric bolzaModel
  change Model.firstEigenvalue bolzaModel.carrier = _
  rw [Model.firstEigenvalue, Model.positiveClassicalEigenvalues,
    ← Model.sInf_positive_classical bolzaModel]
  apply congrArg sInf
  ext t
  apply and_congr_right
  intro _
  apply exists_congr
  intro f
  apply and_congr_right
  intro hf
  simp_rw [fun y => congrFun (Model.positiveLaplacian_eq bolzaModel f hf) y]

private theorem exists_orientingForm {N : Type} [TopologicalSpace N]
    [ChartedSpace Plane N] [IsManifold P ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace P x)]
    [IsContMDiffRiemannianBundle P ∞ Plane (fun x : N => TangentSpace P x)]
    (o : TauCeti.Manifold.Orientation P N (Fin 2)) :
    ∃ Ω : ∀ x : N, TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ,
      Continuous (ThinPartSourceOrientation.formEvaluation Ω) ∧
      (∀ x v, Ω x v v = 0) ∧ (∀ x, Ω x ≠ 0) := by
  have hφ : TauCeti.IsSmoothForm P ∞ (TauCeti.riemannianVolumeForm o) := by
    letI : IsManifold P (∞ + 1) N := by
      simpa using (inferInstance : IsManifold P ∞ N)
    exact TauCeti.isSmoothForm_riemannianVolumeForm o
  let φ : TauCeti.SmoothForm P N ℝ 2 :=
    ⟨TauCeti.riemannianVolumeForm o, hφ.mem_smoothBundleForms⟩
  refine ⟨φ.bilinFormAt, ?_, fun x v => (φ.isAlt_bilinFormAt x) v, ?_⟩
  · let f (a : ThinPartSourceOrientation.TangentPair N) : N := a.1.1.proj
    let v (a : ThinPartSourceOrientation.TangentPair N) : Fin 2 → TangentSpace P (f a) :=
      ![a.1.1.2, a.1.2.2]
    have hfst : Continuous (fun a : ThinPartSourceOrientation.TangentPair N => a.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hsnd : Continuous (fun a : ThinPartSourceOrientation.TangentPair N => a.1.2) :=
      continuous_snd.comp continuous_subtype_val
    have hf : Continuous f :=
      (FiberBundle.continuous_proj Plane (TangentSpace P : N → Type)).comp hfst
    have hv : ∀ j, Continuous (fun a => (⟨f a, v a j⟩ : TangentBundle P N)) := by
      intro j
      fin_cases j
      · simpa [f, v] using hfst
      · have heval : (fun a => (⟨f a, v a 1⟩ : TangentBundle P N)) = fun a => a.1.2 := by
          funext a
          obtain ⟨⟨⟨x, v₁⟩, ⟨y, v₂⟩⟩, h⟩ := a
          change x = y at h
          subst y
          rfl
        change Continuous (fun a => (⟨f a, v a 1⟩ : TangentBundle P N))
        rw [heval]
        exact hsnd
    have h₀ : TauCeti.IsSmoothForm P 0 (TauCeti.riemannianVolumeForm o) :=
      hφ.of_le (by simp)
    have heval : ThinPartSourceOrientation.formEvaluation φ.bilinFormAt =
        fun a => TauCeti.riemannianVolumeForm o (f a) (v a) := by
      funext a
      obtain ⟨⟨⟨x, v₁⟩, ⟨y, v₂⟩⟩, h⟩ := a
      change x = y at h
      subst y
      exact φ.bilinFormAt_apply x v₁ v₂
    rw [heval]
    exact h₀.continuous_apply hf hv
  · intro x hx
    exact TauCeti.riemannianVolumeForm_apply_ne_zero o x ((φ.bilinFormAt_eq_zero_iff x).1 hx)

variable {N : Type} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold P ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace P x)]
  [IsContMDiffRiemannianBundle P ∞ Plane (fun x : N => TangentSpace P x)]

/-- Package the smoothness of the supplied bundle metric with the original fiber metric. -/
private def suppliedMetric : ContMDiffRiemannianMetric P ∞ Plane
    (fun x : N => TangentSpace P x) where
  inner := RiemannianBundle.g.inner
  symm := RiemannianBundle.g.symm
  pos := RiemannianBundle.g.pos
  isVonNBounded := RiemannianBundle.g.isVonNBounded
  contMDiff := by
    obtain ⟨g, hg, hinner⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
      (IB := P) (n := ∞) (F := Plane) (E := fun x : N => TangentSpace P x)
    have h : (RiemannianBundle.g (E := fun x : N => TangentSpace P x)).inner = g := by
      funext x
      ext u v
      exact hinner x u v
    rw [h]
    exact hg

variable [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- The positive classical spectrum of the supplied metric has a least element. -/
theorem firstEigenvalue_isLeast
    (hcurv : (leviCivitaConnection P N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection P) (-1))
    (o : TauCeti.Manifold.Orientation P N (Fin 2)) :
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun x : N => TangentSpace P x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    IsLeast (Model.positiveClassicalEigenvalues N) (Bolza.firstEigenvalue N) := by
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun x : N => TangentSpace P x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨Ω, hc, ha, hn⟩ := exists_orientingForm o
  obtain ⟨X, ⟨e⟩⟩ := Model.exists_isometric_surface (suppliedMetric (N := N)) hcurv Ω hc ha hn
  have he := Model.positiveClassicalEigenvalues_eq_quotient X e e.symm
    e.toDiffeomorph.isLocalDiffeomorph e.symm.toDiffeomorph.isLocalDiffeomorph
    e.symm_apply_apply e.apply_symm_apply e.inner_mfderiv e.symm.inner_mfderiv
  change Model.positiveClassicalEigenvalues N =
    {t : ℝ | 0 < t ∧ ∃ g : X.carrier → ℝ, ContMDiff P 𝓘(ℝ, ℝ) ∞ g ∧ g ≠ 0 ∧
      ∀ y, Model.laplacian X g y = t * g y} at he
  change IsLeast (Model.positiveClassicalEigenvalues N) (sInf (Model.positiveClassicalEigenvalues N))
  rw [he, Model.sInf_positive_classical X]
  exact Model.lambda1_isLeast X

theorem allGenusMaximality
    (hcurv : (leviCivitaConnection P N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection P) (-1))
    (o : TauCeti.Manifold.Orientation P N (Fin 2)) :
    Bolza.firstEigenvalue N ≤ Bolza.firstEigenvalue BolzaSurface ∧
      (Bolza.firstEigenvalue N = Bolza.firstEigenvalue BolzaSurface ↔
        ∃ e : N ≃ BolzaSurface, ∀ x y,
          riemannianEDist P (e x) (e y) = riemannianEDist P x y) := by
  obtain ⟨Ω, hc, ha, hn⟩ := exists_orientingForm o
  obtain ⟨X, ⟨e⟩, hvalue⟩ := Model.exists_surface_firstEigenvalue
    (suppliedMetric (N := N)) hcurv Ω hc ha hn
  change Bolza.firstEigenvalue N = Model.lambda1 X at hvalue
  rw [hvalue, bolzaFirstEigenvalue_eq]
  letI : PseudoEMetricSpace X.carrier := Model.intrinsicPseudoMetric X
  letI : PseudoEMetricSpace BolzaSurface := Model.intrinsicPseudoMetric bolzaModel
  obtain ⟨hle, heq⟩ := KYGlobal.AllGenusMaximality.maximality X
  refine ⟨hle, heq.trans ?_⟩
  change Nonempty (X.carrier ≃ᵢ BolzaSurface) ↔ _
  constructor
  · rintro ⟨F⟩
    refine ⟨e.symm.toDiffeomorph.toEquiv.trans F.toEquiv, fun x y => ?_⟩
    exact (F.isometry_toFun.edist_eq (e.symm x) (e.symm y)).trans
      (Model.distance_eq_of_smooth_isometry e.symm x y)
  · rintro ⟨F, hF⟩
    refine ⟨{ e.toDiffeomorph.toEquiv.trans F with isometry_toFun := fun x y => ?_ }⟩
    exact (hF (e x) (e y)).trans (Model.distance_eq_of_smooth_isometry e x y)

theorem bolzaEigenvalueBounds :
    3.83888721 < Bolza.firstEigenvalue BolzaSurface ∧
      Bolza.firstEigenvalue BolzaSurface ≤ 3.83888726 := by
  rw [bolzaFirstEigenvalue_eq]
  unfold bolzaModel
  rw [Reference.lambda_eq]
  let B := KYGlobal.MarkedWitness.witness
  exact ⟨KYBall.NativeEigenvalueBounds.sharp_lower B.geometry B.cover,
    KYBall.NativeMarkedTrialUpper.first_upper B.geometry B.cover⟩

end Bolza.PaperSkeleton.Model.SurfaceMaximality
