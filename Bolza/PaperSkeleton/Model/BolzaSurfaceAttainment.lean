/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Model.BolzaSurface
import Bolza.PaperSkeleton.Model.SurfaceGenus
import Bolza.KYBall.AreaNormalizationReference
import Bolza.PaperSkeleton.BolzaFN.Fiber.ReferenceArea
import Bolza.PaperSkeleton.GenusExhaustion
import Bolza.PaperSkeleton.SmoothHyperbolicQuotient
import Bolza.PaperSkeleton.YangYau.AnalyticGenus
import Bolza.PaperSkeleton.YangYau.ComplexAtlas
import Bolza.ThinPartRealModel
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

/-! The canonical Bolza surface satisfies the geometric hypotheses of the maximality theorems. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.BolzaSurface

open Bundle CovariantDerivative Manifold
open scoped ContDiff Manifold UpperHalfPlane
open PaperSkeleton
open PaperSkeleton.YangYau.ComplexAtlasCharts
open ThinPartRealModel (coordinates)

local notation "Plane" => ℝ × ℝ
local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)

/-- The canonical Bolza surface is connected by its upper half-plane projection. -/
instance connectedSpace : ConnectedSpace BolzaSurface :=
  YangYau.AnalyticGenus.carrier_connected bolzaModel

/-- The canonical Bolza surface has genus two. -/
theorem hasGenusTwo : Bolza.HasGenus BolzaSurface 2 := by
  let B := KYGlobal.MarkedWitness.witness
  exact GenusExhaustion.hasGenusTwo_of_area_eq_four_pi (Reference.surface B)
    ((BolzaFN.Fiber.reference_area_eq_atlas B).trans
      (KYBall.AreaNormalizationReference.atlas_area_four_pi B.geometry B.cover B.systoleInput))

private theorem projection_isLocalRiemannianIsometry :
    TauCeti.IsLocalRiemannianIsometry C P bolzaModel.projection where
  contMDiff := bolzaModel.localDiffeo.contMDiff.of_le (by simp)
  isInvertible_mfderiv := bolzaModel.localDiffeo.isInvertible_mfderiv (by simp)
  inner_mfderiv z u v := (bolzaModel.pullback z u v).trans
    (SmoothHyperbolicQuotient.poincare_inner z u v).symm

local instance : IsContMDiffRiemannianBundle P 1 Plane
    (fun x : BolzaSurface => TangentSpace P x) :=
  Model.regularMetric bolzaModel

local instance : IsContMDiffRiemannianBundle P 2 Plane
    (fun x : BolzaSurface => TangentSpace P x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- The smooth metric on the canonical Bolza surface has sectional curvature `-1`. -/
theorem constantSectionalCurvature :
    (leviCivitaConnection P BolzaSurface).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection P) (-1) := by
  intro y u v huv
  obtain ⟨z, rfl⟩ := Model.projection_surjective bolzaModel y
  let h := projection_isLocalRiemannianIsometry
  obtain ⟨e, he⟩ := h.exists_linearIsometryEquiv_eq_mfderiv z
  obtain ⟨a, rfl⟩ := e.surjective u
  obtain ⟨b, rfl⟩ := e.surjective v
  simp only [← LinearIsometryEquiv.coe_toLinearIsometry] at huv
  have hab := e.toLinearIsometry.linearIndependent_pair_iff.1 huv
  rw [he, he, h.sectionalCurvature_mfderiv]
  exact TauCeti.UpperHalfPlane.hasConstantSectionalCurvature z a b hab

private theorem real_transition_positive (z u : ℍ) :
    TauCeti.OrientationPreservingOn P
      ((realChart bolzaModel z).symm.trans (realChart bolzaModel u))
      ((realChart bolzaModel z).symm.trans (realChart bolzaModel u)).source := by
  let e := (chart bolzaModel z).symm.trans (chart bolzaModel u)
  have he := YangYau.ComplexAtlasTransitions.transition_holomorphic bolzaModel z u
  have he' : ContDiffOn ℂ ω e.symm e.target := by
    rw [← OpenPartialHomeomorph.symm_source e]
    simpa only [e, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using
      YangYau.ComplexAtlasTransitions.transition_holomorphic bolzaModel u z
  have hpos := e.orientationPreservingOn_of_differentiableOn
    (he.differentiableOn (by simp)) (he'.differentiableOn (by simp))
  have hre :
      realChart bolzaModel z = ThinPartRealModel.chart (chart bolzaModel z) := rfl
  have hru :
      realChart bolzaModel u = ThinPartRealModel.chart (chart bolzaModel u) := rfl
  letI := YangYau.ComplexAtlas.chartedSpace bolzaModel
  rw [hre, hru, ThinPartRealModel.transition_source]
  rw [TauCeti.orientationPreservingOn_iff] at hpos ⊢
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, Set.range_id, fderivWithin_univ,
    differentiableWithinAt_univ, id_eq] at hpos ⊢
  intro x hx
  obtain ⟨hdiff, hdet⟩ := hpos (coordinates.symm x) hx
  have hcomp := coordinates.hasFDerivAt.comp x
    (hdiff.hasFDerivAt.comp x coordinates.symm.hasFDerivAt)
  rw [ThinPartRealModel.transition]
  change DifferentiableAt ℝ (coordinates ∘ e ∘ coordinates.symm) x ∧
    0 < LinearMap.det
      (fderiv ℝ (coordinates ∘ e ∘ coordinates.symm) x : Plane →ₗ[ℝ] Plane)
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [hcomp.fderiv]
  have hconj := LinearMap.det_conj (fderiv ℝ e (coordinates.symm x)).toLinearMap
    coordinates.toLinearEquiv
  calc
    0 < LinearMap.det (fderiv ℝ e (coordinates.symm x) : ℂ →ₗ[ℝ] ℂ) := hdet
    _ = _ := hconj.symm.trans (congrArg
      (fun L : Plane →ₗ[ℝ] Plane => LinearMap.det L) (LinearMap.ext fun _ => rfl))

private theorem oriented_atlas :
    TauCeti.IsOrientedAtlas P ω (Set.range (realChart bolzaModel)) where
  subset_maximalAtlas := by
    rintro _ ⟨z, rfl⟩
    exact YangYau.ComplexAtlasRealCompatibility.realChart_maximal bolzaModel z
  exists_mem_source x := by
    obtain ⟨z, rfl⟩ := Model.projection_surjective bolzaModel x
    exact ⟨_, ⟨z, rfl⟩, (realChart_source bolzaModel z).symm ▸ chart_cover bolzaModel z⟩
  symm_trans_mem := by
    rintro _ _ ⟨z, rfl⟩ ⟨u, rfl⟩
    rw [TauCeti.mem_orientationPreservingGroupoid_iff]
    refine ⟨real_transition_positive z u, ?_⟩
    rw [← OpenPartialHomeomorph.symm_source
      ((realChart bolzaModel z).symm.trans (realChart bolzaModel u))]
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using
      real_transition_positive u z

/-- The orientation induced by the holomorphic quotient charts. -/
def orientation : TauCeti.Manifold.Orientation P BolzaSurface (Fin 2) :=
  oriented_atlas.orientation
    ((Module.finBasis ℝ Plane).reindex (finCongr (by simp [Module.finrank_prod]))).orientation
    (by simp [Module.finrank_prod])

end Bolza.BolzaSurface
