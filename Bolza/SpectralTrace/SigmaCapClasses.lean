/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCharacter
import Bolza.SpectralTrace.SigmaCapClassesElliptic
import Bolza.SpectralTrace.SigmaCapClassesIntegrability
import Bolza.SpectralTrace.SigmaCapClassesReassembly
import Bolza.SpectralTrace.SigmaCapClassesSupport

/-! The short-support cap split over the identity and the cone rotation classes. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCapClasses

open MeasureTheory
open scoped UpperHalfPlane BigOperators
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open OrientedTriangleDomainAction OrientedTriangleDomainPolygon
open SigmaCapClassesProfile SigmaCapClassesElliptic SigmaCapClassesIntegrability
open SigmaCapClassesSupport (k₂_cut)
open SigmaCapClassesReassembly (cap_eq_diagonal)
open SigmaCharacter (sigmaChar)
open ThinPartAmbientCharts (action)
open TwistedKernel (kernel)

local notation "F" => orientedFundamentalPolygon
local instance conjClassDecidable : DecidableEq (ConjClasses orientedGroup) := Classical.decEq _
local instance orientedAction : MulAction orientedGroup ℍ := action orientedGroup
local instance orientedIsometric : IsIsometricSMul orientedGroup ℍ := oriented_isometricSMul
local instance orientedProper : ProperlyDiscontinuousSMul orientedGroup ℍ :=
  oriented_properlyDiscontinuous

private theorem shortMotions_finite :
    {γ : orientedGroup | ∃ z ∈ F, dist z (γ • z) ≤ 6 / 5}.Finite := by
  obtain ⟨B, hB⟩ := oriented_bounded UpperHalfPlane.I
  apply (TwistedKernel.finite_motions (Γ := orientedGroup)
    UpperHalfPlane.I UpperHalfPlane.I (B + 6 / 5 + B)).subset
  rintro γ ⟨z, hz, hd⟩
  have hd' : dist (γ • z) (γ • UpperHalfPlane.I) ≤ B := by rw [dist_smul, dist_comm]; exact hB z hz
  change dist UpperHalfPlane.I (γ • UpperHalfPlane.I) ≤ _
  linarith only [dist_triangle UpperHalfPlane.I z (γ • z),
    dist_triangle UpperHalfPlane.I (γ • z) (γ • UpperHalfPlane.I), hd, hd', hB z hz]

/-- Exactly the elements with a displacement within the support radius somewhere on the polygon. -/
def shortMotions : Finset orientedGroup := shortMotions_finite.toFinset

theorem mem_shortMotions (γ : orientedGroup) :
    γ ∈ shortMotions ↔ ∃ z ∈ F, dist z (γ • z) ≤ 6 / 5 :=
  shortMotions_finite.mem_toFinset

/-- Tags are the conjugacy classes of the nonidentity rotation powers at the three vertices. -/
def ellipticTags : Finset (ConjClasses orientedGroup) := by
  classical
  exact ellipticReps.image ConjClasses.mk

private theorem trace_conj {g h : orientedGroup} (he : IsConj g h) :
    Matrix.trace (sigmaChar g).val = Matrix.trace (sigmaChar h).val := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp he
  have hcancel : (sigmaChar a⁻¹).val * (sigmaChar a).val = 1 := by
    rw [← Matrix.UnitaryGroup.mul_val, ← map_mul, inv_mul_cancel, map_one, Matrix.UnitaryGroup.one_val]
  rw [map_mul, map_mul, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hcancel, Matrix.one_mul]

/-- The character is constant on each tag and is the trace on its cone representative. -/
def classTrace (c : ConjClasses orientedGroup) : ℂ :=
  Quotient.lift (fun γ => Matrix.trace (sigmaChar γ).val)
    (fun _ _ h => trace_conj h) c

/-- The contribution of a class before the orbital integral is evaluated. -/
def classMass (c : ConjClasses orientedGroup) : ℂ := by
  classical
  exact ∑ γ ∈ shortMotions with ConjClasses.mk γ = c,
    ∫ z in F, k₂ (dist z (γ • z))

private theorem elliptic_image_subset_window :
    ellipticTags ⊆ shortMotions.image ConjClasses.mk := by
  classical
  intro c hc
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨i, n, _, _, rfl⟩ := mem_ellipticReps.mp hγ
  refine Finset.mem_image.mpr ⟨_, (mem_shortMotions _).mpr ⟨conePoint i, conePoint_mem i, ?_⟩, rfl⟩
  have hfix (m : ℕ) : coneRotation i ^ m • conePoint i = conePoint i := by
    induction m with
    | zero => rw [pow_zero, one_smul]
    | succ m ih => rw [pow_succ, mul_smul, coneRotation_fixes i, ih]
  rw [hfix, dist_self]
  norm_num

private theorem identity_mem_window : (1 : orientedGroup) ∈ shortMotions := by
  refine (mem_shortMotions _).mpr ⟨conePoint 0, conePoint_mem 0, ?_⟩
  rw [one_smul, dist_self]
  norm_num

private theorem identity_not_elliptic : ConjClasses.mk (1 : orientedGroup) ∉ ellipticTags := by
  classical
  intro h
  obtain ⟨r, hr, he⟩ := Finset.mem_image.mp h
  exact ellipticReps_ne_one hr (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he))

private theorem tags_eq
    (hshort : ∀ γ : orientedGroup, ∀ z : ℍ, dist z (γ • z) ≤ 6 / 5 → ∃ w : ℍ, γ • w = w) :
    shortMotions.image ConjClasses.mk = insert (ConjClasses.mk 1) ellipticTags := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hc
    by_cases he : γ = 1
    · simp [he]
    · obtain ⟨z, _, hz⟩ := (mem_shortMotions γ).mp hγ
      obtain ⟨r, hr, hconj⟩ := exists_ellipticRep γ he (hshort γ z hz)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨r, hr, ConjClasses.mk_eq_mk_iff_isConj.mpr hconj⟩)
  · intro hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact Finset.mem_image_of_mem _ identity_mem_window
    · exact elliptic_image_subset_window hc

private theorem classMass_one :
    classMass (ConjClasses.mk 1) = ∫ _z in F, k₂ 0 := by
  classical
  have hf : (shortMotions.filter (fun γ => ConjClasses.mk γ = ConjClasses.mk 1)) =
      {1} := by
    ext γ
    simp only [Finset.mem_filter, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left,
      Finset.mem_singleton]
    refine ⟨And.right, ?_⟩
    rintro rfl
    exact ⟨identity_mem_window, rfl⟩
  unfold classMass
  rw [hf, Finset.sum_singleton]
  simp only [one_smul, dist_self]

private theorem classTrace_one : classTrace (ConjClasses.mk 1) = 3 := by
  change Matrix.trace (sigmaChar 1).val = 3
  rw [map_one, Matrix.UnitaryGroup.one_val, Matrix.trace_one]
  norm_num

/-- The cap is the identity term plus finite, character-weighted cone classes.
Each class sum retains the contributions of its conjugates meeting the displacement window. -/
theorem cap_classes :
    letI := action orientedGroup
    (hshort : ∀ γ : orientedGroup, ∀ z : ℍ, dist z (γ • z) ≤ 6 / 5 → ∃ w : ℍ, γ • w = w) →
    (((∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖kernel sigmaChar halfProfile z w i j‖ ^ 2) : ℝ) : ℂ) =
      (∫ _z in F, k₂ 0) * 3 + ∑ c ∈ ellipticTags, classMass c * classTrace c := by
  classical
  intro hshort
  rw [cap_eq_diagonal]
  have hs (z : ℍ) (hz : z ∈ F) (γ : orientedGroup) (hn : k₂ (dist z (γ • z)) ≠ 0) :
      γ ∈ shortMotions := by
    refine (mem_shortMotions γ).mpr ⟨z, hz, le_of_not_gt (fun hl => hn (k₂_cut ?_))⟩
    rwa [abs_of_nonneg dist_nonneg]
  rw [AiUnfold.geometric_classes volume F oriented_measurableSet sigmaChar k₂ shortMotions
    ConjClasses.mk hs (fun γ _ => integrable_displacement γ)]
  calc
    _ = ∑ c ∈ shortMotions.image ConjClasses.mk, classMass c * classTrace c := by
      apply Finset.sum_congr rfl
      intro c _
      rw [classMass, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro γ hγ
      rw [← (Finset.mem_filter.mp hγ).2]
      rfl
    _ = _ := by
      rw [tags_eq hshort, Finset.sum_insert identity_not_elliptic, classMass_one, classTrace_one]

end Bolza.SpectralTrace.SigmaCapClasses
