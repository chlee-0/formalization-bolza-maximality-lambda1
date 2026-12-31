/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapClasses

/-! The finite class split for unitary characters of finite degree. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoCapClasses

open MeasureTheory
open scoped UpperHalfPlane BigOperators
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open OrientedTriangleDomainAction OrientedTriangleDomainPolygon
open SigmaCapClassesProfile SigmaCapClassesElliptic SigmaCapClassesIntegrability
open SigmaCapClassesSupport (k₂_cut)
open SigmaCapClassesReassembly (cap_eq_diagonal)
open SigmaCapClasses (shortMotions mem_shortMotions ellipticTags classMass)
open ThinPartAmbientCharts (action)
open TwistedKernel (kernel)

local notation "F" => orientedFundamentalPolygon
local instance conjClassDecidable : DecidableEq (ConjClasses orientedGroup) :=
  SigmaCapClasses.conjClassDecidable
local instance orientedAction : MulAction orientedGroup ℍ := action orientedGroup
local instance orientedIsometric : IsIsometricSMul orientedGroup ℍ := oriented_isometricSMul
local instance orientedProper : ProperlyDiscontinuousSMul orientedGroup ℍ :=
  oriented_properlyDiscontinuous

section FiniteDegree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (χ : orientedGroup →* Matrix.unitaryGroup ι ℂ)

private theorem trace_conj {g h : orientedGroup} (he : IsConj g h) :
    Matrix.trace (χ g).val = Matrix.trace (χ h).val := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp he
  have hcancel : (χ a⁻¹).val * (χ a).val = 1 := by
    rw [← Matrix.UnitaryGroup.mul_val, ← map_mul, inv_mul_cancel, map_one, Matrix.UnitaryGroup.one_val]
  rw [map_mul, map_mul, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hcancel, Matrix.one_mul]

/-- The character is constant on each tag and is the trace on its cone representative. -/
def classTraceFinite (c : ConjClasses orientedGroup) : ℂ :=
  Quotient.lift (fun γ => Matrix.trace (χ γ).val)
    (fun _ _ h => trace_conj χ h) c

private theorem elliptic_image_subset_window :
    ellipticTags ⊆ shortMotions.image ConjClasses.mk := by
  classical
  intro c hc
  unfold ellipticTags at hc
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
  unfold ellipticTags at h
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
      apply Finset.mem_insert_of_mem
      unfold ellipticTags
      exact Finset.mem_image.mpr ⟨r, hr, ConjClasses.mk_eq_mk_iff_isConj.mpr hconj⟩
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

private theorem classTraceFinite_one :
    classTraceFinite χ (ConjClasses.mk 1) = (Fintype.card ι : ℂ) := by
  change Matrix.trace (χ 1).val = (Fintype.card ι : ℂ)
  rw [map_one, Matrix.UnitaryGroup.one_val, Matrix.trace_one]

/-- The cap is the identity term plus finite, character-weighted cone classes.
Each class sum retains the contributions of its conjugates meeting the displacement window. -/
theorem cap_classes_finite :
    letI := action orientedGroup
    (hshort : ∀ γ : orientedGroup, ∀ z : ℍ, dist z (γ • z) ≤ 6 / 5 → ∃ w : ℍ, γ • w = w) →
    (((∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖kernel χ halfProfile z w i j‖ ^ 2) : ℝ) : ℂ) =
      (∫ _z in F, k₂ 0) * (Fintype.card ι : ℂ) +
        ∑ c ∈ ellipticTags, classMass c * classTraceFinite χ c := by
  classical
  intro hshort
  rw [cap_eq_diagonal]
  have hs (z : ℍ) (hz : z ∈ F) (γ : orientedGroup) (hn : k₂ (dist z (γ • z)) ≠ 0) :
      γ ∈ shortMotions := by
    refine (mem_shortMotions γ).mpr ⟨z, hz, le_of_not_gt (fun hl => hn (k₂_cut ?_))⟩
    rwa [abs_of_nonneg dist_nonneg]
  rw [AiUnfold.geometric_classes volume F oriented_measurableSet χ k₂ shortMotions
    ConjClasses.mk hs (fun γ _ => integrable_displacement γ)]
  calc
    _ = ∑ c ∈ shortMotions.image ConjClasses.mk, classMass c * classTraceFinite χ c := by
      apply Finset.sum_congr rfl
      intro c _
      rw [classMass, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro γ hγ
      rw [← (Finset.mem_filter.mp hγ).2]
      rfl
    _ = _ := by
      rw [tags_eq hshort, Finset.sum_insert identity_not_elliptic, classMass_one, classTraceFinite_one χ]

end FiniteDegree

/-- The class trace in the degree-three rotation cap. -/
def classTrace (χ : orientedGroup →* Matrix.unitaryGroup (Fin 3) ℂ)
    (c : ConjClasses orientedGroup) : ℂ :=
  classTraceFinite χ c

/-- The finite class formula for the degree-three rotation cap. -/
theorem cap_classes (χ : orientedGroup →* Matrix.unitaryGroup (Fin 3) ℂ) :
    letI := action orientedGroup
    (hshort : ∀ γ : orientedGroup, ∀ z : ℍ, dist z (γ • z) ≤ 6 / 5 → ∃ w : ℍ, γ • w = w) →
    (((∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖kernel χ halfProfile z w i j‖ ^ 2) : ℝ) : ℂ) =
      (∫ _z in F, k₂ 0) * 3 + ∑ c ∈ ellipticTags, classMass c * classTrace χ c := by
  letI := action orientedGroup
  intro hshort
  simpa only [Fintype.card_fin, Nat.cast_ofNat, classTrace] using cap_classes_finite χ hshort

set_option pp.fullNames true in
#print axioms cap_classes_finite

end Bolza.SpectralTrace.RhoCapClasses
