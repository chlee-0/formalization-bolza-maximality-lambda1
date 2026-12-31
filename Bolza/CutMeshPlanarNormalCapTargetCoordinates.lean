/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalTargetCapSupports
public import Bolza.CutMeshPlanarNormalSphereCapNeighborhoods
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCapTargetCoordinates

open Set Metric Topology
open ThinPartFermi (Plane)
open CutMeshPlanarNormalPlaneInSphere CutMeshPlanarNormalTargetCapSupports
open CutMeshPlanarNormalSphereCapInversion CutMeshPlanarNormalSphereCapNeighborhoods

local notation "cuffCenter" => ThetaFamily.DoublePlanarCollar.center

/-- The same real plane, with the product norm used by the pants model. -/
abbrev capPlaneChart : ℂ ≃ₜ Plane := Complex.equivRealProdCLM.toHomeomorph

/-- A Euclidean disk in the product coordinates of the reference pants. -/
def roundDisk (p : ℂ) (r : ℝ) : Set Plane :=
  capPlaneChart '' closedBall p r

theorem roundDisk_compact (p : ℂ) (r : ℝ) : IsCompact (roundDisk p r) :=
  (isCompact_closedBall p r).image capPlaneChart.continuous

theorem roundDisk_convex (p : ℂ) (r : ℝ) : Convex ℝ (roundDisk p r) :=
  (convex_closedBall p r).linear_image Complex.equivRealProdCLM.toContinuousLinearMap.toLinearMap

theorem roundDisk_interior (p : ℂ) {r : ℝ} (hr : 0 < r) :
    interior (roundDisk p r) = capPlaneChart '' ball p r := by
  rw [roundDisk, ← capPlaneChart.image_interior, interior_closedBall _ hr.ne']

private theorem capPlaneChart_image_coe (S : Set ℂ) :
    capPlaneChart.onePointCongr '' (includeComplex '' S) = includePlane '' (capPlaneChart '' S) := by
  rw [image_image]
  change (includePlane ∘ capPlaneChart) '' S = _
  rw [image_comp]

private theorem planeMark_one :
    capPlaneChart.onePointCongr (capMark 1) = includePlane (cuffCenter 1) := by
  have hn : (1 : Fin 3) ≠ 0 := by decide +kernel
  rw [capMark, if_neg hn, if_pos (show (1 : Fin 3) = 1 from rfl)]
  change includePlane (Complex.equivRealProdCLM (-1)) = includePlane (cuffCenter 1)
  congr 1 <;> norm_num [Complex.equivRealProdCLM_apply, ThetaFamily.DoublePlanarCollar.center, hn]

private theorem planeMark_two :
    capPlaneChart.onePointCongr (capMark 2) = includePlane (cuffCenter 2) := by
  have hn : (2 : Fin 3) ≠ 0 := by decide +kernel
  have hn' : (2 : Fin 3) ≠ 1 := by decide +kernel
  rw [capMark, if_neg hn, if_neg hn']
  change includePlane (Complex.equivRealProdCLM 1) = includePlane (cuffCenter 2)
  congr 1 <;> norm_num [Complex.equivRealProdCLM_apply, ThetaFamily.DoublePlanarCollar.center, hn, hn']

/-- Place the round caps in the target support neighborhoods and express
their exact shapes in the coordinates of the planar pants model. -/
theorem exists_caps_in_target_plane (c : Fin 3 → ℂ) (r : Fin 3 → ℝ)
    (hr : ∀ i, 0 < r i)
    (hdis : Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)))) :
    let A := fun i => includeComplex '' closedBall (c i) (r i)
    ∃ K : OnePoint ℂ ≃ₜ OnePoint Plane,
      (∀ i, K '' A i ⊆ targetNeighborhood i) ∧
      (∀ i, i ≠ 0 → includePlane (cuffCenter i) ∈ interior (K '' A i)) ∧
      (∃ (p : ℂ) (s : ℝ), 0 < s ∧ K '' A 0 = (includePlane '' interior (roundDisk p s))ᶜ) ∧
      ∀ i, i ≠ 0 → ∃ (p : ℂ) (s : ℝ), 0 < s ∧ K '' A i = includePlane '' roundDisk p s := by
  let J := capPlaneChart.onePointCongr
  let U := fun i => J ⁻¹' targetNeighborhood i
  have hmark (i : Fin 3) (hi : i ≠ 0) : J (capMark i) = includePlane (cuffCenter i) := by
    fin_cases i
    · exact (hi rfl).elim
    · exact planeMark_one
    · exact planeMark_two
  have hnear (i : Fin 3) : capMark i ∈ U i := by
    change J (capMark i) ∈ targetNeighborhood i
    by_cases hi : i = 0
    · subst i
      change OnePoint.infty ∈ targetNeighborhood 0
      rw [targetNeighborhood, if_pos rfl]
      rintro ⟨x, _, h⟩
      exact OnePoint.coe_ne_infty x h
    · rw [hmark i hi, targetNeighborhood, if_neg hi]
      exact mem_image_of_mem includePlane (mem_ball_self (by norm_num))
  obtain ⟨F, hF, houter, hinner⟩ := exists_place_round_caps c r hr hdis U
    (fun i => (targetNeighborhood_open i).preimage J.continuous) hnear
  let K := F.trans J
  have he (i : Fin 3) : K '' (includeComplex '' closedBall (c i) (r i)) =
      J '' (F '' (includeComplex '' closedBall (c i) (r i))) := by
    change (J ∘ F) '' (includeComplex '' closedBall (c i) (r i)) = _
    rw [image_comp]
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [he i]
    exact image_subset_iff.mpr (hF i).1
  · intro i hi
    rw [he i, ← J.image_interior, ← hmark i hi]
    exact mem_image_of_mem J (hF i).2
  · obtain ⟨p, s, hs, hp⟩ := houter
    refine ⟨p, s, hs, ?_⟩
    rw [he 0, hp, image_compl_eq J.bijective, roundDisk_interior p hs]
    exact congrArg (fun A : Set (OnePoint Plane) => Aᶜ) (capPlaneChart_image_coe (ball p s))
  · intro i hi
    obtain ⟨p, s, hs, hp⟩ := hinner i hi
    refine ⟨p, s, hs, ?_⟩
    rw [he i, hp]
    exact capPlaneChart_image_coe (closedBall p s)

end Bolza.CutMeshPlanarNormalCapTargetCoordinates
