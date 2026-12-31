/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCharacteristicInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistCharacteristic

open Set Topology Metric
open CutMeshExistCharacteristicInverse

/-- The characteristic map and its three images, with the exact CW ball
and sphere conventions. This construction is independent of the cut. -/
structure Characteristic (n : ℕ) {Y : Type} [TopologicalSpace Y]
    (O K B : Set Y) where
  map : PartialEquiv (Fin n → ℝ) Y
  source : map.source = ball 0 1
  continuous_closed : ContinuousOn map (closedBall 0 1)
  continuous_inverse : ContinuousOn map.symm map.target
  open_image : map '' ball 0 1 = O
  closed_image : map '' closedBall 0 1 = K
  boundary_image : map '' sphere 0 1 = B

private theorem image_of_parameterSet {n : ℕ} {S Y : Type} [TopologicalSpace S]
    (E : S ≃ₜ closedBall (0 : Fin n → ℝ) 1) (f : S → Y)
    (F : (Fin n → ℝ) → Y)
    (hF : ∀ v : closedBall (0 : Fin n → ℝ) 1, F v.val = f (E.symm v))
    {V : Set (Fin n → ℝ)} (hV : V ⊆ closedBall 0 1) :
    F '' V = f '' ((fun t => (E t).val) ⁻¹' V) := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    let vD : closedBall (0 : Fin n → ℝ) 1 := ⟨v, hV hv⟩
    have hm : (E (E.symm vD)).val ∈ V := by rw [E.apply_symm_apply]; exact hv
    exact ⟨E.symm vD, hm, (hF vD).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(E t).val, ht, (hF (E t)).trans (congrArg f (E.symm_apply_apply t))⟩

/-- Pass from a continuous simplex map to the CW characteristic map. An
interior fiber must be a singleton even among points on the closed simplex. -/
theorem exists_characteristic {n : ℕ} {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    [T2Space Y] (E : S ≃ₜ closedBall (0 : Fin n → ℝ) 1)
    (U : Set S) (hU : ∀ t, (E t).val ∈ ball 0 1 ↔ t ∈ U)
    (f : S → Y) (hf : Continuous f)
    (hfiber : ∀ u ∈ U, ∀ v, f u = f v → u = v) :
    Nonempty (Characteristic n (f '' U) (range f) (f '' Uᶜ)) := by
  classical
  let D := closedBall (0 : Fin n → ℝ) 1
  let F (v : Fin n → ℝ) : Y :=
    if hv : v ∈ D then f (E.symm ⟨v, hv⟩) else f (E.symm ⟨0, by simp [D]⟩)
  have hF (v : D) : F v.val = f (E.symm v) := by
    rcases v with ⟨v, hv⟩
    simp only [F, dif_pos hv] <;> rfl
  have hcont : ContinuousOn F D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : D.domRestrict F = f ∘ E.symm := funext hF
    rw [he]
    exact hf.comp E.symm.continuous
  have huniq (u : Fin n → ℝ) (hu : u ∈ ball 0 1) (v : Fin n → ℝ) (hv : v ∈ D)
      (h : F u = F v) : u = v := by
    let uD : D := ⟨u, ball_subset_closedBall hu⟩
    let vD : D := ⟨v, hv⟩
    have huE : (E (E.symm uD)).val ∈ ball 0 1 := by rw [E.apply_symm_apply]; exact hu
    have he : E.symm uD = E.symm vD :=
      hfiber _ ((hU _).mp huE) _ ((hF uD).symm.trans (h.trans (hF vD)))
    exact congrArg (fun z : D => z.val) (E.symm.injective he)
  have hinj : InjOn F (ball 0 1) := fun u hu v hv h =>
    huniq u hu v (ball_subset_closedBall hv) h
  let p := Set.InjOn.toPartialEquiv F (ball 0 1) hinj
  have hBall : ((fun t => (E t).val) ⁻¹' ball 0 1) = U := Set.ext hU
  have hClosed : ((fun t => (E t).val) ⁻¹' D) = univ := by
    exact eq_univ_iff_forall.mpr fun t => (E t).property
  have hSphere : ((fun t => (E t).val) ⁻¹' sphere 0 1) = Uᶜ := by
    ext t
    change (E t).val ∈ sphere 0 1 ↔ t ∉ U
    rw [← closedBall_sdiff_ball]
    exact ⟨fun h hu => h.2 ((hU t).mpr hu),
      fun h => ⟨(E t).property, fun ht => h ((hU t).mp ht)⟩⟩
  refine ⟨⟨p, rfl, hcont, ?_, ?_, ?_, ?_⟩⟩
  · refine continuousOn_inverse_of_compact p (D := D) (isCompact_closedBall 0 1)
      ball_subset_closedBall hcont ?_
    intro u hu v hv h
    exact (huniq v hv u hu h.symm).symm
  · change F '' ball 0 1 = _
    rw [image_of_parameterSet E f F hF ball_subset_closedBall, hBall]
  · change F '' D = _
    rw [image_of_parameterSet E f F hF Subset.rfl, hClosed, image_univ]
  · change F '' sphere 0 1 = _
    rw [image_of_parameterSet E f F hF sphere_subset_closedBall, hSphere]

end Bolza.PaperSkeleton.BersDraft.CutMeshExistCharacteristic
