/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFiniteCapRounding
public import Bolza.CutMeshPlanarNormalSphereCapInversion
import all Bolza.CutMeshPlanarNormalSphereCapPosition
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPole

open Set Metric Topology
open scoped ComplexConjugate
open CutMeshPlanarNormalReciprocalDisk CutMeshPlanarNormalSphereCapInversion
open CutMeshPlanarNormalSphereCapPosition
open HighSystoleGeometryBetaFiniteCapRounding

private theorem round_image_disjoint (A : Fin 4 → Set ℂ) (c : Fin 4 → ℂ) (r : Fin 4 → ℝ)
    (H : ℂ ≃ₜ ℂ) (hH : ∀ i, H '' A i = closedBall (c i) (r i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    Pairwise fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)) := by
  intro i j hij
  rw [← hH i, ← hH j]
  exact Set.disjoint_image_of_injective H.injective (hd hij)

/-- After rounding the four convex caps, send the chosen outer cap
to infinity. The three other caps remain round disks in the same
finite complex chart. -/
theorem exists_exterior_and_three_inner_caps (A : Fin 4 → Set ℂ)
    (hc : ∀ i, IsCompact (A i)) (hv : ∀ i, Convex ℝ (A i))
    (hi : ∀ i, (interior (A i)).Nonempty) (hd : Pairwise fun i j => Disjoint (A i) (A j))
    {R : ℝ} (hR : 0 < R) :
    ∃ (F : OnePoint ℂ ≃ₜ OnePoint ℂ) (radius : ℝ), R ≤ radius ∧
      F '' (includeComplex '' A 0) = (includeComplex '' ball 0 radius)ᶜ ∧
      ∀ i : Fin 4, i ≠ 0 → ∃ (z : ℂ) (s : ℝ), 0 < s ∧
        F '' (includeComplex '' A i) = includeComplex '' closedBall z s := by
  classical
  choose c hcenter using hi
  obtain ⟨H, r, hround⟩ := exists_round_finite_caps A c (fun _ => R⁻¹)
    hc hv hcenter hd (fun _ => inv_pos.mpr hR)
  have hrd := round_image_disjoint A c r H (fun i => (hround i).2.2) hd
  let K := poleMove (c 0)
  let F := H.onePointCongr.trans K
  have himage (i : Fin 4) :
      F '' (includeComplex '' A i) = K '' (includeComplex '' closedBall (c i) (r i)) := by
    change (K ∘ H.onePointCongr) '' (includeComplex '' A i) = _
    rw [image_comp]
    congr 1
    rw [image_image]
    change (includeComplex ∘ H) '' A i = _
    rw [image_comp, (hround i).2.2]
  refine ⟨F, (r 0)⁻¹, (le_inv_comm₀ hR (hround 0).1).mpr (hround 0).2.1, ?_, ?_⟩
  · rw [himage 0, poleMove_center_closedCap (hround 0).1]
  · intro i hi₀
    have hn : c 0 ∉ closedBall (c i) (r i) :=
      fun h => disjoint_left.mp (hrd hi₀) h (mem_closedBall_self (hround 0).1.le)
    have hdist : r i < ‖c i - c 0‖ := by
      rw [mem_closedBall, dist_comm, dist_eq_norm] at hn
      exact lt_of_not_ge hn
    let z := conj (c i - c 0) / (diskPower (c i - c 0) (r i) : ℂ)
    let s := r i / diskPower (c i - c 0) (r i)
    refine ⟨z, s, div_pos (hround i).1 (diskPower_pos (hround i).1 hdist), ?_⟩
    rw [himage i, poleMove_off_center_closedCap (hround i).1 hdist]

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPole
