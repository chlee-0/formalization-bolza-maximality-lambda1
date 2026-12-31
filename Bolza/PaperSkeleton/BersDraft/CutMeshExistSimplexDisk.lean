/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRootDisk
import Bolza.ThinPartCellDisks

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSimplexDisk

open Set Metric Convexity
open CutMeshCellRealization CutMeshEqualityPantsRootDisk CutMeshEqualityPantsSimplexSides
open ThinPartCellDisks

/-- The two-cell model uses the exact sup-norm ball of the CW constructor.
Its open ball corresponds to positive barycentric weights. -/
theorem exists_simplexDisk :
    ∃ E : FaceDomain ≃ₜ closedBall (0 : Fin 2 → ℝ) 1,
      ∀ t, (E t).val ∈ ball 0 1 ↔ t ∈ positiveWeights := by
  obtain ⟨G, hG⟩ := exists_root_disk
  let H : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ closedBall (0 : ThinPartFermi.Plane) 1 :=
    twoCoordinates.toHomeomorph.subtype (by
      intro u
      have h := twoCoordinates.isometry.preimage_closedBall (0 : Fin 2 → ℝ) 1
      rw [twoCoordinates_zero] at h
      exact (Set.ext_iff.mp h u).symm)
  refine ⟨G.trans H.symm, fun t => ?_⟩
  have he : twoCoordinates (H.symm (G t)).val = (G t).val :=
    congrArg (fun u : closedBall (0 : ThinPartFermi.Plane) 1 => u.val) (H.apply_symm_apply (G t))
  have hb := twoCoordinates.isometry.preimage_ball (0 : Fin 2 → ℝ) 1
  rw [twoCoordinates_zero] at hb
  have hball : (H.symm (G t)).val ∈ ball 0 1 ↔ (G t).val ∈ ball 0 1 := by
    rw [← he]
    exact (Set.ext_iff.mp hb _).symm
  refine hball.trans ?_
  constructor
  · intro ht
    rcases face_positive_or_side t with hp | hs
    · exact hp
    · exact (Set.disjoint_left.mp sphere_disjoint_ball ((hG t).mpr hs) ht).elim
  · intro ht
    have hnot : (G t).val ∉ sphere 0 1 := by
      intro hc
      obtain ⟨i, s, rfl⟩ := (hG t).mp hc
      have h := ht (i + 2)
      rw [side_weight_zero] at h
      exact (lt_irrefl 0) h
    rw [← closedBall_sdiff_sphere]
    exact ⟨(G t).property, hnot⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSimplexDisk
