/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsBoundaryArcs
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
import Bolza.HyperbolicPants.DiskExtension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport

open Set Metric
open ThinPartFermi (Plane)
open CutMeshEqualityPantsBoundaryArcs CutMeshEqualityPantsArcAttachment

abbrev Rim := sphere (0 : Plane) 1

def rimPoint (z : Rim) : Disk :=
  ⟨z.val, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp z.property).le⟩

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

private theorem extend_rim (E : Rim ≃ₜ Rim) (z : Rim) :
    HyperbolicPants.DiskExtension.extend E (rimPoint z) = rimPoint (E z) :=
  Subtype.ext (HyperbolicPants.DiskExtension.extend_boundary E z)

/-- A marked chart between two boundary circles extends over the two disks.
In particular, the complementary boundary arc retains its parametrization. -/
theorem exists_marked_transport (e : A ≃ₜ Disk) (g : B ≃ₜ Disk)
    (S T : BoundaryArcs Rim) :
    ∃ E : A ≃ₜ B,
      (∀ t, E (e.symm (rimPoint (S.marked t))) = g.symm (rimPoint (T.marked t))) ∧
      (∀ t, E (e.symm (rimPoint (S.rest t))) = g.symm (rimPoint (T.rest t))) := by
  obtain ⟨F, hm, hr⟩ := exists_boundary_match S T
  let K := HyperbolicPants.DiskExtension.extend F
  let E := e.trans (K.trans g.symm)
  refine ⟨E, ?_, ?_⟩
  · intro t
    change g.symm (K (e (e.symm (rimPoint (S.marked t))))) = _
    rw [e.apply_symm_apply, extend_rim F, hm]
  · intro t
    change g.symm (K (e (e.symm (rimPoint (S.rest t))))) = _
    rw [e.apply_symm_apply, extend_rim F, hr]

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
