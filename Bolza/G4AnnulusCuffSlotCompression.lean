/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCuffAngularLength
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusCuffSlotCompression

open Set Function Topology
open CutMeshPlanarNormalCuffAngularLength

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The cumulative cuff angle is strictly increasing on each original
closed cuff interval, including both endpoints. -/
theorem strictMonoOn_cuffAngle_slot (a c : ι → unitInterval) (hab : ∀ j, a j < c j) (i : ι) :
    StrictMonoOn (cuffAngle a c hab) (Icc (a i) (c i)) := by
  intro x hx y hy hxy
  apply lt_of_le_of_ne (cuffAngle_monotone a c hab hxy.le)
  intro he
  rcases (cuffAngle_eq_iff a c hab hxy).mp he i with h | h
  · exact (hxy.trans_le hy.2).not_ge h
  · exact (hx.1.trans_lt hxy).not_ge h

/-- Keep the closed cuff slot and its native parameter after angular
compression. Its full image is the closed interval between the two
compressed endpoints. -/
theorem cuffAngle_closed_slot (a c : ι → unitInterval) (hab : ∀ j, a j < c j)
    (i : ι) (u : unitInterval → unitInterval)
    (hu : Continuous u) (hi : Injective u) (hI : range u = Icc (a i) (c i)) :
    IsClosedEmbedding (cuffAngle a c hab ∘ u) ∧
      range (cuffAngle a c hab ∘ u) = Icc (cuffAngle a c hab (a i)) (cuffAngle a c hab (c i)) := by
  have hcon := (cuffAngle_continuous a c hab).comp hu
  have hsub (t : unitInterval) : u t ∈ Icc (a i) (c i) :=
    (congrArg (fun S : Set unitInterval => u t ∈ S) hI).mp (mem_range_self t)
  have hmono := strictMonoOn_cuffAngle_slot a c hab i
  refine ⟨hcon.isClosedEmbedding (fun x y h => hi (hmono.injOn (hsub x) (hsub y) h)), ?_⟩
  have hleft : cuffAngle a c hab (a i) ∈ range (cuffAngle a c hab ∘ u) := by
    have hmem : a i ∈ range u := by rw [hI]; exact ⟨le_rfl, (hab i).le⟩
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, congrArg (cuffAngle a c hab) ht⟩
  have hright : cuffAngle a c hab (c i) ∈ range (cuffAngle a c hab ∘ u) := by
    have hmem : c i ∈ range u := by rw [hI]; exact ⟨(hab i).le, le_rfl⟩
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, congrArg (cuffAngle a c hab) ht⟩
  refine Subset.antisymm ?_ ((isPreconnected_range hcon).ordConnected.out hleft hright)
  rintro _ ⟨t, rfl⟩
  exact ⟨cuffAngle_monotone a c hab (hsub t).1, cuffAngle_monotone a c hab (hsub t).2⟩

end Bolza.G4AnnulusCuffSlotCompression
