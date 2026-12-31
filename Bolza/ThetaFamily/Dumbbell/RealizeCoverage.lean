/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.HyperbolicPants.Topology
import Bolza.PaperSkeleton.BersDraft.Restore
import Bolza.PaperSkeleton.MetricPants.ActualCutInputs
import Bolza.PaperSkeleton.MetricPants.ActualSideClosureRange
import Bolza.PaperSkeleton.MetricPants.SeamComplementCover
import Bolza.ThetaFamily.Dumbbell.Cuffs

noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeCoverage

open Set Topology PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.BersDraft.Incidence (tag)
open PaperSkeleton.BersDraft.Restore (cuff_in_closure)
open PaperSkeleton.MetricPants.ActualCollars
open PaperSkeleton.MetricPants.ActualCutInputs
open PaperSkeleton.MetricPants.ActualSideClosureRange (forgetCut_range)
open PaperSkeleton.MetricPants.CutSideHomeomorph
open PaperSkeleton.MetricPants.LiftedSides (piece)
open PaperSkeleton.MetricPants.SeamComplementCover (BaseCut)
open HyperbolicPants.Gluing
open ThetaFamily.Dumbbell.Cuffs

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

/-- The two signed cut models cover the supplied surface after forgetting
the boundary-copy labels. The cuff traces are in the closures of their banks. -/
theorem exists_mem_side_closure (A : Collars D) (x : X.val.carrier) :
    ∃ b, x ∈ closure (D.side b) := by
  by_cases hx : x ∈ D.side false ∪ D.side true
  · rcases hx with h | h
    · exact ⟨false, subset_closure h⟩
    · exact ⟨true, subset_closure h⟩
  · rw [D.complement] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (not_not.mp hx)
    exact ⟨tag A (i, false), cuff_in_closure A i false hi⟩

/-- The map preceding the quotient is the original projection from each
chosen cut. It already reaches every point, including both loop cuffs. -/
def projectPants (B : Bool ≃ Bool) (I : ∀ b, CutInputs D (B b))
    (F : ∀ b, Pants (hexagon l b) ≃ₜ BaseCut D (B b) (I b).z) :
    Representatives l → X.val.carrier :=
  fun p => forgetCut X.val (piece X.val (D.side (B p.1)) (I p.1).z) (F p.1 p.2)

theorem projectPants_continuous (B : Bool ≃ Bool) (I : ∀ b, CutInputs D (B b))
    (F : ∀ b, Pants (hexagon l b) ≃ₜ BaseCut D (B b) (I b).z) :
    Continuous (projectPants B I F) := by
  apply continuous_sigma_iff.mpr
  intro b
  change Continuous (forgetCut X.val (piece X.val (D.side (B b)) (I b).z) ∘ F b)
  exact (forgetCut_continuous X.val (piece X.val (D.side (B b)) (I b).z)).comp
    (F b).continuous

theorem projectPants_surjective (A : Collars D) (B : Bool ≃ Bool)
    (I : ∀ b, CutInputs D (B b))
    (F : ∀ b, Pants (hexagon l b) ≃ₜ BaseCut D (B b) (I b).z) :
    Function.Surjective (projectPants B I F) := by
  intro x
  obtain ⟨b, hb⟩ := exists_mem_side_closure A x
  obtain ⟨c, rfl⟩ := B.surjective b
  letI cutCompact : CompactSpace (BaseCut D (B c) (I c).z) := (F c).compactSpace
  obtain ⟨p, hp⟩ := show x ∈ range (forgetCut X.val (piece X.val (D.side (B c)) (I c).z)) from
    (forgetCut_range (I c).hz).symm ▸ hb
  obtain ⟨q, rfl⟩ := (F c).surjective p
  exact ⟨⟨c, q⟩, hp⟩

end Bolza.ThetaFamily.Dumbbell.RealizeCoverage
