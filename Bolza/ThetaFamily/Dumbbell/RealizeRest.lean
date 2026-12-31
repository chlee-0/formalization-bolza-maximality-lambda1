/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.Dumbbell.Realize
import Bolza.ThetaFamily.Dumbbell.RealizeEndArclength
import Bolza.ThetaFamily.Dumbbell.RealizePieceLifts

noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeRest

open PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.BersDraft.Incidence (Mixed)
open PaperSkeleton.MetricPants.ActualCollars
open ThetaFamily.Dumbbell.NativeArea (dumbbellFamily)
open ThetaFamily.Dumbbell.Realize
open ThetaFamily.Dumbbell.RealizeBankLabels
open ThetaFamily.Dumbbell.RealizeCuffOrientation
open ThetaFamily.Dumbbell.RealizeEndArclength
open ThetaFamily.Dumbbell.RealizeMarkedCuts
open ThetaFamily.Dumbbell.RealizePieceLifts

theorem dumbbell_realize {X : GenusTwo} {l : Lengths}
    (D : PantsDecomposition X l) (A : Collars D) (hm : ∀ i, Mixed A i ↔ i = 0) :
    ∃ t : Triple, Isometric X.val (dumbbellFamily l t).val := by
  classical
  obtain ⟨B, I, r, P, hA, hl, hM⟩ := exists_markedCuts A hm
  let M (b : Bool) := Classical.choice (hM b (firstSheet (P b)))
  let F (b : Bool) := (M b).equiv
  have hcollision :=
    projectPants_collision I r A hA hl F (fun b j => marked_cuff_image (M b) j)
  obtain ⟨cuff, offsets, hcuff, ha⟩ := endArclength_of_markedCuts A hA hl M
  obtain ⟨E, hE⟩ := sewn_homeomorph_of_boundary_data A B I F cuff hcuff offsets ha hcollision
  exact ⟨_, isometric_of_sewn_charts _ E (projectionChartIsometric_of_markedCuts M E hE)⟩

end Bolza.ThetaFamily.Dumbbell.RealizeRest
