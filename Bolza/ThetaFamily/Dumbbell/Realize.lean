/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.Dumbbell.RealizeCoverage
import Bolza.PaperSkeleton.MetricPants.SeamComplementCover
import Bolza.ThetaFamily.Dumbbell.RealizeTwist
import Bolza.ThetaFamily.Dumbbell.RealizeQuotient
import Bolza.ThetaFamily.Dumbbell.RealizeCharts
import Bolza.ThetaFamily.Dumbbell.NativeArea

noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.Realize

open PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.MetricPants.ActualCollars
open PaperSkeleton.MetricPants.ActualCutInputs
open PaperSkeleton.MetricPants.SeamComplementCover
open HyperbolicPants.Gluing
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient
open ThetaFamily.Dumbbell.RealizeCoverage ThetaFamily.Dumbbell.RealizeTwist
open ThetaFamily.Dumbbell.RealizeQuotient ThetaFamily.Dumbbell.RealizeCharts
open ThetaFamily.Dumbbell.NativeArea

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

/-- The topological descent from the signed cuts, with the twist calculated
from the cuff offsets. The hypotheses name the remaining boundary equations. -/
theorem sewn_homeomorph_of_boundary_data (A : Collars D) (B : Bool ≃ Bool)
    (I : ∀ b, CutInputs D (B b))
    (F : ∀ b, Pants (hexagon l b) ≃ₜ BaseCut D (B b) (I b).z)
    (cuff : ∀ i, AddCircle (l.val i) → X.val.carrier)
    (hcuff : ∀ i, Function.Injective (cuff i))
    (a : Fin 3 → Bool → ℝ) (ha : EndArclength (projectPants B I F) cuff a)
    (hcollision : ∀ x y, projectPants B I F x = projectPants B I F y → x = y ∨
      ∃ (i : Fin 3) (e : Bool) (s u : AddCircle (l.val i)),
        x = endPoint l 0 i e s ∧ y = endPoint l 0 i (!e) u) :
    ∃ E : Dumbbell l (fun i => a i true - a i false) ≃ₜ X.val.carrier,
      ∀ x, E (proj l (fun i => a i true - a i false) x) = projectPants B I F x :=
  exists_homeomorph_of_fibers _ (projectPants_continuous B I F)
    (projectPants_surjective A B I F) (fiber_eq_of_endArclength _ cuff hcuff a ha hcollision)

/-- Once the descended map has native chart formulas also at the sewn cuffs,
the supplied surface is isometric to the actual dumbbell family. -/
theorem isometric_of_sewn_charts (t : Triple) (E : Dumbbell l t ≃ₜ X.val.carrier)
    (hE : ProjectionChartIsometric X.val E.symm) :
    Isometric X.val (dumbbellFamily l t).val :=
  isometric_of_projection_charts X.val l t E.symm hE

end Bolza.ThetaFamily.Dumbbell.Realize
