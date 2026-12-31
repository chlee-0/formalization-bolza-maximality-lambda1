/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.HalfDiskSewing
import Bolza.ThetaFamily.Dumbbell.FoldedWindowForward
import Bolza.ThetaFamily.Dumbbell.FoldedWindowBackward
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.FoldedWindows

open scoped UpperHalfPlane MatrixGroups
open Set Metric _root_.Topology
open HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.CuffCircle ThetaFamily.DoubleAtlasMarkedHalf ThetaFamily.DoubleAtlasSewingChart
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.EndAxes ThetaFamily.Dumbbell.Quotient
open ThetaFamily.Dumbbell.WindowTraces ThetaFamily.Dumbbell.WindowQuotient
open ThetaFamily.Dumbbell.HalfDiskSewing
open ThetaFamily.Dumbbell.FoldedWindowForward ThetaFamily.Dumbbell.FoldedWindowBackward

variable {l : Lengths} {t : Triple} {i : Fin 3} {s r : ℝ}
variable {A₀ : EndAxis l i false} {A₁ : EndAxis l i true}

/-- The coordinate motion matches precisely the seam fibres in the two windows. -/
theorem folded_window_chart
    (D₀ : EndHalf l t i false A₀ s r) (D₁ : EndHalf l t i true A₁ s r)
    (hd : Disjoint (window l t i false s r) (window l t i true s r))
    (E : ℍ ≃ᵢ ℍ) (hm : ∀ u : ℝ, E (A₁.G u) = A₀.G (t i - u))
    (hscore : ∀ z : ℍ, form (coord (E z)) (EndLine l i false).outward =
      -form (coord z) (EndLine l i true).outward) :
    ∃ f : sewnWindow l t i s r → ℍ, IsOpenEmbedding f ∧
      (∀ x, f (pantsWindowIncl false x) = (D₀.chart x).val) ∧
      (∀ x, f (pantsWindowIncl true x) = E (D₁.chart x).val) := by
  let L := EndLine l i false
  let V := ball (A₀.G s) r
  have hc : E (A₁.G (endTime t i true s)) = A₀.G s := by
    rw [hm]
    congr 1
    change t i - (t i - s) = s
    ring
  let T : ↥(ball (A₁.G (endTime t i true s)) r ∩ (EndLine l i true).halfPlane) ≃ₜ
      ↥(V ∩ opposite L) :=
    E.toHomeomorph.subtype (fun z => by
      change (dist z (A₁.G (endTime t i true s)) < r ∧
          form (coord z) (EndLine l i true).outward ≤ 0) ↔
        (dist (E z) (A₀.G s) < r ∧ 0 ≤ form (coord (E z)) L.outward)
      rw [← hc, E.dist_eq, hscore, neg_nonneg])
  exact sew_half_disks D₀ D₁ hd L isOpen_ball D₀.chart.toHomeomorph
    (D₁.chart.toHomeomorph.trans T) (fun x y =>
      ⟨folded_forward D₀ D₁ hd E hm x y, folded_backward D₀ D₁ E hm hscore x y⟩)

end Bolza.ThetaFamily.Dumbbell.FoldedWindows
