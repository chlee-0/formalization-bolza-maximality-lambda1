/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCuffsChart
public import Bolza.PaperSkeleton.MetricPants.PlanarEnds
public import TauCeti.Topology.JordanCurve.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCuffsLabels

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.ActualEnds MetricPants.EndComparison
open MetricPants.CutCollarLift MetricPants.PlanarCuffsChart MetricPants.PlanarEnds
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

/-- The signed cuffs match the reference planar ends through the supplied
open-pants chart in both cofinal directions. Index zero is the outer end. -/
theorem exists_endEquiv (A : Collars D) (b : Bool) (e : D.side b ≃ₜ interior pantsRegion) :
    ∃ f : Adjacent A b ≃ Fin 3, ∀ q,
      Matches (actualEnds A b) (pullback planarEnds e) q (f q) ∧
      Matches (pullback planarEnds e) (actualEnds A b) (f q) q :=
  ends_equiv (actualEnds A b) (pullback planarEnds e)

theorem isJordanCurve_range_cuffParam (T : ∀ q : Adjacent A b, InwardLift hz q)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion) (q : Adjacent A b) :
    TauCeti.IsJordanCurve (range (cuffParam T R hR e q)) := by
  obtain ⟨hc, hi⟩ := cuffParam_continuous_injective T R hR e q
  exact (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).isJordanCurve_range hc hi

end Bolza.PaperSkeleton.MetricPants.PlanarCuffsLabels
