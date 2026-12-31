/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCuffsChart
public import Bolza.PaperSkeleton.MetricPants.CompressedJordanWalks

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsRange

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.CutCollarLift
open MetricPants.CollarCompressionMap MetricPants.CompactCollarCore
open MetricPants.PlanarCoreCompression MetricPants.PlanarCuffsChart MetricPants.CompressedJordanWalks
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

theorem range_cutToComplex
    (T : ∀ c : Adjacent A b, InwardLift hz c) (R : Width)
    (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion) :
    range (cutToComplex T R hR e) = core A b e (halfWidth R) := by
  change range (fun p => complexCoordinate (planarCompression T R hR e p).val) = _
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, (planarCompression T R hR e p).property, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp⟩ := (planarCompression T R hR e).surjective ⟨x, hx⟩
    exact ⟨p, congrArg (fun v : planarCore A b e (halfWidth R) => complexCoordinate v.val) hp⟩

theorem isClosed_chart_core
    (T : ∀ c : Adjacent A b, InwardLift hz c) (R : Width)
    (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion) :
    IsClosed (core A b e (halfWidth R)) := by
  rw [← range_cutToComplex T R hR e, ← image_univ]
  exact ((cut_compact T R hR).image (cutChart_embedding T R hR e).continuous).isClosed

end Bolza.PaperSkeleton.MetricPants.ActualChamberLiftsRange
