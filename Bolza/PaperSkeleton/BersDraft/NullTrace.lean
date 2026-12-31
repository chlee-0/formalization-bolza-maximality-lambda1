/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Theta
import Bolza.PaperSkeleton.MetricPants.FermiStrips
import Bolza.ThinBalancedCut.SurfaceArea.NullTrace

public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.NullTrace

open Set Model Geodesics Theta ClosedGeodesics ClosedGeodesicsAxis
open Straightening.Carriers Straightening.Simplicity Straightening.SimpleGeodesics
open MetricPants.FermiStrips (chart_axis)
open Bolza.ThinBalancedCut.SurfaceArea (normalMap)
open Bolza.ThinBalancedCut.SurfaceArea.NullTrace (normalMap_zero_radius_null)

private theorem path_range {X : Surface} (c : SimpleGeodesic X) :
    range c.path = range c.periodicExtension := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨(t : ℝ), c.agrees t⟩
  · rw [periodic_range_eq_image_Ico _ c.periodic 0]
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t < 1 := by simpa only [zero_add] using ht.2
    exact ⟨⟨t, ht.1, ht'.le⟩, (c.agrees _).symm⟩

private theorem projected_carrier_eq_normal_image {X : Surface} {g : X.group}
    (a : AxisData X g) :
    X.projection '' carrier g =
      normalMap X (translationLength X g) a.matrix '' ({0} ×ˢ (univ : Set ℝ)) := by
  rw [← axisCarrier_eq_carrier a]
  change X.projection '' range (axisLift a) = _
  have haxis (t : ℝ) :
      normalMap X (translationLength X g) a.matrix (0, t) = X.projection (axisLift a t) :=
    congrArg X.projection (chart_axis a t)
  ext x
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨(0, t), ⟨mem_singleton _, mem_univ _⟩, haxis t⟩
  · rintro ⟨⟨r, t⟩, hr, rfl⟩
    have hr' : r = 0 := mem_singleton_iff.mp hr.1
    subst r
    exact ⟨axisLift a t, mem_range_self t, (haxis t).symm⟩

/-- Every simple closed geodesic on the supplied surface has zero native area. -/
theorem simpleGeodesic_trace_null {X : Surface} (c : SimpleGeodesic X) :
    Model.volume X (range c.path) = 0 := by
  obtain ⟨g, hg, _, hc, hlen⟩ := simpleGeodesic_class X c
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  rw [path_range c, simpleGeodesic_range_eq_projected_carrier c a hc hlen,
    projected_carrier_eq_normal_image a]
  exact normalMap_zero_radius_null X (translationLength X g) a.matrix a.positive

/-- Native area vanishes on each cuff of any supplied pants decomposition. -/
theorem nullTrace_of_simple {X : GenusTwo} {l : Lengths} (D : PantsDecomposition X l) :
    ∀ i : Fin 3, Model.volume X.val (range (D.curves i).path) = 0 :=
  fun i => simpleGeodesic_trace_null (D.curves i)

end Bolza.PaperSkeleton.BersDraft.NullTrace
