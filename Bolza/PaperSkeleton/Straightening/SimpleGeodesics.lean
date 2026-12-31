/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsLengths
public import Bolza.PaperSkeleton.Straightening.Simplicity
public import Bolza.PaperSkeleton.Straightening.GeodesicLift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.SimpleGeodesics

open Set Model ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsLengths Geodesics
open Carriers AxisTranslations Simplicity GeodesicLift
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

theorem simpleGeodesic_axis_injective (c : SimpleGeodesic X) (a : AxisData X g)
    (hc : Represents X g c.path) (hlen : c.length = translationLength X g) :
    InjOn (X.projection ∘ axisLift a) (Ico 0 1) := by
  obtain ⟨G, r, hG, _, hcover⟩ := simpleGeodesic_axis_lift c a hc hlen
  apply projected_axis_injOn_of_phase a r
  intro s hs t ht he
  obtain ⟨u, hu, hsu⟩ := hcover s hs
  obtain ⟨v, hv, htv⟩ := hcover t ht
  have hpu : c.path u = X.projection (axisLift a s) :=
    (congrFun hG u).symm.trans (congrArg X.projection hsu)
  have hpv : c.path v = X.projection (axisLift a t) :=
    (congrFun hG v).symm.trans (congrArg X.projection htv)
  have huv := c.simple hu hv (hpu.trans (he.trans hpv.symm))
  exact axisLift_injective a (hsu.symm.trans ((congrArg G huv).trans htv))

theorem simpleGeodesic_class (X : Surface) (c : SimpleGeodesic X) :
    ∃ g : X.group, Primitive g ∧ (∀ k : X.group, ¬ Crosses g (k * g * k⁻¹)) ∧
      Represents X g c.path ∧ c.length = translationLength X g := by
  obtain ⟨g, hg, hc, hlen⟩ := simpleGeodesic_length_eq_translation X c
  obtain ⟨a⟩ := axisData_nonempty X g hg
  have hinj := simpleGeodesic_axis_injective c a hc hlen
  exact ⟨g, primitive_of_axis_injective a hinj,
    no_crossing_conjugate_of_axis_injective a hinj, hc, hlen⟩

theorem simpleGeodesic_range_eq_projected_carrier (c : SimpleGeodesic X) (a : AxisData X g)
    (hc : Represents X g c.path) (hlen : c.length = translationLength X g) :
    range c.periodicExtension = X.projection '' carrier g := by
  obtain ⟨G, r, hG, haxis, hcover⟩ := simpleGeodesic_axis_lift c a hc hlen
  rw [← axisCarrier_eq_carrier a]
  refine Subset.antisymm ?_ ?_
  · rw [periodic_range_eq_image_Ico _ c.periodic 0]
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ≤ 1 := by simpa only [zero_add] using ht.2.le
    let u : unitInterval := ⟨t, ht.1, ht'⟩
    exact ⟨G u, haxis u, (congrFun hG u).trans (c.agrees u).symm⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    have ht : (X.projection ∘ axisLift a) t ∈ (X.projection ∘ axisLift a) '' Ico r (r + 1) := by
      rw [← periodic_range_eq_image_Ico _ (projected_axis_periodic a) r]
      exact mem_range_self t
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨u, _, hu⟩ := hcover s hs
    refine ⟨(u : ℝ), (c.agrees u).trans ?_⟩
    exact (congrFun hG u).symm.trans ((congrArg X.projection hu).trans hst)

end Bolza.PaperSkeleton.Straightening.SimpleGeodesics
