/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeAvoidance
public import Bolza.G4AmbientBridgeLift
import all Bolza.G4AmbientBridgeAvoidance

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgeCoreGap

open Set Topology Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesics ClosedGeodesicsAxis ClosedGeodesicsLoops
open Straightening.AxisTranslations (Primitive)
open Straightening.SimpleGeodesics (simpleGeodesic_axis_injective)
open Bolza.G4AmbientBridgeCylinder
open Bolza.G4AmbientBridgeAvoidance (interior_misses_trace range_projection)
open scoped UpperHalfPlane

/-- The core uses its axis parameter, with a full period and the same
geodesic trace on the surface. -/
theorem interior_misses_core {X : Surface} {g : X.group} (a : AxisData X g)
    (hg : Primitive g) (ξ : SimpleGeodesic X) (hξ : Represents X g ξ.path)
    (hlen : ξ.length = translationLength X g)
    {K B : Set Cylinder} (hK : IsCompact K)
    (hfront : frontier K = ({0} ×ˢ (univ : Set UnitAddCircle)) ∪ B)
    (hdis : Disjoint (range ξ.path) (cylinderProjection a '' B)) :
    Disjoint (cylinderProjection a '' interior K) (range ξ.path) := by
  let G : C(ℝ, ℍ) := ⟨axisLift a, by
    rw [show axisLift a = (fun t => MetricPants.FermiStrips.chart a (0, t)) from
      funext fun t => (MetricPants.FermiStrips.chart_axis a t).symm]
    exact (MetricPants.FermiStrips.chart a).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let x := X.projection (G 0)
  let p : Path x x :=
    ⟨⟨fun t => X.projection (G (t : ℝ)),
      (projection_continuous X).comp (G.continuous.comp continuous_subtypeVal)⟩, rfl,
      by
        change X.projection (axisLift a 1) = X.projection (axisLift a 0)
        have hstep : axisLift a 1 = (g : ℍ ≃ᵢ ℍ) (axisLift a 0) := by
          simpa only [zero_add] using axisLift_add_one a 0
        rw [hstep, projection_invariant]⟩
  have hps : InjOn p {t : unitInterval | (t : ℝ) < 1} := by
    intro s hs t ht he
    exact Subtype.ext (simpleGeodesic_axis_injective ξ a hξ hlen ⟨s.property.1, hs⟩ ⟨t.property.1, ht⟩ he)
  have hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t) := axisLift_add_one a
  have hcore : range (cylinderPoint a ∘ G) = {0} ×ˢ (univ : Set UnitAddCircle) := by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      change cylinderPoint a (axisLift a t) ∈ _
      rw [cylinderPoint_axis]
      exact ⟨rfl, mem_univ _⟩
    · rintro ⟨r, θ⟩ hr
      have hr₀ : r = 0 := hr.1
      subst r
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      exact ⟨t, cylinderPoint_axis a t⟩
  have hr : range p = range ξ.path := by
    rw [← range_projection p G (fun _ => rfl) hG, ← Bolza.G4AmbientBridgeLift.projected_core ξ a hξ hlen,
      ← hcore, ← range_comp]
    exact congrArg range (funext fun t : ℝ => (cylinderProjection_point a (G t)).symm)
  rw [← hr] at hdis ⊢
  exact interior_misses_trace a hg p hps G (fun _ => rfl) hG hK (by rwa [hcore]) hdis

end Bolza.G4AmbientBridgeCoreGap
