/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeCylinder
public import Bolza.PaperSkeleton.Straightening.SimpleGeodesics
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization
import all Bolza.PaperSkeleton.BolzaFN.Essential
import Mathlib.Topology.Covering.AddCircle

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgeLift

open Set Topology Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesics ClosedGeodesicsAxis
open ClosedGeodesicsHomotopy Straightening.Carriers Straightening.SimpleGeodesics
open Straightening.AxisTranslations (Primitive)
open BersDraft.FiniteTraces.Realization (path_range_eq_periodic_range)
open MetricPants.FermiStrips (chart chart_add_int)
open Bolza.G4AmbientBridgeCylinder
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

/-- On the core of the cyclic cylinder the original cuff trace is unchanged. -/
theorem projected_core (c : SimpleGeodesic X) (a : AxisData X g)
    (hc : Represents X g c.path) (hlen : c.length = translationLength X g) :
    cylinderProjection a '' ({0} ×ˢ (univ : Set UnitAddCircle)) = range c.path := by
  rw [path_range_eq_periodic_range, simpleGeodesic_range_eq_projected_carrier c a hc hlen]
  rw [← axisCarrier_eq_carrier a, axisCarrier]
  apply Subset.antisymm
  · rintro _ ⟨⟨r, θ⟩, hm, rfl⟩
    have hr : r = 0 := hm.1
    subst r
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    refine ⟨axisLift a t, mem_range_self t, ?_⟩
    rw [← cylinderPoint_axis a t, cylinderProjection_point]
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨cylinderPoint a (axisLift a t), by
      rw [cylinderPoint_axis a t]
      exact ⟨rfl, mem_univ _⟩, cylinderProjection_point a _⟩

private theorem angular_lift_winds_once (a : AxisData X g) (G : C(unitInterval, ℍ))
    (hG : G 1 = (g : ℍ ≃ᵢ ℍ) (G 0)) :
    ((chart a).symm (G 1)).2 = ((chart a).symm (G 0)).2 + 1 := by
  let p := (chart a).symm (G 0)
  have hp : G 0 = chart a (p.1, p.2) := ((chart a).apply_symm_apply (G 0)).symm
  have he := chart_add_int a p.1 p.2 1
  rw [Int.cast_one, zpow_one] at he
  have hG' : G 1 = chart a (p.1, p.2 + 1) :=
    hG.trans ((congrArg (g : ℍ ≃ᵢ ℍ) hp).trans he.symm)
  change ((chart a).symm (G 1)).2 = p.2 + 1
  rw [hG', (chart a).symm_apply_apply]

private theorem essential_cylinder_path (a : AxisData X g) (G : C(unitInterval, ℍ))
    (hG : G 1 = (g : ℍ ≃ᵢ ℍ) (G 0)) {z : Cylinder} (P : Path z z)
    (hP : ∀ t, P t = cylinderPoint a (G t)) : ¬ P.Homotopic (Path.refl z) := by
  intro hn
  let s : C(unitInterval, ℝ) :=
    ⟨fun t => ((chart a).symm (G t)).2, continuous_snd.comp ((chart a).symm.continuous.comp G.continuous)⟩
  let A : Path z.2 z.2 := P.map continuous_snd
  have hA : A.Homotopic (Path.refl z.2) := hn.map ⟨Prod.snd, continuous_snd⟩
  have hs : ((↑) : ℝ → UnitAddCircle) ∘ s = A := by
    funext t
    exact (congrArg Prod.snd (hP t)).symm
  have he := Bolza.PaperSkeleton.BolzaFN.closes_of_null
    (AddCircle.isCoveringMap_coe (1 : ℝ)) A s hs hA
  have hw := angular_lift_winds_once a G hG
  change ((chart a).symm (G 1)).2 = ((chart a).symm (G 0)).2 at he
  rw [he] at hw
  exact one_ne_zero (α := ℝ) (add_left_cancel (hw.symm.trans (add_zero _).symm))

/-- The actual disjoint representative lifts to an embedded essential
loop in the period-one cylinder of the geodesic. Its class winds once,
and its projected trace is exactly the original moving trace. -/
theorem exists_cylinder_bridge_lift (ξ : SimpleGeodesic X) {x : X.carrier} (q : Path x x)
    (hq : InjOn q {t : unitInterval | (t : ℝ) < 1})
    (hh : FreeHomotopic X q ξ.path) (hd : Disjoint (range q) (range ξ.path)) :
    ∃ (g : X.group) (a : AxisData X g) (z : Cylinder) (Q : Path z z),
      Primitive g ∧ Represents X g ξ.path ∧ ξ.length = translationLength X g ∧
      cylinderProjection a ∘ Q = q ∧
      InjOn Q {t : unitInterval | (t : ℝ) < 1} ∧ ¬ Q.Homotopic (Path.refl z) ∧
      Disjoint (range Q) ({0} ×ˢ (univ : Set UnitAddCircle)) := by
  obtain ⟨g, hg, _, hξ, hl⟩ := simpleGeodesic_class X ξ
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  obtain ⟨G, hpr, hend⟩ := represents_of_freeHomotopic X g ξ.path q hξ hh.symm
  let z := cylinderPoint a (G 0)
  let Q : Path z z := {
    toFun := fun t => cylinderPoint a (G t)
    continuous_toFun := (cylinderPoint_openQuotient a).continuous.comp G.continuous
    source' := rfl
    target' := ((cylinderPoint_fibres a (G 0) (G 1)).mpr
      ⟨1, by simpa only [zpow_one] using hend⟩).symm }
  have hQ : ∀ t, Q t = cylinderPoint a (G t) := fun _ => rfl
  have hp : cylinderProjection a ∘ Q = q := by
    funext t
    exact (cylinderProjection_point a (G t)).trans (congrFun hpr t)
  refine ⟨g, a, z, Q, hg, hξ, hl, hp, ?_,
    essential_cylinder_path a G hend Q hQ, ?_⟩
  · intro s hs t ht he
    exact hq hs ht ((congrFun hp s).symm.trans
      ((congrArg (cylinderProjection a) he).trans (congrFun hp t)))
  · apply disjoint_left.mpr
    rintro u ⟨t, rfl⟩ hu
    have hq' : cylinderProjection a (Q t) ∈ range q := ⟨t, (congrFun hp t).symm⟩
    have hξ' : cylinderProjection a (Q t) ∈ range ξ.path := by
      rw [← projected_core ξ a hξ hl]
      exact mem_image_of_mem _ hu
    exact disjoint_left.mp hd hq' hξ'

end Bolza.G4AmbientBridgeLift
