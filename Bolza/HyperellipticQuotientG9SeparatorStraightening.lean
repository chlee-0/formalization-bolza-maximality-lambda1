/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Geodesics
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffAxis
import Bolza.PaperSkeleton.Straightening.CrosscutBridge
import Bolza.PaperSkeleton.Straightening.SimpleGeodesics
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSurgeryCrossing
import Bolza.PaperSkeleton.Straightening.Disjointness
import Bolza.PaperSkeleton.Straightening.AnnulusPrimitivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorStraightening

open Set Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesics ClosedGeodesicsHomotopy ClosedGeodesicsLoops
open BersDraft HyperellipticQuotientCuffAxis
open HyperellipticQuotientSurgeryCrossing
open Straightening.AnnulusPrimitivity Straightening.Carriers Straightening.CrosscutBridge
open Straightening.Disjointness Straightening.SimpleGeodesics Straightening.Simplicity
open scoped UpperHalfPlane

variable {X : GenusTwo}

theorem straighten_boundary {x : X.val.carrier} (p : Path x x)
    (he : ¬ p.Homotopic (Path.refl x)) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) :
    ∃ ξ : SimpleGeodesic X.val, FreeHomotopic X.val p ξ.path := by
  obtain ⟨g, hg, hcross⟩ := exists_represents_no_crossing X.val p he hp
  have hprim := primitive_of_embedded p he hp hg
  obtain ⟨ξ, hξ, _⟩ := exists_simpleGeodesic_of_primitive_non_crossing X.val g hprim hcross
  exact ⟨ξ, freeHomotopic_of_represents X.val g hprim.1 p ξ.path hg hξ⟩

/-- A representative of the separator class disjoint from the given
geodesic prevents crossing. Distinct traces rule out coincident axes. -/
theorem disjoint_of_avoiding_representative (ξ c : SimpleGeodesic X.val)
    {x : X.val.carrier} (p : Path x x)
    (hp : FreeHomotopic X.val ξ.path p) (hd : Disjoint (range p) (range c.path))
    (hne : range ξ.path ≠ range c.path) : Disjoint (range ξ.path) (range c.path) := by
  obtain ⟨g, hg, _, hξ, hξlen⟩ := simpleGeodesic_class X.val ξ
  obtain ⟨k, hk, _, hc, hclen⟩ := simpleGeodesic_class X.val c
  obtain ⟨a⟩ := axisData_nonempty X.val g hg.1
  obtain ⟨b⟩ := axisData_nonempty X.val k hk.1
  have haxisξ := (range_periodic_cuff ξ).symm.trans
    (simpleGeodesic_range_eq_projected_carrier ξ a hξ hξlen)
  have haxisc := (range_periodic_cuff c).symm.trans
    (simpleGeodesic_range_eq_projected_carrier c b hc hclen)
  have hrep := represents_of_freeHomotopic X.val g ξ.path p hξ hp
  have hp' : Disjoint (range p) (X.val.projection '' carrier k) := haxisc ▸ hd
  rw [haxisξ, haxisc]
  refine (projected_carriers_disjoint_iff hg.1 hk.1).mpr
    ⟨?_, no_crossing_of_disjoint_period p hrep hp'⟩
  intro j hj
  apply hne
  rw [haxisξ, haxisc, ← hj, Set.image_image]
  exact congrArg (fun f : ℍ → X.val.carrier => f '' carrier k)
    (funext (projection_invariant X.val j))

end Bolza.HyperellipticQuotientG9SeparatorStraightening
