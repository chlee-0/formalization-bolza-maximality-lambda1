/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeTransfer
import Bolza.G4AmbientBridgeNativeTrace
import Bolza.G4AmbientBridgeCylinderAnnulus
import Bolza.G4AmbientBridgeCoreGap
import all Bolza.G4AmbientBridgeTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgeMinimum

open Set Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesics ClosedGeodesicsHomotopy
open Straightening.SimpleGeodesics (simpleGeodesic_class)
open Bolza.G4AmbientBridgeCylinder
open Bolza.G4AmbientBridgeTransfer (projected_loop_range marked_bridge_of_cylinder)
open Bolza.G4TorusSidesAnnulusBank (level)

/-- The actual disjoint simple representative and its geodesic tightening
bound a marked annulus in the original surface. -/
theorem marked_bridge_of_disjoint_minimum {X : Surface} (ξ : SimpleGeodesic X)
    {x : X.carrier} (q : Path x x) (hq : InjOn q {t : unitInterval | (t : ℝ) < 1})
    (hh : FreeHomotopic X q ξ.path) (hd : Disjoint (range q) (range ξ.path)) :
    ∃ (A : Set X.carrier) (E : unitInterval × UnitAddCircle ≃ₜ A),
      level E 0 = range q ∧ level E 1 = range ξ.path := by
  obtain ⟨g, hg, _, hξ, hl⟩ := simpleGeodesic_class X ξ
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  obtain ⟨G, z, Q, hpr, hG, hp, hQi, hQe, hQr⟩ :=
    G4AmbientBridgeNativeTrace.exists_native_loop a q
      (represents_of_freeHomotopic X g ξ.path q hξ hh.symm) hq
  let T : Set Cylinder := {0} ×ˢ univ
  have hc : cylinderProjection a '' T = range ξ.path :=
    G4AmbientBridgeLift.projected_core ξ a hξ hl
  have hr : cylinderProjection a '' range Q = range q := projected_loop_range Q q hp
  have hQT : Disjoint (range Q) T := by
    apply disjoint_left.mpr
    intro u hu ht
    have hu' : cylinderProjection a u ∈ range q := hr ▸ mem_image_of_mem _ hu
    have ht' : cylinderProjection a u ∈ range ξ.path := hc ▸ mem_image_of_mem _ ht
    exact disjoint_left.mp hd hu' ht'
  obtain ⟨K, C, hK, h₀, h₁, hfront⟩ := G4AmbientBridgeCylinderAnnulus.exists_marked_cylinder_annulus Q hQi hQe hQT
  have hqdis : Disjoint (range q) (cylinderProjection a '' T) := by
    rw [hc]
    exact hd
  have hξdis : Disjoint (range ξ.path) (cylinderProjection a '' range Q) := by
    rw [hr]
    exact hd.symm
  have hqgap := G4AmbientBridgeAvoidance.interior_misses_trace a hg q hq G hpr hG hK
    (show frontier K = range (cylinderPoint a ∘ G) ∪ T by rw [hQr]; exact hfront) hqdis
  have hξgap := G4AmbientBridgeCoreGap.interior_misses_core a hg ξ hξ hl hK
    (hfront.trans (union_comm (range Q) T)) hξdis
  have hlevels : frontier K = level C 0 ∪ level C 1 := by
    rw [h₀, h₁]
    exact hfront
  obtain ⟨E, hE₀, hE₁⟩ := marked_bridge_of_cylinder a ξ hξ hl q hq hd Q hp C h₀ h₁
    hlevels (disjoint_union_right.mpr ⟨hqgap, hξgap⟩)
  exact ⟨_, E, hE₀, hE₁⟩

end Bolza.G4AmbientBridgeMinimum
