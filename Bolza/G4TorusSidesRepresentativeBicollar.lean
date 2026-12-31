/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCollarSide
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
import Bolza.G4TorusSidesLiftedBicollar
import Bolza.G4TorusSidesBicollarDescent
import Bolza.G4AmbientBridgeNativeTrace
import Bolza.G4AmbientBridgeBoundary

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesRepresentativeBicollar

open Set Topology Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesics ClosedGeodesicsHomotopy
open Straightening.SimpleGeodesics (simpleGeodesic_class)
open BersDraft.CutTopologyCuffCylinder (Radial)
open Bolza.G4TorusSidesCollarSide
open Bolza.G4AmbientBridgeCylinder

/-- A simple representative of the cuff class has an ambient
bicollar even when it touches or crosses the geodesic. -/
theorem exists_representative_bicollar {X : Surface} (ξ : SimpleGeodesic X)
    {x : X.carrier} (q : Path x x)
    (hq : InjOn q {t : unitInterval | (t : ℝ) < 1})
    (hh : FreeHomotopic X q ξ.path) :
    ∃ F : Radial × UnitAddCircle → X.carrier,
      IsOpenEmbedding F ∧ collarCore F = range q := by
  obtain ⟨g, hg, _, hξ, _⟩ := simpleGeodesic_class X ξ
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  obtain ⟨_, _, Q, _, _, hp, hQi, hQe, _⟩ :=
    G4AmbientBridgeNativeTrace.exists_native_loop a q
      (represents_of_freeHomotopic X g ξ.path q hξ hh.symm) hq
  obtain ⟨C, hC, hcore⟩ := G4TorusSidesLiftedBicollar.exists_lifted_bicollar Q hQi hQe
  have hi := G4AmbientBridgeBoundary.injective_on_lifted_trace Q q hp hq
  obtain ⟨F, hF, hFcore⟩ := G4TorusSidesBicollarDescent.exists_bicollar_of_local_projection
    (cylinderProjection_continuous a) (cylinderProjection_open a) C hC
    (hcore.symm ▸ hi) (fun y _ => cylinderProjection_locally_injective a y)
  refine ⟨F, hF, ?_⟩
  rw [hFcore, hcore, ← range_comp, hp]

end Bolza.G4TorusSidesRepresentativeBicollar
