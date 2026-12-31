/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleCuffBanks
public import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import all Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffComponents

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleCorePlacement

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.BersDraft
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open PaperSkeleton.BersDraft.HyperellipticQuotientCuffComponents
open TorusSideHandleCuffBanks

/-- Each component of the cuff complement contains a signed bank anchor
of the supplied chart. The anchor belongs to the compact truncation. -/
theorem exists_truncated_bank_in_component {X : Surface} (ξ : SimpleGeodesic X)
    {T : Set X.carrier} (E : Radial × UnitAddCircle ≃ₜ T) (hT : IsOpen T)
    (hcenter : range (fun θ : UnitAddCircle => ambient E (CutTopologyCuffCylinder.center, θ)) = range ξ.path)
    {x : X.carrier} (hx : x ∈ (range ξ.path)ᶜ) :
    ∃ b : Bool, bankAnchor E b ∈ connectedComponentIn (range ξ.path)ᶜ x ∧
      bankAnchor E b ∈ (centralBand E)ᶜ := by
  letI surfaceLocallyConnected : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace ThinPartFermi.Plane X.carrier
  letI surfaceConnected : ConnectedSpace X.carrier :=
    (projection_surjective X).connectedSpace (projection_continuous X)
  have htraceT : range ξ.path ⊆ T := by
    rw [← hcenter]
    rintro _ ⟨θ, rfl⟩
    exact (E (CutTopologyCuffCylinder.center, θ)).property
  have hcover := covered_by_two_components (isCompact_range ξ.path.continuous).isClosed
    ⟨ξ.path 0, mem_range_self 0⟩ hT htraceT (tube_compl_subset E _ hcenter)
    (signedTube_connected E false) (signedTube_connected E true)
    (signedTube_subset_compl E _ hcenter false) (signedTube_subset_compl E _ hcenter true)
    (bankAnchor_mem_signedTube E false) (bankAnchor_mem_signedTube E true)
  have hmem := hx
  rw [hcover] at hmem
  obtain hfalse | htrue := hmem
  · refine ⟨false, ?_, bankAnchor_mem_truncation E false⟩
    rw [← connectedComponentIn_eq hfalse]
    exact mem_connectedComponentIn (signedTube_subset_compl E _ hcenter false (bankAnchor_mem_signedTube E false))
  · refine ⟨true, ?_, bankAnchor_mem_truncation E true⟩
    rw [← connectedComponentIn_eq htrue]
    exact mem_connectedComponentIn (signedTube_subset_compl E _ hcenter true (bankAnchor_mem_signedTube E true))

/-- Choose a compact piece contained in the actual component of the
specified point, using contact with a bank of the supplied collar. -/
theorem exists_piece_in_component {X : Surface} {ι : Type*} (ξ : SimpleGeodesic X)
    {T : Set X.carrier} (E : Radial × UnitAddCircle ≃ₜ T) (hT : IsOpen T)
    (hcenter : range (fun θ : UnitAddCircle => ambient E (CutTopologyCuffCylinder.center, θ)) = range ξ.path)
    (P : ι → Set X.carrier) (hcover : (⋃ k, P k) = (centralBand E)ᶜ)
    (hconn : ∀ k, IsConnected (P k)) {x : X.carrier} (hx : x ∈ (range ξ.path)ᶜ) :
    ∃ (k : ι) (b : Bool), bankAnchor E b ∈ P k ∧ P k ⊆ connectedComponentIn (range ξ.path)ᶜ x := by
  obtain ⟨b, hb, hbCore⟩ := exists_truncated_bank_in_component ξ E hT hcenter hx
  have hb' : bankAnchor E b ∈ ⋃ j, P j := hcover.symm ▸ hbCore
  obtain ⟨k, hk⟩ := mem_iUnion.mp hb'
  have hsub : P k ⊆ (centralBand E)ᶜ := hcover ▸ subset_iUnion P k
  refine ⟨k, b, hk, ?_⟩
  rw [connectedComponentIn_eq hb]
  exact (hconn k).isPreconnected.subset_connectedComponentIn hk
    (hsub.trans (truncation_subset_compl E _ hcenter))

end Bolza.TorusSideHandleCorePlacement
