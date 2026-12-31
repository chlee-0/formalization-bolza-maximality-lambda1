/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PeakSchmutzBankTraceLift

set_option autoImplicit false

namespace Bolza.PeakSchmutzLiftedCuffContact

open Set Bolza.HyperbolicPolygons.Lines
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.PeakDuplicate.SeparatorWall (carrier_eq_of_subset)
open Bolza.PeakSchmutzBankTraceLift (stays_on_bank)
open scoped UpperHalfPlane

/-- Two complete lifted cuff lines with a common point have the same
carrier, since each parametrized lift stays on the common cuff bank. -/
theorem carrier_eq {X : GenusTwo} (c : SimpleGeodesic X.val) (L M : GeodesicLine)
    (hL : ∀ z ∈ L.carrier, X.val.projection z ∈ range c.path)
    (hM : ∀ z ∈ M.carrier, X.val.projection z ∈ range c.path)
    {p : ℍ} (hpL : p ∈ L.carrier) (hpM : p ∈ M.carrier) : L.carrier = M.carrier := by
  obtain ⟨G, hG, _, hRange, _⟩ := geodesicLine_parametrization L
  obtain ⟨t, ht⟩ : p ∈ range G := hRange.symm ▸ hpL
  have hproj (u : ℝ) : X.val.projection (G u) ∈ range c.path := hL _ (hRange ▸ mem_range_self u)
  have hAll := stays_on_bank c M hM G hG.continuous hproj (t₀ := t) (ht.symm ▸ hpM)
  refine carrier_eq_of_subset L M (fun z hz => ?_)
  obtain ⟨u, rfl⟩ : z ∈ range G := hRange.symm ▸ hz
  exact hAll u

end Bolza.PeakSchmutzLiftedCuffContact
