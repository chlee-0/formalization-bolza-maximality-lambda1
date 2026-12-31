/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedAxes
public import Bolza.PaperSkeleton.MetricPants.LorentzLineMotion
import Bolza.PaperSkeleton.MetricPants.LorentzCuffLine

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWalls

open Set Model Geodesics ClosedGeodesics ClosedGeodesicsLoops
open TorusTwoHoledCutIndexedAxes
open Straightening.Carriers Straightening.Simplicity
open HyperbolicPolygons.Lines MetricPants.LorentzLineMotion MetricPants.LorentzCuffLine
open scoped UpperHalfPlane

private theorem exists_axis_line {X : Surface} {g : X.group} (a : AxisData X g) :
    ∃ L : GeodesicLine, L.carrier = carrier g := by
  let e := ThinPartUniformizingAction.nativeSL2 a.matrix
  obtain ⟨L, hL⟩ := lorentz_image_vertical e
  refine ⟨L, hL.trans ?_⟩
  rw [← axisCarrier_eq_carrier a]
  ext z
  rw [mem_axisCarrier_iff a]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change (e.symm (e w)).re = 0
    rw [e.symm_apply_apply]
    exact hw
  · intro hz
    exact ⟨e.symm z, hz, e.apply_symm_apply z⟩

/-- All walls of the tightened cuff are the deck translates of its actual
axis. Their union is its full preimage in the half-plane. -/
theorem exists_lifted_cuff_walls {X : Surface} (β : SimpleGeodesic X) :
    ∃ L : X.group → GeodesicLine,
      (⋃ k, (L k).carrier) = X.projection ⁻¹' range β.path := by
  obtain ⟨A⟩ := exists_cuffAxes (fun _ : Fin 1 => β)
  let i : Fin 1 := 0
  obtain ⟨L, hL⟩ := exists_axis_line (A.axis i)
  let W := fun k : X.group => transportLine (k : ℍ ≃ᵢ ℍ) L
  have hW (k : X.group) : (W k).carrier = carrier (k * A.element i * k⁻¹) := by
    change (transportLine (k : ℍ ≃ᵢ ℍ) L).carrier = _
    rw [transportLine_carrier, hL, carrier_conj]
  refine ⟨W, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    rw [hW] at hk
    have hk' : X.projection '' carrier (k * A.element i * k⁻¹) = range β.path :=
      projected_translate A i k
    change X.projection z ∈ range β.path
    rw [← hk']
    exact mem_image_of_mem _ hk
  · intro hz
    change X.projection z ∈ range β.path at hz
    have hp : X.projection '' carrier (A.element i) = range β.path := projected_carrier A i
    rw [← hp] at hz
    obtain ⟨w, hw, he⟩ := hz
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X w z).mp he
    apply mem_iUnion.mpr
    refine ⟨k, ?_⟩
    rw [hW, carrier_conj]
    exact ⟨w, hw, hk⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWalls
