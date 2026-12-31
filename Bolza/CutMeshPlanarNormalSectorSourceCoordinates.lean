/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalAttachmentDiskCoordinates
public import Bolza.CutMeshPlanarNormalRadialSectorPatch
import all Bolza.CutMeshPlanarNormalRadialSectorPatch

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSectorSourceCoordinates

open Set Topology
open ThinPartFermi (Plane)
open CutMeshPlanarNormalRadialSectorPatch

/-- The radius is the first coordinate. In a filled chamber the
angular coordinate is scaled by the radius so the inner edge is a vertex. -/
def sectorSourceBody : Bool → Set Plane
  | false => {x | 0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ 1}
  | true => unitInterval ×ˢ unitInterval

abbrev SectorSource (capped : Bool) := ↥(sectorSourceBody capped)

/-- Use the same outer angle parameter for the filled and capped source sectors. -/
def sectorParameter : (capped : Bool) → unitInterval → unitInterval → SectorSource capped
  | false, t, u => triangleParameter t u
  | true, t, u => ⟨(t.val, u.val), t.property, u.property⟩

theorem sectorParameter_continuous (capped : Bool) :
    Continuous (fun v : unitInterval × unitInterval => sectorParameter capped v.1 v.2) := by
  have hrad : Continuous (fun v : unitInterval × unitInterval => v.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hang : Continuous (fun v : unitInterval × unitInterval => v.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  cases capped
  · exact (hrad.prodMk (hrad.mul hang)).subtype_mk _
  · exact (hrad.prodMk hang).subtype_mk _

theorem sectorParameter_surjective (capped : Bool) :
    Function.Surjective (fun v : unitInterval × unitInterval => sectorParameter capped v.1 v.2) := by
  cases capped
  · exact triangleParameter_surjective
  · intro v
    exact ⟨(⟨v.val.1, v.property.1⟩, ⟨v.val.2, v.property.2⟩), Subtype.ext rfl⟩

theorem sectorParameter_fibre (capped : Bool) (t u s v : unitInterval) :
    sectorParameter capped t u = sectorParameter capped s v ↔
      t = s ∧ (u = v ∨ (capped = false ∧ t = 0)) := by
  cases capped
  · change triangleParameter t u = triangleParameter s v ↔
      t = s ∧ (u = v ∨ (false = false ∧ t = 0))
    rw [triangleParameter_fibre]
    have h₀ : t.val = 0 ↔ t = 0 := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [h₀, true_and, or_comm]
  · simp only [Bool.true_eq_false, false_and, or_false]
    constructor
    · intro h
      exact ⟨Subtype.ext (congrArg (fun x : SectorSource true => x.val.1) h),
        Subtype.ext (congrArg (fun x : SectorSource true => x.val.2) h)⟩
    · rintro ⟨rfl, rfl⟩
      rfl

def sectorOuter (capped : Bool) (u : unitInterval) : SectorSource capped := sectorParameter capped 1 u

theorem sectorOuter_val (capped : Bool) (u : unitInterval) :
    (sectorOuter capped u).val = (1, u.val) := by
  cases capped
  · change ((1 : ℝ), 1 * u.val) = (1, u.val)
    rw [one_mul]
  · rfl

theorem sectorOuter_continuous (capped : Bool) : Continuous (sectorOuter capped) :=
  (sectorParameter_continuous capped).comp (continuous_const.prodMk continuous_id)

theorem sectorOuter_injective (capped : Bool) : Function.Injective (sectorOuter capped) := by
  intro u v h
  have hv := congrArg (fun x : SectorSource capped => x.val) h
  rw [sectorOuter_val, sectorOuter_val] at hv
  exact Subtype.ext (congrArg Prod.snd hv)

end Bolza.CutMeshPlanarNormalSectorSourceCoordinates
