/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesAnnulusBank

open Set Topology

variable {Y : Type*} [TopologicalSpace Y] {A B : Set Y}

/-- The full ambient trace at one radial coordinate. -/
def level (C : unitInterval × UnitAddCircle ≃ₜ A) (t : unitInterval) : Set Y :=
  range fun θ : UnitAddCircle => (C (t, θ)).val

theorem mem_level_iff (C : unitInterval × UnitAddCircle ≃ₜ A) (t : unitInterval) (z : A) :
    z.val ∈ level C t ↔ (C.symm z).1 = t := by
  constructor
  · rintro ⟨θ, hθ⟩
    rw [← show C (t, θ) = z from Subtype.ext hθ, C.symm_apply_apply]
  · intro hz
    have he : (t, (C.symm z).2) = C.symm z := Prod.ext hz.symm rfl
    exact ⟨(C.symm z).2, congrArg Subtype.val ((congrArg C he).trans (C.apply_symm_apply z))⟩

private def bankChart (C : unitInterval × UnitAddCircle ≃ₜ A) (t : unitInterval) :
    UnitAddCircle ≃ₜ level C t :=
  (IsEmbedding.subtypeVal.comp (C.isEmbedding.comp (isEmbedding_prodMkRight t))).toHomeomorph

/-- Equality of the two seam traces determines the angular change of
coordinates for joining the bands, by restriction of their charts. -/
theorem exists_matched_chart (C : unitInterval × UnitAddCircle ≃ₜ A)
    (D : unitInterval × UnitAddCircle ≃ₜ B) (hs : level C 1 = level D 0) :
    ∃ F : unitInterval × UnitAddCircle ≃ₜ B,
      (∀ θ : UnitAddCircle, (C (1, θ)).val = (F (0, θ)).val) ∧
      ∀ t : unitInterval, level F t = level D t := by
  let a := (bankChart C 1).trans ((Homeomorph.setCongr hs).trans (bankChart D 0).symm)
  let F := ((Homeomorph.refl unitInterval).prodCongr a).trans D
  refine ⟨F, ?_, ?_⟩
  · intro θ
    have h := (bankChart D 0).apply_symm_apply (Homeomorph.setCongr hs (bankChart C 1 θ))
    exact (congrArg Subtype.val h).symm
  · intro t
    change range (fun θ => (D (t, a θ)).val) = level D t
    exact a.surjective.range_comp (fun θ => (D (t, θ)).val)

end Bolza.G4TorusSidesAnnulusBank
