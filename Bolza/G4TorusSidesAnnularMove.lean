/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesRadial
public import Mathlib.Topology.Instances.AddCircle.Real
import Bolza.ThetaFamily.Dumbbell.DistortionClosedBandExtension
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

set_option autoImplicit false

namespace Bolza.G4TorusSidesAnnularMove

open Set Topology
open G4TorusSidesRadial
open ThetaFamily.Dumbbell.DistortionClosedBandExtension

variable {Y : Type*} [TopologicalSpace Y] {A : Set Y}

private theorem move_fixes_frontier (C : unitInterval × UnitAddCircle ≃ₜ A)
    (hfront : ∀ z : A, z.val ∈ frontier A → (C.symm z).1 = 0 ∨ (C.symm z).1 = 1)
    (R : unitInterval ≃ₜ unitInterval) (h₀ : R 0 = 0) (h₁ : R 1 = 1) :
    ∀ z : A, z.val ∈ frontier A →
      (C.symm.trans ((R.prodCongr (Homeomorph.refl UnitAddCircle)).trans C)) z = z := by
  intro z hz
  have hfix : (R.prodCongr (Homeomorph.refl UnitAddCircle)) (C.symm z) = C.symm z := by
    apply Prod.ext
    · change R (C.symm z).1 = (C.symm z).1
      rcases hfront z hz with h | h
      · rwa [h]
      · rwa [h]
    · rfl
  change C ((R.prodCongr (Homeomorph.refl UnitAddCircle)) (C.symm z)) = z
  rw [hfix, C.apply_symm_apply]

/-- The radial move extends by the identity and carries the full circle
at one level to the full circle at the other level. -/
theorem ambient_move_of_annular_levels (hA : IsClosed A) (C : unitInterval × UnitAddCircle ≃ₜ A)
    (hfront : ∀ z : A, z.val ∈ frontier A → (C.symm z).1 = 0 ∨ (C.symm z).1 = 1)
    (s t : unitInterval) (hs₀ : 0 < (s : ℝ)) (hs₁ : (s : ℝ) < 1)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    ∃ E : Y ≃ₜ Y, E '' range (fun θ : UnitAddCircle => (C (s, θ)).val) =
      range (fun θ : UnitAddCircle => (C (t, θ)).val) ∧ ∀ y ∉ A, E y = y := by
  obtain ⟨R, h₀, h₁, hst⟩ := exists_radial_move s t hs₀ hs₁ ht₀ ht₁
  let e := C.symm.trans ((R.prodCongr (Homeomorph.refl UnitAddCircle)).trans C)
  let hf := move_fixes_frontier C hfront R h₀ h₁
  let E := extendByIdentity hA e hf
  have he (θ : UnitAddCircle) : E (C (s, θ)).val = (C (t, θ)).val := by
    change extendByIdentity hA e hf (C (s, θ)).val = _
    rw [extendByIdentity_mem hA e hf (C (s, θ)).property]
    change (C ((R.prodCongr (Homeomorph.refl UnitAddCircle)) (C.symm (C (s, θ))))).val = _
    rw [C.symm_apply_apply]
    change (C (R s, θ)).val = _
    rw [hst]
  refine ⟨E, ?_, fun y hy => extendByIdentity_notMem hA e hf hy⟩
  ext y
  constructor
  · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
    exact ⟨θ, (he θ).symm⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨(C (s, θ)).val, mem_range_self θ, he θ⟩

end Bolza.G4TorusSidesAnnularMove
