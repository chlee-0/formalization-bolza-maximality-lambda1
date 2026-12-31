/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCuffAngularLength
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusCuffOpenCompression

open Set Function

/-- An open parameter in an embedded closed interval lies strictly
between any common lower and upper bounds on the image. -/
theorem open_value_between {f : unitInterval → unitInterval}
    (hc : Continuous f) (hi : Injective f) {l r : unitInterval}
    (hb : ∀ t, l ≤ f t ∧ f t ≤ r) {t : unitInterval} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    f t ∈ Ioo l r := by
  have ht₀ : (0 : unitInterval) < t := lt_of_le_of_ne t.property.1 (Ne.symm h₀)
  have ht₁ : t < (1 : unitInterval) := lt_of_le_of_ne t.property.2 h₁
  rcases hc.strictMono_of_inj_boundedOrder' hi with h | h
  · exact ⟨(hb 0).1.trans_lt (h ht₀), (h ht₁).trans_le (hb 1).2⟩
  · exact ⟨(hb 1).1.trans_lt (h ht₁), (h ht₀).trans_le (hb 0).2⟩

open CutMeshPlanarNormalCuffAngularLength

variable {I : Type} [Fintype I] [Nonempty I]

/-- No other angle is identified with a point in an open cuff interval. -/
theorem cuffAngle_eq_of_interior (a d : I → unitInterval) (had : ∀ i, a i < d i)
    (i : I) {x y : unitInterval} (hx : x ∈ Ioo (a i) (d i))
    (he : cuffAngle a d had x = cuffAngle a d had y) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · rcases (cuffAngle_eq_iff a d had hxy).mp he i with h | h
    · exact (hx.2.not_ge h).elim
    · exact ((hx.1.trans hxy).not_ge h).elim
  · exact hxy
  · rcases (cuffAngle_eq_iff a d had hyx).mp he.symm i with h | h
    · exact ((hyx.trans hx.2).not_ge h).elim
    · exact (hx.1.not_ge h).elim

end Bolza.G4AnnulusCuffOpenCompression
