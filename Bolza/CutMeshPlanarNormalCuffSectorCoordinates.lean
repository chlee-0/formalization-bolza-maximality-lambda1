/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSectorSourceCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCuffSectorCoordinates

open Set Topology
open ThinPartFermi (Plane)

/-- The closed sector after collapsing the flat intervals of its inner
angular map. The first coordinate is radius. Its width changes
linearly from the cap interval to the full attaching interval. -/
def cuffSectorBody (a b : unitInterval) : Set Plane :=
  {x | x.1 ∈ unitInterval ∧ (1 - x.1) * a.val ≤ x.2 ∧ x.2 ≤ x.1 + (1 - x.1) * b.val}

abbrev CuffSectorSource (g : unitInterval → unitInterval) := ↥(cuffSectorBody (g 0) (g 1))

def cuffSectorAngle (g : unitInterval → unitInterval) (t u : unitInterval) : ℝ :=
  t.val * u.val + (1 - t.val) * (g u).val

def cuffSectorParameter (g : unitInterval → unitInterval) (hm : Monotone g)
    (t u : unitInterval) : CuffSectorSource g := by
  have hl := mul_le_mul_of_nonneg_left
    (show (g 0).val ≤ (g u).val from hm u.property.1) (sub_nonneg.mpr t.property.2)
  have hu := mul_le_mul_of_nonneg_left
    (show (g u).val ≤ (g 1).val from hm u.property.2) (sub_nonneg.mpr t.property.2)
  refine ⟨(t.val, cuffSectorAngle g t u), t.property, ?_, ?_⟩
  · exact hl.trans (le_add_of_nonneg_left (mul_nonneg t.property.1 u.property.1))
  · exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left u.property.2 t.property.1) hu

theorem cuffSectorAngle_continuous (g : unitInterval → unitInterval) (hg : Continuous g) :
    Continuous (fun v : unitInterval × unitInterval => cuffSectorAngle g v.1 v.2) := by
  have h₁ : Continuous (fun v : unitInterval × unitInterval => v.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have h₂ : Continuous (fun v : unitInterval × unitInterval => v.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have h₃ : Continuous (fun v : unitInterval × unitInterval => (g v.2).val) :=
    continuous_subtypeVal.comp (hg.comp continuous_snd)
  exact (h₁.mul h₂).add ((continuous_const.sub h₁).mul h₃)

theorem cuffSectorParameter_continuous (g : unitInterval → unitInterval)
    (hg : Continuous g) (hm : Monotone g) :
    Continuous (fun v : unitInterval × unitInterval => cuffSectorParameter g hm v.1 v.2) :=
  ((continuous_subtypeVal.comp continuous_fst).prodMk (cuffSectorAngle_continuous g hg)).subtype_mk _

theorem cuffSectorParameter_surjective (g : unitInterval → unitInterval)
    (hg : Continuous g) (hm : Monotone g) :
    Function.Surjective (fun v : unitInterval × unitInterval => cuffSectorParameter g hm v.1 v.2) := by
  intro x
  let t : unitInterval := ⟨x.val.1, x.property.1⟩
  let f := cuffSectorAngle g t
  have hcont : Continuous f := (cuffSectorAngle_continuous g hg).comp
    (continuous_const.prodMk continuous_id)
  have h0 : f 0 = (1 - x.val.1) * (g 0).val := by
    change t.val * 0 + (1 - t.val) * (g 0).val = _
    rw [mul_zero, zero_add] <;> rfl
  have h1 : f 1 = x.val.1 + (1 - x.val.1) * (g 1).val := by
    change t.val * 1 + (1 - t.val) * (g 1).val = _
    rw [mul_one] <;> rfl
  have hx : x.val.2 ∈ Icc (f 0) (f 1) := by
    rw [h0, h1]
    exact x.property.2
  obtain ⟨u, hu⟩ := (isPreconnected_range hcont).ordConnected.out
    (mem_range_self 0) (mem_range_self 1) hx
  exact ⟨(t, u), Subtype.ext (Prod.ext rfl hu)⟩

/-- The normalized source has exactly the flat inner angular fibres.
Every positive-radius interval keeps its angular parameter. -/
theorem cuffSectorParameter_fibre (g : unitInterval → unitInterval) (hm : Monotone g)
    (t u s v : unitInterval) :
    cuffSectorParameter g hm t u = cuffSectorParameter g hm s v ↔
      t = s ∧ ((t = 0 ∧ g u = g v) ∨ (t ≠ 0 ∧ u = v)) := by
  have h0 (w : unitInterval) : cuffSectorAngle g 0 w = (g w).val := by
    change 0 * w.val + (1 - 0) * (g w).val = _
    rw [zero_mul, sub_zero, one_mul, zero_add]
  constructor
  · intro he
    have ht : t = s := Subtype.ext (congrArg (fun x : CuffSectorSource g => x.val.1) he)
    subst s
    have hu : cuffSectorAngle g t u = cuffSectorAngle g t v :=
      congrArg (fun x : CuffSectorSource g => x.val.2) he
    refine ⟨rfl, ?_⟩
    by_cases hz : t = 0
    · subst t
      rw [h0, h0] at hu
      exact Or.inl ⟨rfl, Subtype.ext hu⟩
    · have hpos : 0 < t.val := lt_of_le_of_ne t.property.1 (fun h => hz (Subtype.ext h.symm))
      have hstrict : StrictMono (cuffSectorAngle g t) := by
        intro x y hxy
        exact add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left (show x.val < y.val from hxy) hpos)
          (mul_le_mul_of_nonneg_left (show (g x).val ≤ (g y).val from hm hxy.le)
            (sub_nonneg.mpr t.property.2))
      exact Or.inr ⟨hz, hstrict.injective hu⟩
  · rintro ⟨rfl, ⟨rfl, he⟩ | ⟨_, rfl⟩⟩
    · apply Subtype.ext
      refine Prod.ext rfl ?_
      change cuffSectorAngle g 0 u = cuffSectorAngle g 0 v
      rw [h0, h0, he]
    · rfl

end Bolza.CutMeshPlanarNormalCuffSectorCoordinates
