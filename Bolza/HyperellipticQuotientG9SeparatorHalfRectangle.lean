/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorHalfNotchWarp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorHalfRectangle

open Set
open HyperbolicPants.PlanarNotchWarp (warpX warp_axis warp_strictMono)
open HyperellipticQuotientG9SeparatorCutPantsHalf (half)
open HyperellipticQuotientG9SeparatorHalfNotchWarp

def flatHalf : Set (ℝ × ℝ) := Icc 0 2 ×ˢ Icc 0 1

private def raise (x y : ℝ) : ℝ := height x + (1 - height x) * y

private theorem raise_strictMono (x : ℝ) : StrictMono (raise x) := by
  have hp : 0 < 1 - height x := by linarith [(height_bounds x).2]
  intro y z hyz
  change height x + (1 - height x) * y < height x + (1 - height x) * z
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hyz hp)

private theorem raise_zero (x : ℝ) : raise x 0 = height x := by simp [raise]

private theorem raise_one (x : ℝ) : raise x 1 = 1 := by unfold raise; ring

private theorem raise_mem_iff (x y : ℝ) :
    raise x y ∈ Icc (height x) 1 ↔ y ∈ Icc (0 : ℝ) 1 := by
  change (height x ≤ raise x y ∧ raise x y ≤ 1) ↔ (0 ≤ y ∧ y ≤ 1)
  have hlo : height x ≤ raise x y ↔ 0 ≤ y := calc
    _ ↔ raise x 0 ≤ raise x y := by rw [raise_zero]
    _ ↔ _ := (raise_strictMono x).le_iff_le
  have hhi : raise x y ≤ 1 ↔ y ≤ 1 := calc
    _ ↔ raise x y ≤ raise x 1 := by rw [raise_one]
    _ ↔ _ := (raise_strictMono x).le_iff_le
  exact and_congr hlo hhi

private def raisePoint (p : flatHalf) : above :=
  ⟨(p.val.1, raise p.val.1 p.val.2), p.property.1, (raise_mem_iff _ _).mpr p.property.2⟩

private theorem raisePoint_bijective : Function.Bijective raisePoint := by
  constructor
  · intro p q h
    have hx : p.val.1 = q.val.1 := congrArg (fun r : above => r.val.1) h
    have hy : raise p.val.1 p.val.2 = raise q.val.1 q.val.2 :=
      congrArg (fun r : above => r.val.2) h
    rw [← hx] at hy
    exact Subtype.ext (Prod.ext hx ((raise_strictMono p.val.1).injective hy))
  · rintro ⟨⟨x, y⟩, hx, hlo, hhi⟩
    let z := (y - height x) / (1 - height x)
    have hp : 0 < 1 - height x := by linarith [(height_bounds x).2]
    have hz : raise x z = y := by
      unfold raise z
      rw [mul_div_cancel₀ _ hp.ne']
      ring
    have hm : z ∈ Icc (0 : ℝ) 1 :=
      (raise_mem_iff x z).mp (hz.symm ▸ (show y ∈ Icc (height x) 1 from ⟨hlo, hhi⟩))
    exact ⟨⟨(x, z), hx, hm⟩, Subtype.ext (Prod.ext rfl hz)⟩

private def raisedHomeomorph : flatHalf ≃ₜ above := by
  letI flatHalfCompact : CompactSpace flatHalf :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hv : Continuous (fun p : flatHalf => p.val) := continuous_subtypeVal
  have hh := height_continuous.comp hv.fst
  have hr : Continuous (fun p : flatHalf => raise p.val.1 p.val.2) :=
    hh.add ((continuous_const.sub hh).mul hv.snd)
  have hc : Continuous raisePoint := (hv.fst.prodMk hr).subtype_mk _
  exact (Equiv.ofBijective _ raisePoint_bijective).toHomeomorphOfContinuousClosed hc hc.isClosedMap

/-- Straighten the single notch and flatten the lower graph. -/
@[no_expose] def flatChart : half ≃ₜ flatHalf := warpedHalf.trans raisedHomeomorph.symm

private theorem flatChart_coordinates (p : half) :
    (flatChart p).val.1 = warpX p.val.2 p.val.1 ∧
      raise (flatChart p).val.1 (flatChart p).val.2 = p.val.2 := by
  have he : raisedHomeomorph (flatChart p) = warpedHalf p :=
    raisedHomeomorph.apply_symm_apply (warpedHalf p)
  have hv := (congrArg (fun w : above => w.val) he).trans (warpedHalf_val p)
  exact ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩

/-- Both cuff sides retain their original normalized angular coordinate. -/
theorem flatChart_cuff (p : half) {e : ℝ} (he : e = 0 ∨ e = 2) :
    ((flatChart p).val.1 = e ↔ p.val.1 = e) ∧
      (p.val.1 = e → (flatChart p).val.2 = p.val.2) := by
  obtain ⟨hx, hy⟩ := flatChart_coordinates p
  have hw : warpX p.val.2 e = e := by
    rcases he with rfl | rfl
    · exact (warp_endpoints _).1
    · exact (warp_endpoints _).2
  have hh : height e = 0 := by
    apply (height_zero_iff _).mpr
    rcases he with rfl | rfl <;> norm_num
  have h : (flatChart p).val.1 = e ↔ p.val.1 = e := calc
    _ ↔ warpX p.val.2 p.val.1 = warpX p.val.2 e := by rw [hx, hw]
    _ ↔ _ := (warp_strictMono p.val.2).injective.eq_iff
  exact ⟨h, fun hp => by simpa [raise, h.mpr hp, hh] using hy⟩

/-- The three seam intervals become the top edge and the two outer
segments of the bottom edge of the rectangle. -/
theorem flatChart_seam (p : half) :
    ((flatChart p).val.2 = 0 ∧ (1 / 2 : ℝ) ≤ |(flatChart p).val.1 - 1|) ∨
      (flatChart p).val.2 = 1 ↔ p.val.2 = 0 ∨ p.val.2 = 1 := by
  obtain ⟨hx, hy⟩ := flatChart_coordinates p
  have htop : (flatChart p).val.2 = 1 ↔ p.val.2 = 1 := calc
    _ ↔ raise (flatChart p).val.1 (flatChart p).val.2 = raise (flatChart p).val.1 1 :=
      (raise_strictMono _).injective.eq_iff.symm
    _ ↔ _ := by rw [hy, raise_one]
  apply or_congr _ htop
  constructor
  · rintro ⟨hzero, hout⟩
    rw [hzero, raise_zero, (height_zero_iff _).mpr hout] at hy
    exact hy.symm
  · intro hzero
    have hout : (1 / 2 : ℝ) ≤ |p.val.1 - 1| := by
      rcases p.property.2.2 with h | h
      · exact h
      · rw [hzero] at h
        linarith
    have he : (flatChart p).val.1 = p.val.1 := by rw [hx, hzero, warp_axis]
    have hy' : raise (flatChart p).val.1 (flatChart p).val.2 = raise (flatChart p).val.1 0 := by
      rw [hy, hzero, raise_zero, he, (height_zero_iff _).mpr hout]
    exact ⟨(raise_strictMono _).injective hy', he.symm ▸ hout⟩

end Bolza.HyperellipticQuotientG9SeparatorHalfRectangle
