/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.Ac0060KyNineIntegrands.Node
import Bolza.KYBall.KYNativeZMassCheckedSum

/-! Use the physical node boxes and the shared disk guards to read
a field-row enclosure from the retained sample table. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZN2Sample

open Set
open ThinPartFermi (Plane)
open Bolza.Ac0060KyNineIntegrands (n2)
open Bolza.Ac0060KyNineIntegrands.Node (density0Den n2Box n2_box_contains)
open KYNativeZMassBox (qBox tBox scaleBox massInputs)
open KYNativeZMassSum (nodeBox)
open private q_unit t_unit from Bolza.KYBall.KYNativeZMassBoxSound

/-- The three checks still needed for the n2 readout at a node. The disk,
root and branch guards are shared with the verified mass calculation. -/
def SampleChecked (lo hi : ℚ) (i : Fin 23) (j : Fin 11) : Prop :=
  0 < (density0Den (qBox i) (tBox j) scaleBox).lo ∧
    lo ≤ (n2Box (qBox i) (tBox j) scaleBox).lo ∧
    (n2Box (qBox i) (tBox j) scaleBox).hi ≤ hi

theorem sample_of_check {c : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ))
    {lo hi : ℚ} (i : Fin 23) (j : Fin 11) (hCheck : SampleChecked lo hi i j)
    {p : Plane} (hp : p ∈ nodeBox i j) :
    n2 c p.1 p.2 ∈ Icc (lo : ℝ) (hi : ℝ) := by
  have hq : (qBox i).Contains p.1 := S33PsiDyadicRounding.contains_roundOut hp.1
  have ht : (tBox j).Contains p.2 := S33PsiDyadicRounding.contains_roundOut hp.2
  have hs : scaleBox.Contains c := by
    apply S33PsiDyadicRounding.contains_roundOut
    simpa only [S33PsiIntervalArithmetic.Interval.Contains, Set.mem_Icc, Rat.cast_div,
      Rat.cast_pow, Rat.cast_ofNat] using hc
  have hq01 : p.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨(by exact_mod_cast (q_unit i).1 : (0 : ℝ) ≤ ((qBox i).lo : ℝ)).trans hq.1,
      hq.2.trans (by exact_mod_cast (q_unit i).2)⟩
  have ht01 : p.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨(by exact_mod_cast (t_unit j).1 : (0 : ℝ) ≤ ((tBox j).lo : ℝ)).trans ht.1,
      ht.2.trans (by exact_mod_cast (t_unit j).2)⟩
  have hMass := (KYNativeZMassCheckedRows.all_checked i j).1
  obtain ⟨_, _, hLen, hLpos, hRoot, hCD, hCDpos, hHpos, hX, _, _, _, _, hT, hW, _⟩ := hMass
  have hBox := n2_box_contains hq ht hs hq01 ht01 hLen hLpos hRoot hCD
    hCDpos hHpos hX hT hW hCheck.1
  have hLo : (lo : ℝ) ≤ ((n2Box (qBox i) (tBox j) scaleBox).lo : ℝ) := by
    exact_mod_cast hCheck.2.1
  have hHi : ((n2Box (qBox i) (tBox j) scaleBox).hi : ℝ) ≤ (hi : ℝ) := by
    exact_mod_cast hCheck.2.2
  exact ⟨hLo.trans hBox.1, hBox.2.trans hHi⟩

end Bolza.KYBall.KYNativeZN2Sample

#print axioms Bolza.KYBall.KYNativeZN2Sample.sample_of_check
