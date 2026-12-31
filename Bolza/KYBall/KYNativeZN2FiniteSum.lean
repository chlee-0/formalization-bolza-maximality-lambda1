/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZN2Sample

/-! Attach supplied sample intervals to the ordered Gauss rule and its
checked weights. Specialize the enclosure to the field row. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZN2FiniteSum

open Set
open scoped BigOperators
open ThinPartFermi (Plane)
open ThinPartVertexLegendreRoots (nodes ordinary_rule)
open ThinPartVertexLegendreQuadrature (weight)
open ThinPartVertexGaussTensor (affine tensorRule tensorRule_sum)
open KYLegendreOrderedRule (tensorRule_perm)
open Bolza.Ac0060KyNineIntegrands (n2)
open KYNativeZMassExport (nodes23_included nodes11_included)
open KYNativeZMassSum (physicalWeight ordered_weight_mem nodeBox contribLo contribHi qOrder tOrder)
open private prodLo prodHi scale_mem node_of_inclusion from Bolza.KYBall.KYNativeZMassSum

def exactSum (c : ℝ) : ℝ :=
  tensorRule (fun p : Plane => n2 c p.1 p.2) 0 1 0 1 23 11
    (nodes 23) (weight 23 (nodes 23)) (nodes 11) (weight 11 (nodes 11))

set_option maxHeartbeats 1200000 in
/-- Enclose the exact Gaussian sum using intervals valid on the ordered node boxes. -/
theorem ordered_sum_enclosed (f : Plane → ℝ) (lo hi : Fin 23 → Fin 11 → ℚ)
    (hSample : ∀ i j, ∀ p ∈ nodeBox i j, f p ∈ Icc (lo i j : ℝ) (hi i j : ℝ)) :
    tensorRule f 0 1 0 1 23 11
      (nodes 23) (weight 23 (nodes 23)) (nodes 11) (weight 11 (nodes 11)) ∈ Icc
      (((∑ i, ∑ j, contribLo i j (lo i j)) : ℚ) : ℝ)
      (((∑ i, ∑ j, contribHi i j (hi i j)) : ℚ) : ℝ) := by
  have hqOrd := Classical.choose_spec KYLegendreLiteral23.ordered
  have htOrd := Classical.choose_spec KYLegendreLiteral11.ordered
  have hqW (i : Fin 23) : 0 ≤ physicalWeight 23 qOrder i :=
    div_nonneg ((ordinary_rule 23 (by norm_num)).1 (qOrder i)).le (by norm_num)
  have htW (j : Fin 11) : 0 ≤ physicalWeight 11 tOrder j :=
    div_nonneg ((ordinary_rule 11 (by norm_num)).1 (tOrder j)).le (by norm_num)
  have hProduct (i : Fin 23) (j : Fin 11) :
      physicalWeight 23 qOrder i * physicalWeight 11 tOrder j ∈
        Icc (prodLo i j : ℝ) (prodHi i j : ℝ) := by
    have h₁ := ordered_weight_mem 23 _ qOrder hqOrd i
    have h₂ := ordered_weight_mem 11 _ tOrder htOrd j
    simp only [prodLo, prodHi, Rat.cast_mul, Rat.cast_max, Rat.cast_zero, mem_Icc]
    exact ⟨mul_le_mul (max_le (hqW i) h₁.1) (max_le (htW j) h₂.1) (le_max_left _ _) (hqW i),
      mul_le_mul h₁.2 h₂.2 (htW j) ((hqW i).trans h₁.2)⟩
  let p (i : Fin 23) (j : Fin 11) : Plane :=
    (affine 0 1 (nodes 23 (qOrder i)), affine 0 1 (nodes 11 (tOrder j)))
  have hEntry (i : Fin 23) (j : Fin 11) :
      physicalWeight 23 qOrder i * physicalWeight 11 tOrder j * f (p i j) ∈
        Icc (contribLo i j (lo i j) : ℝ) (contribHi i j (hi i j) : ℝ) := by
    have hp : p i j ∈ nodeBox i j :=
      ⟨node_of_inclusion (nodes23_included i) (hqOrd.1 i).1,
        node_of_inclusion (nodes11_included j) (htOrd.1 j).1⟩
    simpa only [contribLo, contribHi, Rat.cast_min, Rat.cast_max, Rat.cast_mul] using
      scale_mem (mul_nonneg (hqW i) (htW j)) (hProduct i j) (hSample i j (p i j) hp)
  have hSum : tensorRule f 0 1 0 1 23 11 (nodes 23) (weight 23 (nodes 23))
      (nodes 11) (weight 11 (nodes 11)) =
      ∑ i, ∑ j, physicalWeight 23 qOrder i * physicalWeight 11 tOrder j * f (p i j) := by
    rw [← tensorRule_perm f 0 1 0 1 (nodes 23) (weight 23 (nodes 23))
      (nodes 11) (weight 11 (nodes 11)) qOrder tOrder, tensorRule_sum]
    simp only [sub_zero, Finset.mul_sum, physicalWeight, p]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hSum]
  push_cast
  exact ⟨Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hEntry i j).1,
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hEntry i j).2⟩

/-- The field sum enclosure follows from the 253 field node checks. -/
theorem exact_sum_enclosed {c : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (lo hi : Fin 23 → Fin 11 → ℚ)
    (hCheck : ∀ i j, KYNativeZN2Sample.SampleChecked (lo i j) (hi i j) i j) :
    exactSum c ∈ Icc
      (((∑ i, ∑ j, contribLo i j (lo i j)) : ℚ) : ℝ)
      (((∑ i, ∑ j, contribHi i j (hi i j)) : ℚ) : ℝ) :=
  ordered_sum_enclosed (fun p : Plane => n2 c p.1 p.2) lo hi
    (fun i j p hp => KYNativeZN2Sample.sample_of_check hc i j (hCheck i j) hp)

end Bolza.KYBall.KYNativeZN2FiniteSum

#print axioms Bolza.KYBall.KYNativeZN2FiniteSum.ordered_sum_enclosed
#print axioms Bolza.KYBall.KYNativeZN2FiniteSum.exact_sum_enclosed
