/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Bolza.ThinPartFermi

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyConvexRadial

open Set Topology Filter Bornology
open scoped Pointwise
open ThinPartFermi (Plane)

private def translated (K : Set Plane) (o : Plane) : Set Plane := (-o) +ᵥ K

private theorem translated_convex {K : Set Plane} (hK : Convex ℝ K) (o : Plane) :
    Convex ℝ (translated K o) := hK.vadd (-o)

private theorem translated_nhds {K : Set Plane} {o : Plane} (ho : o ∈ interior K) :
    translated K o ∈ 𝓝 (0 : Plane) := by
  apply mem_interior_iff_mem_nhds.mp
  rw [translated, interior_vadd, mem_vadd_set_iff_neg_vadd_mem]
  simpa only [neg_neg, vadd_eq_add, add_zero] using ho

private theorem translated_compact {K : Set Plane} (hK : IsCompact K) (o : Plane) :
    IsCompact (translated K o) := by
  change IsCompact ((fun p : Plane => -o + p) '' K)
  exact hK.image (continuous_const.add continuous_id)

private theorem translated_mem {K : Set Plane} {o v : Plane} :
    v ∈ translated K o ↔ o + v ∈ K := by
  simp only [translated, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]

private theorem translated_frontier {K : Set Plane} {o v : Plane} :
    v ∈ frontier (translated K o) ↔ o + v ∈ frontier K := by
  have he : frontier (translated K o) = (-o) +ᵥ frontier K := by
    change frontier ((Homeomorph.addLeft (-o)) '' K) = (Homeomorph.addLeft (-o)) '' frontier K
    exact ((Homeomorph.addLeft (-o)).image_frontier K).symm
  rw [he, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]

/-- Every noncentral point of a compact convex region lies on a spoke from
an interior center to a point of the frontier. -/
theorem exists_radial_frontier {K : Set Plane} (hK : IsCompact K) (hv : Convex ℝ K)
    {o y : Plane} (ho : o ∈ interior K) (hy : y ∈ K) (hne : y ≠ o) :
    ∃ p ∈ frontier K, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ y = (1 - t) • o + t • p := by
  let B := translated K o
  let v := y - o
  let t := gauge B v
  have hBn : B ∈ 𝓝 (0 : Plane) := translated_nhds ho
  have hBv : Convex ℝ B := translated_convex hv o
  have hBb : IsVonNBounded ℝ B := NormedSpace.isVonNBounded_of_isBounded ℝ (translated_compact hK o).isBounded
  have ht : 0 < t := (gauge_pos (absorbent_nhds_zero hBn) hBb).mpr (sub_ne_zero.mpr hne)
  have hvB : v ∈ B := translated_mem.mpr (show o + v ∈ K by
    have h : o + v = y := by dsimp [v]; abel
    rw [h]
    exact hy)
  have ht₁ : t ≤ 1 := (gauge_le_one_iff_mem_closure hBv hBn).mpr (subset_closure hvB)
  let p := o + t⁻¹ • v
  have hp : p ∈ frontier K := by
    apply (translated_frontier (K := K) (o := o) (v := t⁻¹ • v)).mp
    apply (gauge_eq_one_iff_mem_frontier hBv hBn).mp
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr ht.le)]
    exact inv_mul_cancel₀ ht.ne'
  refine ⟨p, hp, t, ht, ht₁, ?_⟩
  change y = (1 - t) • o + t • (o + t⁻¹ • (y - o))
  rw [sub_smul, one_smul, smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  abel

/-- Two positive spoke representations from the same interior center have
the same frontier endpoint and the same affine parameter. -/
theorem radial_frontier_unique {K : Set Plane} (hv : Convex ℝ K)
    {o y p q : Plane} (ho : o ∈ interior K)
    (hp : p ∈ frontier K) (hq : q ∈ frontier K) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (he : y = (1 - s) • o + s • p) (he' : y = (1 - t) • o + t • q) : p = q ∧ s = t := by
  let B := translated K o
  have hg (r : Plane) (hr : r ∈ frontier K) : gauge B (r - o) = 1 := by
    apply (gauge_eq_one_iff_mem_frontier (translated_convex hv o) (translated_nhds ho)).mpr
    apply (translated_frontier (K := K) (o := o) (v := r - o)).mpr
    have h : o + (r - o) = r := by abel
    rwa [h]
  have hds : y - o = s • (p - o) := by rw [he, sub_smul, one_smul, smul_sub]; abel
  have hdt : y - o = t • (q - o) := by rw [he', sub_smul, one_smul, smul_sub]; abel
  have hgs : gauge B (y - o) = s := by
    rw [hds, gauge_smul_of_nonneg hs.le, hg p hp, smul_eq_mul, mul_one]
  have hgt : gauge B (y - o) = t := by
    rw [hdt, gauge_smul_of_nonneg ht.le, hg q hq, smul_eq_mul, mul_one]
  have hst := hgs.symm.trans hgt
  have hdt' : y - o = s • (q - o) := hst.symm ▸ hdt
  have hh := congrArg (fun v : Plane => s⁻¹ • v) (hds.symm.trans hdt')
  simp only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at hh
  exact ⟨by simpa only [sub_add_cancel] using congrArg (fun v : Plane => v + o) hh, hst⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyConvexRadial
