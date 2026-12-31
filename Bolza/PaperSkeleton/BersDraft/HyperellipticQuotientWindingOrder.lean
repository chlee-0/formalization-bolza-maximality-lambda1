/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.CrosscutBridge
public import Bolza.PaperSkeleton.Straightening.AnnulusPrimitivity
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingOrder

open Set Model Geodesics ClosedGeodesics Straightening.Carriers
open Straightening.CrosscutBridge Straightening.AnnulusPrimitivity
open scoped UpperHalfPlane

/-- The half-plane semicircle with ideal endpoints `a` and `b` for `a < b`. -/
def semicircle (a b : ℝ) : Set ℍ :=
  {z | z.im ^ 2 = (z.re - a) * (b - z.re)}

/-- Alternating ideal endpoints force intersection of the two semicircles. -/
theorem semicircles_intersect {a b c d : ℝ} (hac : a < c) (hcb : c < b) (hbd : b < d) :
    (semicircle a b ∩ semicircle c d).Nonempty := by
  let f : ℝ → ℝ := fun x => (x - c) * (d - x) - (x - a) * (b - x)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hc : f c < 0 := by
    dsimp [f]
    rw [sub_self, zero_mul, zero_sub]
    exact neg_neg_of_pos (mul_pos (sub_pos.mpr hac) (sub_pos.mpr hcb))
  have hb : 0 < f b := by
    dsimp [f]
    rw [sub_self, mul_zero, sub_zero]
    exact mul_pos (sub_pos.mpr hcb) (sub_pos.mpr hbd)
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hcb.le hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f c) (f b) from ⟨hc.le, hb.le⟩)
  have hcs : c < s := by
    apply lt_of_le_of_ne hs.1
    intro he
    rw [← he] at hfs
    exact hc.ne hfs
  have hsb : s < b := by
    apply lt_of_le_of_ne hs.2
    intro he
    rw [he] at hfs
    exact hb.ne' hfs
  have hp : 0 < (s - a) * (b - s) := mul_pos (sub_pos.mpr (hac.trans hcs)) (sub_pos.mpr hsb)
  let z : ℍ := ⟨⟨s, Real.sqrt ((s - a) * (b - s))⟩, Real.sqrt_pos.2 hp⟩
  have hz : z ∈ semicircle a b := Real.sq_sqrt hp.le
  refine ⟨z, hz, ?_⟩
  change (s - c) * (d - s) - (s - a) * (b - s) = 0 at hfs
  exact hz.trans (sub_eq_zero.mp hfs).symm

/-- For two disjoint strands crossing the imaginary axis, the order of the
magnitudes of the negative ends agrees weakly with the positive-end order. -/
theorem right_end_le_of_disjoint {a b c d : ℝ} (hac : a < c) (ha : 0 < a) (hd : 0 < d)
    (hdis : Disjoint (semicircle (-a) b) (semicircle (-c) d)) : b ≤ d := by
  by_contra! hdb
  obtain ⟨z, hz, hz'⟩ := semicircles_intersect
    (neg_lt_neg hac) ((neg_neg_of_pos ha).trans hd) hdb
  exact Set.disjoint_left.mp hdis hz' hz

/-- Distinct deck translates of a lift of a simple geodesic are disjoint.
The simplicity input is taken from the original closed geodesic. -/
theorem disjoint_translates_of_simple {Y : Surface} (γ : SimpleGeodesic Y)
    {g : Y.group} (hrep : Represents Y g γ.path) (i j : Y.group)
    (hne : carrier (i * g * i⁻¹) ≠ carrier (j * g * j⁻¹)) :
    Disjoint (carrier (i * g * i⁻¹)) (carrier (j * g * j⁻¹)) := by
  have hinj : InjOn γ.path {t : unitInterval | (t : ℝ) < 1} := γ.simple
  have hg := (primitive_of_embedded γ.path γ.essential hinj hrep).1
  let k := i⁻¹ * j
  have hkg : k * g * k⁻¹ ≠ 1 := by
    intro he
    apply hg
    calc
      g = k⁻¹ * (k * g * k⁻¹) * k := by group
      _ = 1 := by rw [he]; simp
  have hleft : (i : ℍ ≃ᵢ ℍ) '' carrier g = carrier (i * g * i⁻¹) :=
    (carrier_conj i g).symm
  have hright : (i : ℍ ≃ᵢ ℍ) '' carrier (k * g * k⁻¹) = carrier (j * g * j⁻¹) := by
    rw [← carrier_conj]
    have hword : i * (k * g * k⁻¹) * i⁻¹ = j * g * j⁻¹ := by dsimp [k]; group
    rw [hword]
  have hne' : carrier g ≠ carrier (k * g * k⁻¹) := by
    intro he
    exact hne (hleft.symm.trans
      ((congrArg (Set.image ((i : ℍ ≃ᵢ ℍ) : ℍ → ℍ)) he).trans hright))
  have hdis : Disjoint (carrier g) (carrier (k * g * k⁻¹)) := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    exact no_crossing_conjugate_of_embedded γ.path hinj hrep k ⟨hg, hkg, hne', z, hz, hw⟩
  rw [← hleft, ← hright]
  exact (Set.disjoint_image_iff (i : ℍ ≃ᵢ ℍ).injective).mpr hdis

/-- Normalized ideal ends of two successive strands and the next translate
of the first, above one lift of the separator. Distances along the separator
are measured in periods. The two order maps record the comparison between
perpendicular feet and ideal endpoints on each side. -/
structure DevelopedStrands {Y : Surface} (g : Y.group) (e θA θB : ℝ) where
  chart : ℍ ≃ᵢ ℍ
  translate : Fin 3 → Y.group
  leftEnd : ℝ → ℝ
  rightEnd : ℝ → ℝ
  left_pos : ∀ s, 0 < leftEnd s
  right_pos : ∀ s, 0 < rightEnd s
  left_order : StrictMono leftEnd
  right_order : StrictMono rightEnd
  first : chart '' carrier (translate 0 * g * (translate 0)⁻¹) =
    semicircle (-leftEnd e) (rightEnd (e + θA))
  second : chart '' carrier (translate 1 * g * (translate 1)⁻¹) =
    semicircle (-leftEnd (e + 1 / 2)) (rightEnd (e + 1 / 2 - θB))
  next : chart '' carrier (translate 2 * g * (translate 2)⁻¹) =
    semicircle (-leftEnd (e + 1)) (rightEnd (e + θA + 1))
  first_ne_second : carrier (translate 0 * g * (translate 0)⁻¹) ≠
    carrier (translate 1 * g * (translate 1)⁻¹)
  second_ne_next : carrier (translate 1 * g * (translate 1)⁻¹) ≠
    carrier (translate 2 * g * (translate 2)⁻¹)

/-- Disjointness of the three actual strand lifts bounds the signed sum
of the two offsets by half a period in either direction. -/
theorem winding_bounds {Y : Surface} (γ : SimpleGeodesic Y) {g : Y.group}
    (hrep : Represents Y g γ.path) {e θA θB : ℝ} (D : DevelopedStrands g e θA θB) :
    -(1 / 2) ≤ θA + θB ∧ θA + θB ≤ 1 / 2 := by
  have image_disjoint (i j : Fin 3)
      (hne : carrier (D.translate i * g * (D.translate i)⁻¹) ≠
        carrier (D.translate j * g * (D.translate j)⁻¹)) :
      Disjoint (D.chart '' carrier (D.translate i * g * (D.translate i)⁻¹))
        (D.chart '' carrier (D.translate j * g * (D.translate j)⁻¹)) :=
    (Set.disjoint_image_iff D.chart.injective).mpr
      (disjoint_translates_of_simple γ hrep (D.translate i) (D.translate j) hne)
  have h01 := image_disjoint 0 1 D.first_ne_second
  have h12 := image_disjoint 1 2 D.second_ne_next
  rw [D.first, D.second] at h01
  rw [D.second, D.next] at h12
  have h₁ := (D.right_order.le_iff_le).mp (right_end_le_of_disjoint
    (D.left_order (by linarith : e < e + 1 / 2)) (D.left_pos _) (D.right_pos _) h01)
  have h₂ := (D.right_order.le_iff_le).mp (right_end_le_of_disjoint
    (D.left_order (by linarith : e + 1 / 2 < e + 1)) (D.left_pos _) (D.right_pos _) h12)
  exact ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- The integral winding of these simple strands is zero. -/
theorem winding_eq_zero_of_developed_strands {Y : Surface} (γ : SimpleGeodesic Y) {g : Y.group}
    (hrep : Represents Y g γ.path) {e θA θB : ℝ} (D : DevelopedStrands g e θA θB)
    (k : ℤ) (hk : θA + θB = (k : ℝ)) : k = 0 := by
  obtain ⟨hl, hu⟩ := winding_bounds γ hrep D
  have hneg : (-1 : ℝ) < (k : ℝ) := by linarith only [hl, hk]
  have hpos : (k : ℝ) < 1 := by linarith only [hu, hk]
  have hlo : (-1 : ℤ) < k := by exact_mod_cast hneg
  have hhi : k < (1 : ℤ) := by exact_mod_cast hpos
  omega

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientWindingOrder
