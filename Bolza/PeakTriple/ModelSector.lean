/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.SectorDisk
public import Bolza.PeakTriple.AnnulusChart
import Bolza.ThinPartFermiQuotient
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.ModelSector

open Set Metric Topology AnnulusChart SectorDisk

def square : Set ℂ := {z | z.re ∈ unitInterval ∧ z.im ∈ unitInterval}

theorem square_frontier (z : ℂ) : z ∈ frontier square ↔
    (z.re ∈ unitInterval ∧ (z.im = 0 ∨ z.im = 1)) ∨
      ((z.re = 0 ∨ z.re = 1) ∧ z.im ∈ unitInterval) := by
  let E := Complex.equivRealProdCLM.toHomeomorph
  change z ∈ frontier (E ⁻¹' (unitInterval ×ˢ unitInterval)) ↔ _
  rw [← E.preimage_frontier]
  change E z ∈ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↔ _
  simp only [frontier_prod_eq, frontier_Icc (show (0 : ℝ) ≤ 1 from zero_le_one),
    isClosed_Icc.closure_eq, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff] <;> rfl

theorem square_disk : Nonempty (MarkedDisk square (frontier square)) := by
  let E := Complex.equivRealProdCLM.toHomeomorph
  have he : square = E ⁻¹' (unitInterval ×ˢ unitInterval) := rfl
  have hclosed : IsClosed square := by
    rw [he]
    exact (isClosed_Icc.prod isClosed_Icc).preimage E.continuous
  have hconv : Convex ℝ square := by
    rw [he]
    change Convex ℝ (Complex.equivRealProdCLM.toContinuousLinearMap.toLinearMap ⁻¹'
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    exact ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).linear_preimage
      Complex.equivRealProdCLM.toContinuousLinearMap.toLinearMap
  have hb : IsCompact square := by
    rw [he, ← E.image_symm]
    exact (isCompact_Icc.prod isCompact_Icc).image E.symm.continuous
  have hne : (interior square).Nonempty := by
    rw [he, ← E.preimage_interior]
    change (E ⁻¹' interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).Nonempty
    simp only [interior_prod_eq, interior_Icc]
    refine ⟨E.symm (1 / 2, 1 / 2), ?_⟩
    change E (E.symm _) ∈ Ioo _ _ ×ˢ Ioo _ _
    rw [E.apply_symm_apply]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨e, _, hs, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hb.isBounded
  rw [hclosed.closure_eq] at hs
  refine ⟨⟨(e.image square).trans (Homeomorph.setCongr hs),
    frontier_subset_closure.trans hclosed.closure_eq.subset, ?_⟩⟩
  intro p
  change e p.val ∈ sphere (0 : ℂ) 1 ↔ p.val ∈ frontier square
  rw [← hf]
  constructor
  · rintro ⟨q, hq, heq⟩
    exact e.injective heq ▸ hq
  · exact fun h => mem_image_of_mem e h

/-- Use the same physical bank at zero and a half period on both squares.
The second square runs in the reverse angular direction. -/
def longitude (s : Bool) (x : ℝ) : ℝ := if s then 1 - x / 2 else x / 2

theorem longitude_mem (s : Bool) {x : ℝ} (hx : x ∈ unitInterval) :
    longitude s x ∈ (if s then Icc (1 / 2 : ℝ) 1 else Icc 0 (1 / 2)) := by
  rcases hx with ⟨hx₀, hx₁⟩
  cases s <;> constructor <;> simp only [longitude, Bool.false_eq_true, if_false, if_true] <;> linarith

def coordinate (s : Bool) (z : square) : cylinderSector s :=
  ⟨⟨(longitude s z.val.re : UnitAddCircle), ⟨z.val.im, z.property.2⟩⟩,
    ⟨⟨longitude s z.val.re, longitude_mem s z.property.1, rfl⟩, mem_univ _⟩⟩

/-- In an interval shorter than one deck period, a branch label has at
most one real angular lift. -/
private theorem eq_of_circle_eq_of_mem_short_Icc {a b u v : ℝ} (hab : b < a + 1)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (h : (u : UnitAddCircle) = (v : UnitAddCircle)) : u = v := by
  obtain ⟨n, hn⟩ := (Bolza.ThinPartFermiQuotient.circle_eq_iff u v).mp h
  have hlo : (-1 : ℝ) < (n : ℝ) := by linarith only [hab, hu.2, hv.1, hn]
  have hhi : (n : ℝ) < 1 := by linarith only [hab, hu.1, hv.2, hn]
  have hlo' : (-1 : ℤ) < n := by exact_mod_cast hlo
  have hhi' : n < 1 := by exact_mod_cast hhi
  have hz : n = 0 := by omega
  simpa [hz] using hn.symm

theorem sector_chart (s : Bool) : ∃ G : square ≃ₜ cylinderSector s, ∀ p, G p = coordinate s p := by
  have hc : Continuous (coordinate s) := by
    have ha : Continuous (fun p : square => longitude s p.val.re) := by
      cases s
      · exact (Complex.continuous_re.comp continuous_subtypeVal).div_const 2
      · exact continuous_const.sub ((Complex.continuous_re.comp continuous_subtypeVal).div_const 2)
    have ht : Continuous (fun p : square => (⟨p.val.im, p.property.2⟩ : unitInterval)) :=
      (Complex.continuous_im.comp continuous_subtypeVal).subtype_mk _
    exact (((AddCircle.continuous_mk' (1 : ℝ)).comp ha).prodMk ht).subtype_mk _
  have hinj : Function.Injective (coordinate s) := by
    intro p q hpq
    have hre := congrArg (fun z : cylinderSector s => z.val.1) hpq
    have him := congrArg (fun z : cylinderSector s => (z.val.2 : ℝ)) hpq
    have ha := longitude_mem s p.property.1
    have hb := longitude_mem s q.property.1
    apply Subtype.ext
    apply Complex.ext
    · have he : longitude s p.val.re = longitude s q.val.re := by
        cases s
        · exact eq_of_circle_eq_of_mem_short_Icc (by norm_num : (1 / 2 : ℝ) < 0 + 1) ha hb hre
        · exact eq_of_circle_eq_of_mem_short_Icc (by norm_num : (1 : ℝ) < 1 / 2 + 1) ha hb hre
      cases s <;> simp only [longitude, Bool.false_eq_true, if_false, if_true] at he <;> linarith
    · exact him
  have hsurj : Function.Surjective (coordinate s) := by
    intro z
    obtain ⟨u, hu, he⟩ := z.property.1
    have hx : ∃ x ∈ unitInterval, longitude s x = u := by
      cases s
      · exact ⟨2 * u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by dsimp [longitude]; ring⟩
      · exact ⟨2 * (1 - u), ⟨by linarith [hu.2], by linarith [hu.1]⟩, by dsimp [longitude]; ring⟩
    obtain ⟨x, hx, hxe⟩ := hx
    refine ⟨⟨⟨x, z.val.2.val⟩, hx, z.val.2.property⟩, Subtype.ext (Prod.ext ?_ (Subtype.ext rfl))⟩
    change (longitude s x : UnitAddCircle) = z.val.1
    rw [hxe]
    exact he
  letI modelSquareCompact : CompactSpace square := by
    apply isCompact_iff_compactSpace.mp
    let E := Complex.equivRealProdCLM.toHomeomorph
    change IsCompact (E ⁻¹' (unitInterval ×ˢ unitInterval))
    rw [← E.image_symm]
    exact (isCompact_Icc.prod isCompact_Icc).image E.symm.continuous
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩) hc, fun _ => rfl⟩

theorem left_meridian (s : Bool) : (longitude s 0 : UnitAddCircle) = 0 := by
  cases s
  · simp [longitude]
  · change ((1 - 0 / 2 : ℝ) : UnitAddCircle) = 0
    rw [zero_div, sub_zero, AddCircle.coe_period]

theorem right_meridian (s : Bool) : (longitude s 1 : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  cases s
  · rfl
  · change ((1 - 1 / 2 : ℝ) : UnitAddCircle) = _
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

theorem common_meridian (p : UnitAddCircle × unitInterval)
    (h₀ : p ∈ cylinderSector false) (h₁ : p ∈ cylinderSector true) :
    p.1 = 0 ∨ p.1 = ((1 / 2 : ℝ) : UnitAddCircle) := by
  obtain ⟨u, hu, heu⟩ := h₀.1
  obtain ⟨v, hv, hev⟩ := h₁.1
  change (u : UnitAddCircle) = p.1 at heu
  change (v : UnitAddCircle) = p.1 at hev
  have hv' : v ∈ Icc (1 / 2 : ℝ) 1 := hv
  have hu' : u ∈ Icc (0 : ℝ) (1 / 2) := hu
  by_cases h : v = 1
  · exact Or.inl (by rw [h, AddCircle.coe_period] at hev; exact hev.symm)
  have hu'' : u ∈ Ico (0 : ℝ) (0 + 1) := ⟨hu'.1, by linarith [hu'.2]⟩
  have hv'' : v ∈ Ico (0 : ℝ) (0 + 1) := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hv'.1,
    by simpa only [zero_add] using lt_of_le_of_ne hv'.2 h⟩
  have hEq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) hu'' hv'').mp (heu.trans hev.symm)
  exact Or.inr (heu.symm.trans (congrArg (fun r : ℝ => (r : UnitAddCircle)) (by linarith [hu'.2, hv'.1])))

end Bolza.PeakTriple.ModelSector
