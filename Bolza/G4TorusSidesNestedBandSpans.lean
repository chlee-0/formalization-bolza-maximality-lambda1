/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesNestedJordanChart
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesNestedBandSpans

open Set Metric Topology TauCeti
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)
open G4TorusSidesAnnulusBank G4TorusSidesNestedJordanChart

variable {I O : Set ℂ}

/-- Fill the inner rim together with an initial closed band. The
result is the Jordan disk bounded by the new radial level. -/
theorem initial_band_is_jordan_disk
    (hI : IsJordanCurve I) (hO : IsJordanCurve O) (hn : filledHull I ⊆ inside O)
    (E : unitInterval × UnitAddCircle ≃ₜ (filledHull O \ inside I : Set ℂ))
    (h₀ : level E 0 = I) (h₁ : level E 1 = O)
    (r : unitInterval) (hr : 0 < r) (hr₁ : r < 1) :
    let B := filledHull I ∪ (Subtype.val ∘ E) '' (Iic r ×ˢ (univ : Set UnitAddCircle))
    filledHull I ⊆ interior B ∧ IsJordanCurve (level E r) ∧ B = filledHull (level E r) := by
  let g : unitInterval × UnitAddCircle → ℂ := Subtype.val ∘ E
  let Lo := g '' (Iic r ×ˢ (univ : Set UnitAddCircle))
  let Hi := g '' (Ici r ×ˢ (univ : Set UnitAddCircle))
  let B := filledHull I ∪ Lo
  have hg : Continuous g := continuous_subtypeVal.comp E.continuous
  have hgi : Function.Injective g := Subtype.val_injective.comp E.injective
  letI periodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hHi : IsClosed Hi := ((isClosed_Ici.isCompact.prod isCompact_univ).image hg).isClosed
  have hLo : IsCompact Lo := (isClosed_Iic.isCompact.prod isCompact_univ).image hg
  have hcI := Metric.isCompact_of_isClosed_isBounded
    hI.isClosed.isClosed_filledHull (isBounded_filledHull.mpr hI.isCompact.isBounded)
  have hB : IsCompact B := hcI.union hLo
  have hd : Disjoint (filledHull I) Hi := by
    apply disjoint_left.mpr
    rintro _ hp ⟨v, hv, rfl⟩
    have hv' : g v ∈ frontier (filledHull I) := by
      rw [hI.isClosed.isClosed_filledHull.frontier_eq, interior_hull_eq_inside hI]
      exact ⟨hp, (E v).property.2⟩
    obtain ⟨θ, hθ⟩ := h₀.symm.subset (hI.frontier_filledHull.subset hv')
    have he : (0, θ) = v := hgi hθ
    have hrad : (0 : unitInterval) = v.1 := congrArg Prod.fst he
    have hrv : r ≤ v.1 := hv.1
    rw [← hrad] at hrv
    exact hr.not_ge hrv
  have hcover : filledHull O ⊆ B ∪ Hi := by
    intro z hz
    by_cases h : z ∈ filledHull I
    · exact Or.inl (Or.inl h)
    have hz' : z ∈ filledHull O \ inside I := ⟨hz, fun hi => h hi.1⟩
    let v := E.symm ⟨z, hz'⟩
    have he : g v = z := congrArg Subtype.val (E.apply_symm_apply ⟨z, hz'⟩)
    rcases le_total v.1 r with hv | hv
    · exact Or.inl (Or.inr ⟨v, ⟨hv, mem_univ _⟩, he⟩)
    · exact Or.inr ⟨v, ⟨hv, mem_univ _⟩, he⟩
  have hBI : B ⊆ interior (filledHull O) := by
    rw [interior_hull_eq_inside hO]
    rintro z (hz | ⟨v, hv, rfl⟩)
    · exact hn hz
    · refine ⟨(E v).property.1, ?_⟩
      intro hvO
      obtain ⟨θ, hθ⟩ := h₁.symm.subset hvO
      have he : (1, θ) = v := hgi hθ
      have hrad : (1 : unitInterval) = v.1 := congrArg Prod.fst he
      have hvr : v.1 ≤ r := hv.1
      rw [← hrad] at hvr
      exact hr₁.not_ge hvr
  have hinside : B \ Hi ⊆ interior B := by
    have he : interior (filledHull O) ∩ Hiᶜ ⊆ B :=
      fun _ h => (hcover (interior_subset h.1)).resolve_right h.2
    exact (fun _ h => interior_maximal he (isOpen_interior.inter hHi.isOpen_compl) ⟨hBI h.1, h.2⟩)
  have hmeet : B ∩ Hi ⊆ level E r := by
    rintro _ ⟨h, ⟨v, hv, rfl⟩⟩
    rcases h with h | ⟨w, hw, he⟩
    · exact (disjoint_left.mp hd h ⟨v, hv, rfl⟩).elim
    · have he' : w = v := hgi he
      subst w
      have hrad : v.1 = r := le_antisymm hw.1 hv.1
      exact ⟨v.2, congrArg g (Prod.ext hrad.symm rfl)⟩
  have hf : frontier B = level E r := by
    apply Subset.antisymm
    · intro z hz
      have hb : z ∈ B := (hB.isClosed.frontier_eq.subset hz).1
      by_cases h : z ∈ Hi
      · exact hmeet ⟨hb, h⟩
      · exact (hz.2 (hinside ⟨hb, h⟩)).elim
    · rintro z ⟨θ, rfl⟩
      have hb : g (r, θ) ∈ B := Or.inr ⟨(r, θ), ⟨le_rfl, mem_univ _⟩, rfl⟩
      let v (s : unitInterval) := g (s, θ)
      have hv : Continuous v := hg.comp (continuous_id.prodMk continuous_const)
      have hExt : v '' Ioo r 1 ⊆ Bᶜ := by
        rintro _ ⟨s, hs, rfl⟩ (h | ⟨w, hw, he⟩)
        · exact disjoint_left.mp hd h ⟨(s, θ), ⟨hs.1.le, mem_univ _⟩, rfl⟩
        · have hrad : w.1 = s := congrArg Prod.fst (hgi he)
          have hwr : w.1 ≤ r := hw.1
          rw [hrad] at hwr
          exact hs.1.not_ge hwr
      have hrcl : r ∈ closure (Ioo r (1 : unitInterval)) := by
        rw [closure_Ioo hr₁.ne]
        exact ⟨le_rfl, hr₁.le⟩
      have hCl : g (r, θ) ∈ closure Bᶜ :=
        (closure_mono hExt) (image_closure_subset_closure_image hv ⟨r, hrcl, rfl⟩)
      rw [closure_compl] at hCl
      exact ⟨subset_closure hb, hCl⟩
  have hJr : IsJordanCurve (level E r) :=
    (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).isJordanCurve_range
      (hg.comp (continuous_const.prodMk continuous_id)) ((hgi.comp (fun _ _ h => congrArg Prod.snd h)))
  have hIB : filledHull I ⊆ interior B := fun _ h =>
    hinside ⟨Or.inl h, disjoint_left.mp hd h⟩
  have hbne : (interior B).Nonempty := hI.isConnected_filledHull_sdiff.nonempty.mono (sdiff_subset.trans hIB)
  have hjF : IsJordanCurve (frontier B) := hf.symm ▸ hJr
  have he := hjF.filledHull_frontier_eq hB hbne
  rw [hf] at he
  exact ⟨hIB, hJr, he.symm⟩

end Bolza.G4TorusSidesNestedBandSpans
