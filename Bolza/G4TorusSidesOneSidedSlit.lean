/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesIsolatedTangency
public import Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder
import Bolza.G4TorusSidesSlitParameter
import Bolza.G4TorusSidesSlitNormalization
import Bolza.G4TorusSidesRealDiameter
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesOneSidedSlit

open Set Metric Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft
open CutTopologyCuffCylinder (Radial)
open G4TorusSidesCrosscutRim G4TorusSidesRealDiameter
open G4TorusSidesIsolatedTangency (OneSidedContact)
open G4TorusSidesSlitParameter
open G4TorusSidesSlitCuffChart (slitDomain slitDomain_open)
open G4TorusSidesSlitNormalization (exists_slit_normalization)

private theorem real_diameter_range : range realDiameter = range (Path.segment (-1 : ℂ) 1) := by
  apply congrArg range
  funext t
  rw [realDiameter_apply, Path.segment_apply, AffineMap.lineMap_apply_module]
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.add_re, Complex.smul_re, Complex.neg_re,
      Complex.one_re, smul_eq_mul]
    ring
  · simp only [Complex.ofReal_im, Complex.add_im, Complex.smul_im, Complex.neg_im,
      Complex.one_im, neg_zero, smul_zero, add_zero]

/-- If the local collar core marks the first trace and either open
side misses the second, it gives a normalized one-sided chart. -/
theorem one_sided_of_signed_slit {X : Surface} {P K : Set X.carrier}
    (G : Radial × UnitAddCircle → X.carrier) (hc : Continuous G) (ho : IsOpenMap G)
    {U : Set (Radial × UnitAddCircle)} (hU : IsOpen U) (hi : InjOn G U)
    (hmark : ∀ v ∈ U, G v ∈ P ↔ v.1.val = 0)
    (hside : (∀ v ∈ U, G v ∈ K → v.1.val ≤ 0) ∨
      (∀ v ∈ U, G v ∈ K → 0 ≤ v.1.val))
    {θ : UnitAddCircle} (hθ : (CutTopologyCuffCylinder.center, θ) ∈ U) :
    OneSidedContact P K (G (CutTopologyCuffCylinder.center, θ)) := by
  obtain ⟨a, z, hz⟩ := exists_slitParameter_center θ
  obtain ⟨D, hDb, hDi⟩ := exists_slit_normalization a
  let V := slitParameter a ⁻¹' U
  have hV : IsOpen V := hU.preimage (slitParameter_openEmbedding a).continuous
  let J : V → Radial × UnitAddCircle := slitParameter a ∘ Subtype.val
  have hJ : IsOpenEmbedding J :=
    (slitParameter_openEmbedding a).comp hV.isOpenEmbedding_subtypeVal
  let q := G ∘ J
  have hq : IsOpenEmbedding q := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hc.comp hJ.continuous)
    (fun s t h => hJ.injective (hi s.property t.property h))
    (ho.comp hJ.isOpenMap)
  let E := hq.isEmbedding.toHomeomorph
  let i : V → ℂ := (Subtype.val : slitDomain a → ℂ) ∘ Subtype.val
  have hii : IsOpenEmbedding i :=
    (slitDomain_open a).isOpenEmbedding_subtypeVal.comp hV.isOpenEmbedding_subtypeVal
  let f : range q → ℂ := D ∘ i ∘ E.symm
  have hf : IsOpenEmbedding f :=
    D.isOpenEmbedding.comp (hii.comp E.symm.isOpenEmbedding)
  have hzV : z ∈ V := by
    change slitParameter a z ∈ U
    rwa [hz]
  have hzq : G (CutTopologyCuffCylinder.center, θ) ∈ range q :=
    ⟨⟨z, hzV⟩, congrArg G hz⟩
  have hball (w : range q) : f w ∈ ball (0 : ℂ) 1 :=
    hDb (i (E.symm w)) (E.symm w).val.property
  have he (w : range q) : G (J (E.symm w)) = w.val :=
    congrArg Subtype.val (E.apply_symm_apply w)
  have hheight (w : range q) : 4 * (f w).im = (J (E.symm w)).1.val :=
    hDi (i (E.symm w))
  have htrace (w : range q) : w.val ∈ P ↔ f w ∈ range (Path.segment (-1 : ℂ) 1) := by
    calc
      w.val ∈ P ↔ (J (E.symm w)).1.val = 0 := by
        rw [← he w]
        exact hmark _ (E.symm w).property
      _ ↔ (f w).im = 0 := by
        constructor <;> intro h <;> linarith only [h, hheight w]
      _ ↔ f w ∈ range (Path.segment (-1 : ℂ) 1) := by
        rw [← real_diameter_range]
        exact im_eq_zero_iff_mem_realDiameter ⟨f w, ball_subset_closedBall (hball w)⟩
  have hfB : range f ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨w, rfl⟩
    exact hball w
  have hneg : (-1 : ℂ) ∈ Rim := mem_sphere_zero_iff_norm.mpr (by norm_num [norm_neg])
  have hpos : (1 : ℂ) ∈ Rim := mem_sphere_zero_iff_norm.mpr (by norm_num)
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  rcases hside with hside | hside
  · refine ⟨range q, f, -1, 1, Complex.imCLM, 0, Complex.I, hq.isOpen_range,
      hzq, hf, hfB, hneg, hpos, hne, by simp, by simp, by simp, htrace, ?_⟩
    intro w hw
    have hh : (J (E.symm w)).1.val ≤ 0 :=
      hside (J (E.symm w)) (E.symm w).property ((he w).symm ▸ hw)
    rw [← hheight w] at hh
    change (f w).im ≤ 0
    linarith only [hh]
  · refine ⟨range q, f, -1, 1, -Complex.imCLM, 0, -Complex.I, hq.isOpen_range,
      hzq, hf, hfB, hneg, hpos, hne, by simp, by simp, by simp, htrace, ?_⟩
    intro w hw
    have hh : 0 ≤ (J (E.symm w)).1.val :=
      hside (J (E.symm w)) (E.symm w).property ((he w).symm ▸ hw)
    rw [← hheight w] at hh
    change -(f w).im ≤ 0
    linarith only [hh]

end Bolza.G4TorusSidesOneSidedSlit
