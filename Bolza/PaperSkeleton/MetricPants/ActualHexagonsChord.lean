/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.IncidentSeamChords
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualHexagonsChord

open Set Topology HyperbolicPolygons.Lines ThinPartNativeHalfspaces
open MetricPants.IncidentSeamChords
open scoped UpperHalfPlane

private theorem pathPoint_inj {p q : ℍ} (hn : p ≠ q) : Function.Injective (pathPoint p q) := by
  intro s t h
  apply Subtype.ext
  by_contra hne
  have he := congrArg coordinates h
  rw [coordinates_pathPoint, coordinates_pathPoint] at he
  have hf := congrArg Prod.fst he
  have hg := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hf hg
  apply hn
  apply coordinates_injective
  apply Prod.ext
  · have hz : (s.val - t.val) * ((coordinates p).1 - (coordinates q).1) = 0 := by
      nlinarith only [hf]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne))
  · have hz : (s.val - t.val) * ((coordinates p).2 - (coordinates q).2) = 0 := by
      nlinarith only [hg]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne))

private theorem range_real_arc (g : unitInterval → ℝ) (hc : Continuous g)
    (hi : Function.Injective g) : range g = uIcc (g 0) (g 1) := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    have h₀ : (0 : unitInterval) ≤ t := t.property.1
    have h₁ : t ≤ (1 : unitInterval) := t.property.2
    rcases hc.strictMono_of_inj_boundedOrder' hi with h | h
    · exact mem_uIcc_of_le (h.monotone h₀) (h.monotone h₁)
    · exact mem_uIcc_of_ge (h.antitone h₁) (h.antitone h₀)
  · intro x hx
    rw [uIcc_eq_union] at hx
    rcases hx with h | h
    · exact intermediate_value_univ 0 1 hc h
    · exact intermediate_value_univ 1 0 hc h

/-- A simple closed arc in a geodesic line is the chord of its endpoints. -/
theorem range_eq_chord (L : GeodesicLine) (g : C(unitInterval, ℍ))
    (hi : Function.Injective g) (hg : ∀ t, g t ∈ L.carrier) :
    range g = range (pathPoint (g 0) (g 1)) := by
  obtain ⟨G, hG, _, hGL, _⟩ := geodesicLine_parametrization L
  let E : ℝ ≃ₜ L.carrier := hG.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hGL)
  let g' : unitInterval → L.carrier := fun t => ⟨g t, hg t⟩
  let p' : unitInterval → L.carrier :=
    fun t => ⟨pathPoint (g 0) (g 1) t, pathPoint_mem_line L (hg 0) (hg 1) t⟩
  have hgi : Function.Injective g' := fun _ _ h => hi (congrArg Subtype.val h)
  have h01 : (0 : unitInterval) ≠ 1 := by
    intro h
    have hreal : (0 : ℝ) = 1 := congrArg Subtype.val h
    exact zero_ne_one hreal
  have hpi : Function.Injective p' := fun _ _ h =>
    pathPoint_inj (hi.ne h01) (congrArg Subtype.val h)
  have hi₀ : g' 0 = p' 0 := Subtype.ext (pathPoint_start _ _).symm
  have hi₁ : g' 1 = p' 1 := Subtype.ext (pathPoint_end _ _).symm
  have hr : range (E.symm ∘ g') = range (E.symm ∘ p') := by
    calc
      _ = uIcc (E.symm (g' 0)) (E.symm (g' 1)) :=
        range_real_arc _ (E.symm.continuous.comp (g.continuous.subtype_mk _))
          (E.symm.injective.comp hgi)
      _ = uIcc (E.symm (p' 0)) (E.symm (p' 1)) :=
        congrArg₂ (fun x y => uIcc (E.symm x) (E.symm y)) hi₀ hi₁
      _ = _ := (range_real_arc _ (E.symm.continuous.comp ((pathPoint_continuous _ _).subtype_mk _))
        (E.symm.injective.comp hpi)).symm
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨v, hv⟩ := hr ▸ (mem_range_self t : (E.symm ∘ g') t ∈ range (E.symm ∘ g'))
    exact ⟨v, congrArg Subtype.val (E.symm.injective hv)⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨v, hv⟩ := hr.symm ▸ (mem_range_self t : (E.symm ∘ p') t ∈ range (E.symm ∘ p'))
    exact ⟨v, congrArg Subtype.val (E.symm.injective hv)⟩

end Bolza.PaperSkeleton.MetricPants.ActualHexagonsChord
