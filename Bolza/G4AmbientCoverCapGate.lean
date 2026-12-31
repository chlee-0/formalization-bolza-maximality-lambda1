/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusTransverseGerm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverCapGate

open Set Topology PaperSkeleton.Model
open G4AnnulusTransverseGerm (exists_transverse_trace_arc)

/-- The complement used for cap access is open in the plane even
when the pulled-back trace is only closed relative to the chart. -/
theorem isOpen_cap_complement {Y : Type*} [TopologicalSpace Y]
    {O W : Set ℂ} (hO : IsOpen O) (hW : IsOpen W) (hWO : W ⊆ O)
    (F : O → Y) (hF : Continuous F) {P : Set Y} (hP : IsClosed P) :
    IsOpen (W \ (Subtype.val : O → ℂ) '' (F ⁻¹' P)) := by
  let j : O → ℂ := Subtype.val
  have he : W \ j '' (F ⁻¹' P) = W ∩ (j '' (F ⁻¹' Pᶜ)) := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, ⟨⟨z, hWO hz.1⟩, fun hp => hz.2 ⟨⟨z, hWO hz.1⟩, hp, rfl⟩, rfl⟩⟩
    · rintro ⟨hz, w, hw, rfl⟩
      refine ⟨hz, ?_⟩
      rintro ⟨v, hv, he⟩
      have hvw : v = w := Subtype.ext he
      change F w ∉ P at hw
      change F v ∈ P at hv
      rw [hvw] at hv
      exact hw hv
  change IsOpen (W \ j '' (F ⁻¹' P))
  rw [he]
  exact hW.inter (hO.isOpenEmbedding_subtypeVal.isOpenMap _
    (hP.isOpen_compl.preimage hF))

/-- An actual moving point in an open cap band admits a short gate
in that band. The gate meets the entire moving trace exactly once. -/
theorem exists_cap_gate {X : Surface} {x : X.carrier}
    (p : Path x x) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    {O W : Set ℂ} (F : O → X.carrier) (hF : IsOpenEmbedding F)
    (hW : IsOpen W) {z : O} (hzW : z.val ∈ W) (hz : F z ∈ range p) :
    ∃ (a b : ℂ) (r : Path a b) (m : unitInterval),
      Function.Injective r ∧ range r ⊆ W ∩ O ∧
      m ∈ Ioo (0 : unitInterval) 1 ∧ r m = z.val ∧
      ∀ t, r t ∈ (Subtype.val : O → ℂ) '' (F ⁻¹' range p) ↔ t = m := by
  let V := (Subtype.val : O → ℂ) ⁻¹' W
  have hV : IsOpen V := hW.preimage continuous_subtypeVal
  obtain ⟨a, b, q, m, hqi, hqV, hm, hqz, hqP⟩ := exists_transverse_trace_arc
    p hp hz (hF.isOpenMap V hV) (mem_image_of_mem F hzW)
  let E := hF.isEmbedding.toHomeomorph
  let f (t : unitInterval) : range F := ⟨q t, image_subset_range F V (hqV (mem_range_self t))⟩
  let g (t : unitInterval) : O := E.symm (f t)
  have hf : Continuous f := q.continuous.subtype_mk _
  have hread (t : unitInterval) : F (g t) = q t :=
    congrArg Subtype.val (E.apply_symm_apply (f t))
  let r : Path (g 0).val (g 1).val :=
    ⟨⟨fun t => (g t).val, continuous_subtypeVal.comp (E.symm.continuous.comp hf)⟩, rfl, rfl⟩
  refine ⟨_, _, r, m, ?_, ?_, hm, ?_, ?_⟩
  · intro s t he
    exact hqi ((hread s).symm.trans ((congrArg F (Subtype.ext he)).trans (hread t)))
  · rintro _ ⟨t, rfl⟩
    obtain ⟨w, hw, he⟩ := hqV (mem_range_self t)
    have hwg : w = g t := hF.injective (he.trans (hread t).symm)
    change w.val ∈ W at hw
    rw [hwg] at hw
    change (g t).val ∈ W ∩ O
    exact ⟨hw, (g t).property⟩
  · exact congrArg Subtype.val (hF.injective ((hread m).trans hqz))
  · intro t
    constructor
    · rintro ⟨w, hw, he⟩
      have hwg : w = g t := Subtype.ext he
      change F w ∈ range p at hw
      rw [hwg, hread t] at hw
      exact (hqP t).mp hw
    · intro ht
      have hmem : F (g t) ∈ range p := by
        rw [hread t]
        exact (hqP t).mpr ht
      exact ⟨g t, hmem, rfl⟩

end Bolza.G4AmbientCoverCapGate
