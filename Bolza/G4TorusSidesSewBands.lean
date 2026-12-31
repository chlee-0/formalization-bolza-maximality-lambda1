/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesAnnulusBank
public import Bolza.G4TorusSidesBandHeight
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesSewBands

open Set Topology G4TorusSidesAnnulusBank G4TorusSidesBandHeight

variable {Y : Type*} [TopologicalSpace Y] {A B : Set Y}

private def lower (x : A) : (A ∪ B : Set Y) := ⟨x.val, Or.inl x.property⟩

private def upper (x : B) : (A ∪ B : Set Y) := ⟨x.val, Or.inr x.property⟩

private def coords (C : unitInterval × UnitAddCircle ≃ₜ A)
    (D : unitInterval × UnitAddCircle ≃ₜ B) (x : (A ∪ B : Set Y)) :
    unitInterval × UnitAddCircle := by
  classical
  exact if hx : x.val ∈ A then
    let u := C.symm ⟨x.val, hx⟩
    (height false u.1, u.2)
  else
    let u := D.symm ⟨x.val, x.property.resolve_left hx⟩
    (height true u.1, u.2)

private theorem coords_lower (C : unitInterval × UnitAddCircle ≃ₜ A)
    (D : unitInterval × UnitAddCircle ≃ₜ B) (u : unitInterval × UnitAddCircle) :
    coords C D (lower (B := B) (C u)) = (height false u.1, u.2) := by
  have h : (lower (B := B) (C u)).val ∈ A := (C u).property
  unfold coords
  rw [dif_pos h]
  change (height false (C.symm (C u)).1, (C.symm (C u)).2) = _
  rw [C.symm_apply_apply]

private theorem coords_upper (C : unitInterval × UnitAddCircle ≃ₜ A)
    (D : unitInterval × UnitAddCircle ≃ₜ B)
    (hB : A ∩ B = level D 0)
    (hm : ∀ θ : UnitAddCircle, (C (1, θ)).val = (D (0, θ)).val)
    (u : unitInterval × UnitAddCircle) :
    coords C D (upper (A := A) (D u)) = (height true u.1, u.2) := by
  by_cases ha : (D u).val ∈ A
  · have hb : (D u).val ∈ level D 0 := by
      rw [← hB]
      exact ⟨ha, (D u).property⟩
    have h₀ := (mem_level_iff D 0 (D u)).mp hb
    rw [D.symm_apply_apply] at h₀
    have hu : u = (0, u.2) := Prod.ext h₀ rfl
    have he : upper (A := A) (D u) = lower (B := B) (C (1, u.2)) :=
      Subtype.ext ((congrArg (fun v => (D v).val) hu).trans (hm u.2).symm)
    rw [he, coords_lower, h₀, (height_join_iff 1 0).mpr ⟨rfl, rfl⟩]
  · have h : (upper (A := A) (D u)).val ∉ A := ha
    unfold coords
    rw [dif_neg h]
    change (height true (D.symm (D u)).1, (D.symm (D u)).2) = _
    rw [D.symm_apply_apply]

private theorem coords_continuous (C : unitInterval × UnitAddCircle ≃ₜ A)
    (D : unitInterval × UnitAddCircle ≃ₜ B) (hA : IsClosed A) (hB : IsClosed B)
    (hr : A ∩ B = level D 0)
    (hm : ∀ θ : UnitAddCircle, (C (1, θ)).val = (D (0, θ)).val) :
    Continuous (coords C D) := by
  let L := (Subtype.val : (A ∪ B : Set Y) → Y) ⁻¹' A
  let R := (Subtype.val : (A ∪ B : Set Y) → Y) ⁻¹' B
  have hL : ContinuousOn (coords C D) L := by
    apply continuousOn_iff_continuous_restrict.mpr
    let f : L → A := fun x => ⟨x.val.val, x.property⟩
    have hf : Continuous f :=
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    have hg := C.symm.continuous.comp hf
    refine (((height_continuous false).comp hg.fst).prodMk hg.snd).congr ?_
    intro x
    have he : x.val = lower (B := B) (C (C.symm (f x))) :=
      Subtype.ext (congrArg Subtype.val (C.apply_symm_apply (f x))).symm
    change _ = coords C D x.val
    exact ((congrArg (coords C D) he).trans (coords_lower C D (C.symm (f x)))).symm
  have hR : ContinuousOn (coords C D) R := by
    apply continuousOn_iff_continuous_restrict.mpr
    let f : R → B := fun x => ⟨x.val.val, x.property⟩
    have hf : Continuous f :=
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    have hg := D.symm.continuous.comp hf
    refine (((height_continuous true).comp hg.fst).prodMk hg.snd).congr ?_
    intro x
    have he : x.val = upper (A := A) (D (D.symm (f x))) :=
      Subtype.ext (congrArg Subtype.val (D.apply_symm_apply (f x))).symm
    change _ = coords C D x.val
    exact ((congrArg (coords C D) he).trans (coords_upper C D hr hm (D.symm (f x)))).symm
  have hcover : L ∪ R = univ := eq_univ_of_forall fun x => x.property
  have h := hL.union_of_isClosed hR (hA.preimage continuous_subtypeVal)
    (hB.preimage continuous_subtypeVal)
  rw [hcover] at h
  exact continuousOn_univ.mp h

private theorem coords_bijective (C : unitInterval × UnitAddCircle ≃ₜ A)
    (D : unitInterval × UnitAddCircle ≃ₜ B) (hB : A ∩ B = level D 0)
    (hm : ∀ θ : UnitAddCircle, (C (1, θ)).val = (D (0, θ)).val) :
    Function.Bijective (coords C D) := by
  have hcases (x : (A ∪ B : Set Y)) :
      (∃ u, x = lower (B := B) (C u)) ∨ (∃ v, x = upper (A := A) (D v)) := by
    rcases x.property with h | h
    · let a : A := ⟨x.val, h⟩
      exact Or.inl ⟨C.symm a, Subtype.ext (congrArg Subtype.val (C.apply_symm_apply a)).symm⟩
    · let b : B := ⟨x.val, h⟩
      exact Or.inr ⟨D.symm b, Subtype.ext (congrArg Subtype.val (D.apply_symm_apply b)).symm⟩
  have mixed (u v : unitInterval × UnitAddCircle)
      (h : coords C D (lower (B := B) (C u)) = coords C D (upper (A := A) (D v))) :
      lower (B := B) (C u) = upper (A := A) (D v) := by
    rw [coords_lower, coords_upper C D hB hm] at h
    obtain ⟨h₁, h₀⟩ := (height_join_iff u.1 v.1).mp (congrArg Prod.fst h)
    have ha := congrArg Prod.snd h
    have hu : u = (1, u.2) := Prod.ext h₁ rfl
    have hv : v = (0, u.2) := Prod.ext h₀ ha.symm
    apply Subtype.ext
    change (C u).val = (D v).val
    rw [hu, hv]
    exact hm u.2
  constructor
  · intro x y h
    rcases hcases x with ⟨u, rfl⟩ | ⟨u, rfl⟩
    all_goals rcases hcases y with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [coords_lower, coords_lower] at h
      have hθ := congrArg Prod.snd h
      have he : u = v := Prod.ext (height_injective false (congrArg Prod.fst h)) hθ
      rw [he]
    · exact mixed u v h
    · exact (mixed v u h.symm).symm
    · rw [coords_upper C D hB hm, coords_upper C D hB hm] at h
      have hθ := congrArg Prod.snd h
      have he : u = v := Prod.ext (height_injective true (congrArg Prod.fst h)) hθ
      rw [he]
  · rintro ⟨r, θ⟩
    obtain ⟨side, t, rfl⟩ := height_cover r
    cases side
    · exact ⟨lower (C (t, θ)), coords_lower C D (t, θ)⟩
    · exact ⟨upper (D (t, θ)), coords_upper C D hB hm (t, θ)⟩

/-- Join two closed bands along their common end. The seam chart may use
different angles on the two pieces. Each full level survives the sewing. -/
theorem sew_bands [T2Space Y] (C : unitInterval × UnitAddCircle ≃ₜ A)
    (D : unitInterval × UnitAddCircle ≃ₜ B)
    (hA : A ∩ B = level C 1) (hB : A ∩ B = level D 0) :
    ∃ E : unitInterval × UnitAddCircle ≃ₜ (A ∪ B : Set Y),
      (∀ t, level E (height false t) = level C t) ∧
      ∀ t, level E (height true t) = level D t := by
  obtain ⟨F, hm, hf⟩ := exists_matched_chart C D (hA.symm.trans hB)
  have hr : A ∩ B = level F 0 := hB.trans (hf 0).symm
  letI positiveCirclePeriod : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hc (S : Set Y) (G : unitInterval × UnitAddCircle ≃ₜ S) : IsCompact S := by
    have he : range ((Subtype.val : S → Y) ∘ G) = S := by
      rw [G.surjective.range_comp, Subtype.range_val]
    rw [← he]
    exact isCompact_range (continuous_subtypeVal.comp G.continuous)
  letI compactUnion : CompactSpace (A ∪ B : Set Y) :=
    isCompact_iff_compactSpace.mp ((hc A C).union (hc B F))
  have H := coords_continuous C F (hc A C).isClosed (hc B F).isClosed hr hm
  let e := (Equiv.ofBijective (coords C F) (coords_bijective C F hr hm)).toHomeomorphOfContinuousClosed
    H H.isClosedMap
  have hl (t : unitInterval) (θ : UnitAddCircle) :
      e.symm (height false t, θ) = lower (C (t, θ)) :=
    e.injective ((e.apply_symm_apply _).trans (coords_lower C F (t, θ)).symm)
  have hu (t : unitInterval) (θ : UnitAddCircle) :
      e.symm (height true t, θ) = upper (F (t, θ)) :=
    e.injective ((e.apply_symm_apply _).trans (coords_upper C F hr hm (t, θ)).symm)
  refine ⟨e.symm, fun t => ?_, fun t => ?_⟩
  · exact congrArg range (funext fun θ => congrArg Subtype.val (hl t θ))
  · exact (congrArg range (funext fun θ => congrArg Subtype.val (hu t θ))).trans (hf t)

end Bolza.G4TorusSidesSewBands
