/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakMarkedChart.AnnularSlit
public import Bolza.HyperellipticQuotientG9SeparatorNeighborhood
import Bolza.PaperSkeleton.BersDraft.CutTopologyAngularLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakMarkedChart.G5ExteriorSlit

open Set Topology Function PaperSkeleton.Model
open HyperellipticQuotientG9SeparatorNeighborhood
open HyperellipticQuotientG9SeparatorCrossingPair
open PeakMarkedChart.AnnularSlit (side)
open PaperSkeleton.BersDraft.CutTopologyAngularLift
open scoped unitInterval

private theorem embedded_circle_surjective (a : C(unitInterval, UnitAddCircle))
    (hclose : a 1 = a 0) (hinj : InjOn a {t | (t : ℝ) < 1}) : Surjective a := by
  obtain ⟨f, n, hf, he, hn⟩ := exists_unit_lift a hclose hinj
  have he' : f 1 = f 0 + 1 ∨ f 0 = f 1 + 1 := by
    rcases hn with rfl | rfl
    · exact Or.inl (by simpa using he)
    · exact Or.inr (by norm_num at he; linarith)
  intro θ
  rcases he' with hend | hend
  · let r := AddCircle.equivIco (1 : ℝ) (f 0) θ
    have hm : r.val ∈ Icc (f 0) (f 1) := ⟨r.property.1, by rw [hend]; exact r.property.2.le⟩
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 f.continuous hm
    exact ⟨t, (hf t).symm.trans ((congrArg (fun s : ℝ => (s : UnitAddCircle)) ht).trans
      AddCircle.coe_equivIco)⟩
  · let r := AddCircle.equivIco (1 : ℝ) (f 1) θ
    have hm : r.val ∈ Icc (f 1) (f 0) := ⟨r.property.1, by rw [hend]; exact r.property.2.le⟩
    obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 f.continuous hm
    exact ⟨t, (hf t).symm.trans ((congrArg (fun s : ℝ => (s : UnitAddCircle)) ht).trans
      AddCircle.coe_equivIco)⟩

private theorem boundary_image {X : Surface} {A : Set X.carrier} {x : X.carrier}
    (E : unitInterval × UnitAddCircle ≃ₜ A) (s : unitInterval)
    (p : Path x x) (hp : range p ⊆ A)
    (hbank : ∀ t, (E.symm ⟨p t, hp (mem_range_self t)⟩).1 = s)
    (hinj : InjOn p {t | (t : ℝ) < 1}) :
    range (fun θ : UnitAddCircle => (E (s, θ)).val) = range p := by
  let a : C(unitInterval, UnitAddCircle) :=
    ⟨fun t => (E.symm ⟨p t, hp (mem_range_self t)⟩).2,
      (E.symm.continuous.comp (p.continuous.subtype_mk _)).snd⟩
  have hea (t : unitInterval) : (E (s, a t)).val = p t := by
    have he : (s, a t) = E.symm ⟨p t, hp (mem_range_self t)⟩ :=
      Prod.ext (hbank t).symm rfl
    rw [he, E.apply_symm_apply]
  have hclose : a 1 = a 0 := by
    apply congrArg (fun z : A => (E.symm z).2)
    exact Subtype.ext (p.target.trans p.source.symm)
  have hai : InjOn a {t | (t : ℝ) < 1} := by
    intro t ht u hu he
    apply hinj ht hu
    rw [← hea t, ← hea u, he]
  have ha := embedded_circle_surjective a hclose hai
  ext z
  constructor
  · rintro ⟨θ, rfl⟩
    obtain ⟨t, rfl⟩ := ha θ
    exact ⟨t, (hea t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨a t, hea t⟩

private theorem end_range {X : Surface} {A : Set X.carrier}
    (E : unitInterval × UnitAddCircle ≃ₜ A) :
    (range (fun t => (E (PeakMarkedChart.AnnularSlit.projection (side 0 t))).val) =
      range (fun θ : UnitAddCircle => (E (0, θ)).val)) ∧
    (range (fun t => (E (PeakMarkedChart.AnnularSlit.projection (side 2 t))).val) =
      range (fun θ : UnitAddCircle => (E (1, θ)).val)) := by
  have h₀ := PeakMarkedChart.AnnularSlit.angle_surjective
  have h₁ : Surjective (PeakMarkedChart.AnnularSlit.angle ∘ unitInterval.symm) :=
    h₀.comp (Function.Involutive.surjective unitInterval.symm_symm)
  exact ⟨h₀.range_comp (fun θ => (E (0, θ)).val),
    h₁.range_comp (fun θ => (E (1, θ)).val)⟩

/-- Cut the actual G5 exterior along the interval over angle zero.
The disk ends are the whole two boundary traces. The remaining
two sides pair with reverse traversal. -/
theorem exists_exterior_slit {X : GenusTwo} {L R : CrossingPair X}
    (N : SpineNeighborhood L) (M : SpineNeighborhood R)
    (hd : Disjoint N.region M.region) (hExterior : AnnularExterior X) :
    let A := (interior N.region ∪ interior M.region)ᶜ
    ∃ f : C(unitInterval × unitInterval, A), Surjective f ∧
      (∀ p q, f p = f q ↔ p.1 = q.1 ∧
        (p.2 = q.2 ∨ (p.2 = 0 ∧ q.2 = 1) ∨ (p.2 = 1 ∧ q.2 = 0))) ∧
      range (fun t => (f (side 0 t)).val) = range N.boundary ∧
      range (fun t => (f (side 2 t)).val) = range M.boundary ∧
      ∀ t, f (side 1 t) = f (side 3 (unitInterval.symm t)) := by
  obtain ⟨E, hN, hM, h₀, h₁⟩ := hExterior L R N M hd
  let f := E.toContinuousMap.comp PeakMarkedChart.AnnularSlit.projection
  refine ⟨f, E.surjective.comp PeakMarkedChart.AnnularSlit.projection_surjective, ?_,
    (end_range E).1.trans (boundary_image E 0 N.boundary hN h₀ N.embedded),
    (end_range E).2.trans (boundary_image E 1 M.boundary hM h₁ M.embedded),
    fun t => congrArg E (PeakMarkedChart.AnnularSlit.seam_pair t)⟩
  intro p q
  exact E.injective.eq_iff.trans (PeakMarkedChart.AnnularSlit.projection_eq_iff p q)

end Bolza.PeakMarkedChart.G5ExteriorSlit
