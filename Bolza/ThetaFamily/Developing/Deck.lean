/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Developing.GermMotion
public import Bolza.ThetaFamily.Developing.GermCover

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Developing.Deck

open scoped UpperHalfPlane MatrixGroups
open Set Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.Developing.Germs
open ThetaFamily.Developing.GermCover
open ThetaFamily.Developing.GermMotion
open ThinPartUniformizingAction (nativeSL2)
open ThinPartAmbientCharts (LocalDisjoint)

universe u v
variable {X : Type u} [TopologicalSpace X]

/-- The effective group of positive native isometries preserving the projection. -/
def positiveDeck (pr : ℍ → X) : Subgroup (ℍ ≃ᵢ ℍ) where
  carrier := {g | (∃ a : SL(2, ℝ), nativeSL2 a = g) ∧ ∀ z, pr (g z) = pr z}
  one_mem' := ⟨⟨1, nativeSL2.map_one⟩, fun _ => rfl⟩
  mul_mem' := by
    rintro g k ⟨⟨a, ha⟩, hg⟩ ⟨⟨b, hb⟩, hk⟩
    exact ⟨⟨a * b, by rw [nativeSL2.map_mul, ha, hb]⟩,
      fun z => (hg (k z)).trans (hk z)⟩
  inv_mem' := by
    rintro g ⟨⟨a, ha⟩, hg⟩
    refine ⟨⟨a⁻¹, by rw [nativeSL2.map_inv, ha]⟩, fun z => ?_⟩
    exact (hg (g.symm z)).symm.trans (congrArg pr (g.apply_symm_apply z))

theorem mem_positiveDeck {pr : ℍ → X} {g : ℍ ≃ᵢ ℍ} :
    g ∈ positiveDeck pr ↔
      (∃ a : SL(2, ℝ), nativeSL2 a = g) ∧ ∀ z, pr (g z) = pr z := Iff.rfl

/-- Changing the initial coordinate germ acts on the developed plane by
the same positive motion. -/
theorem fiber_eq_iff [T2Space X] [ConnectedSpace X] [CompactSpace X]
    (A : MobiusAtlas.{u, v} X) (F : C(ℍ, Germs A)) (hF : eval A ∘ F = id)
    (z w : ℍ) :
    let pr := base A ∘ F
    pr z = pr w ↔ ∃ g : positiveDeck pr, (g : ℍ ≃ᵢ ℍ) z = w := by
  let pr := base A ∘ F
  change pr z = pr w ↔ _
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_move_of_base_eq A (F z) (F w) h
    have hproject (t : ℍ) : eval A (F t) = t := congrFun hF t
    have haz : nativeSL2 a z = w := by
      calc
        nativeSL2 a z = nativeSL2 a (eval A (F z)) :=
          congrArg (nativeSL2 a) (hproject z).symm
        _ = eval A (move A a (F z)) := (eval_move A a (F z)).symm
        _ = w := (congrArg (eval A) ha).trans (hproject w)
    have hcomp : eval A ∘ (move A a ∘ F) = eval A ∘ (F ∘ nativeSL2 a) := by
      funext t
      change eval A (move A a (F t)) = eval A (F (nativeSL2 a t))
      simp only [eval_move, hproject]
    have he : move A a ∘ F = F ∘ nativeSL2 a :=
      (eval_covering A).eq_of_comp_eq ((continuous_move A a).comp F.continuous)
        (F.continuous.comp (nativeSL2 a).continuous) hcomp z
        (by simpa only [Function.comp_apply, haz] using ha)
    refine ⟨⟨nativeSL2 a, ⟨⟨a, rfl⟩, fun t => ?_⟩⟩, haz⟩
    exact (congrArg (base A) (congrFun he t)).symm
  · rintro ⟨g, hg⟩
    exact ((mem_positiveDeck.mp g.property).2 z).symm.trans (congrArg pr hg)

/-- Distinct deck transformations have disjoint translates of a sufficiently
small neighborhood. -/
theorem positiveDeck_localDisjoint {pr : ℍ → X} (cov : IsCoveringMap pr) :
    LocalDisjoint (positiveDeck pr) := by
  intro z
  obtain ⟨U, hU, hinj⟩ :=
    isLocallyInjective_iff_nhds.mp cov.isLocalHomeomorph.isLocallyInjective z
  refine ⟨U, hU, fun g h => ?_⟩
  obtain ⟨w, ⟨u, hu, rfl⟩, hw⟩ := h
  have hp := (mem_positiveDeck.mp g.property).2
  have hgu : (g : ℍ ≃ᵢ ℍ) u = u := hinj hw hu (hp u)
  have he : (⇑(g : ℍ ≃ᵢ ℍ)) = id :=
    cov.eq_of_comp_eq (g : ℍ ≃ᵢ ℍ).continuous continuous_id (funext hp) u hgu
  apply Subtype.ext
  exact IsometryEquiv.ext fun x => congrFun he x

end Bolza.ThetaFamily.Developing.Deck
