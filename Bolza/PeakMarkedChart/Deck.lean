/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.IsometricLift
public import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakMarkedChart.Deck

open PaperSkeleton.Model PaperSkeleton.ClosedGeodesics PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.IsometricLift PaperSkeleton.Straightening.Simplicity
open PaperSkeleton.Straightening.AxisTranslations
open scoped UpperHalfPlane Topology

/-- A lift of the marking to the two actual native covers. -/
structure Lift {X Y : Surface} (e : X.carrier ≃ₜ Y.carrier) where
  map : ℍ ≃ₜ ℍ
  projects : ∀ z, Y.projection (map z) = e (X.projection z)

theorem exists_lift {X Y : Surface} (e : X.carrier ≃ₜ Y.carrier) : Nonempty (Lift e) := by
  obtain ⟨w, hw⟩ := projection_surjective Y (e (X.projection UpperHalfPlane.I))
  obtain ⟨F, _, hF, _⟩ := exists_liftHomeomorph X Y e UpperHalfPlane.I w hw.symm
  exact ⟨⟨F, hF⟩⟩

theorem exists_deck_for_lift {X Y : Surface} {e : X.carrier ≃ₜ Y.carrier}
    (F : Lift e) (g : X.group) :
    ∃ d : Y.group, ∀ z, (d : ℍ ≃ᵢ ℍ) (F.map z) = F.map ((g : ℍ ≃ᵢ ℍ) z) := by
  let a := UpperHalfPlane.I
  have hfiber (z : ℍ) : Y.projection (F.map z) = Y.projection (F.map ((g : ℍ ≃ᵢ ℍ) z)) := by
    rw [F.projects, F.projects, projection_invariant X g]
  obtain ⟨d, hd⟩ := (projection_eq_iff_deck Y _ _).mp (hfiber a)
  refine ⟨d, congrFun ((projection_covering Y).eq_of_comp_eq
    (g₁ := fun z => (d : ℍ ≃ᵢ ℍ) (F.map z))
    (g₂ := fun z => F.map ((g : ℍ ≃ᵢ ℍ) z))
    ((d : ℍ ≃ᵢ ℍ).continuous.comp F.map.continuous)
    (F.map.continuous.comp (g : ℍ ≃ᵢ ℍ).continuous) ?_ a hd)⟩
  funext z
  exact (projection_invariant Y d (F.map z)).trans (hfiber z)

theorem chosen_deck_equivariant {X Y : Surface} {e : X.carrier ≃ₜ Y.carrier}
    (F : Lift e) (g : X.group) (z : ℍ) :
    ((Classical.choose (exists_deck_for_lift F g) : Y.group) : ℍ ≃ᵢ ℍ) (F.map z) =
      F.map ((g : ℍ ≃ᵢ ℍ) z) :=
  Classical.choose_spec (exists_deck_for_lift F g) z

/-- Conjugation by the lifted marking, expressed in the two native deck groups. -/
def deckMap {X Y : Surface} {e : X.carrier ≃ₜ Y.carrier} (F : Lift e) :
    X.group →* Y.group where
  toFun g := Classical.choose (exists_deck_for_lift F g)
  map_one' := by
    apply deck_eval_injective Y (F.map UpperHalfPlane.I)
    exact chosen_deck_equivariant F 1 UpperHalfPlane.I
  map_mul' g h := by
    let z := UpperHalfPlane.I
    apply deck_eval_injective Y (F.map z)
    calc
      _ = F.map ((g : ℍ ≃ᵢ ℍ) ((h : ℍ ≃ᵢ ℍ) z)) :=
        chosen_deck_equivariant F (g * h) z
      _ = _ :=
        (chosen_deck_equivariant F g ((h : ℍ ≃ᵢ ℍ) z)).symm.trans
          (congrArg ((Classical.choose (exists_deck_for_lift F g) : Y.group) : ℍ ≃ᵢ ℍ)
            (chosen_deck_equivariant F h z).symm)

theorem map_represents {X Y : Surface} {e : X.carrier ≃ₜ Y.carrier} (F : Lift e)
    {g : X.group} {x : X.carrier} {p : Path x x} (hp : Represents X g p) :
    Represents Y (deckMap F g) (p.map e.continuous) := by
  obtain ⟨G, hG, hend⟩ := hp
  refine ⟨⟨F.map ∘ G, F.map.continuous.comp G.continuous⟩, ?_, ?_⟩
  · funext s
    exact (F.projects (G s)).trans (congrArg e (congrFun hG s))
  · change F.map (G 1) = (deckMap F g : ℍ ≃ᵢ ℍ) (F.map (G 0))
    rw [hend]
    exact (chosen_deck_equivariant F g (G 0)).symm

end Bolza.PeakMarkedChart.Deck
