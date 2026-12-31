/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.PairedWindows
public import Bolza.ThetaFamily.Dumbbell.WindowQuotient
public import Bolza.ThetaFamily.DoubleAtlasSewingChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.HalfDiskSewing

open scoped UpperHalfPlane
open Set _root_.Topology
open HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.DoubleAtlasClosedSewing ThetaFamily.DoubleAtlasSewingChart
open ThetaFamily.DoubleAtlasGeometry
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.EndAxes ThetaFamily.Dumbbell.Quotient
open ThetaFamily.Dumbbell.WindowTraces ThetaFamily.Dumbbell.WindowQuotient
open ThetaFamily.Dumbbell.PairedWindows

variable {l : Lengths} {t : Triple} {i : Fin 3} {s r : ℝ}

def pantsWindowIncl (e : Bool) (x : pantsWindow l t i e s r) : sewnWindow l t i s r :=
  windowIncl e (windowHomeomorph e x)

theorem pantsWindowIncl_val (e : Bool) (x : pantsWindow l t i e s r) :
    (pantsWindowIncl e x).val = incl l t (endSide i e) x.val := rfl

private def halfIncl {V S : Set ℍ} (x : ↥(V ∩ S)) : V := ⟨x.val, x.property.1⟩

private theorem halfIncl_closed {V S : Set ℍ} (hS : IsClosed S) :
    IsClosedEmbedding (halfIncl (V := V) (S := S)) := by
  apply closedEmbedding_into hS
  · exact IsEmbedding.subtypeVal
  · ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact u.property.2
    · intro hz
      exact ⟨⟨z.val, z.property, hz⟩, rfl⟩

/-- Sew two closed half-disks in the open quotient window using their
matching boundary coordinates. -/
theorem sew_half_disks {A₀ : EndAxis l i false} {A₁ : EndAxis l i true}
    (D₀ : EndHalf l t i false A₀ s r) (D₁ : EndHalf l t i true A₁ s r)
    (hd : Disjoint (window l t i false s r) (window l t i true s r))
    (L : GeodesicLine) {V : Set ℍ} (hV : IsOpen V)
    (e₀ : ↥(pantsWindow l t i false s r) ≃ₜ ↥(V ∩ L.halfPlane))
    (e₁ : ↥(pantsWindow l t i true s r) ≃ₜ ↥(V ∩ opposite L))
    (hmatch : ∀ (x : pantsWindow l t i false s r) (y : pantsWindow l t i true s r),
      incl l t (endSide i false) x.val = incl l t (endSide i true) y.val ↔
        (e₀ x).val = (e₁ y).val) :
    ∃ f : sewnWindow l t i s r → ℍ, IsOpenEmbedding f ∧
      (∀ x, f (pantsWindowIncl false x) = (e₀ x).val) ∧
      (∀ x, f (pantsWindowIncl true x) = (e₁ x).val) := by
  have hx₀ := (windowIncl_closed D₀ D₁ hd false).comp
    (windowHomeomorph (l := l) (t := t) (i := i) (s := s) (r := r) false).isClosedEmbedding
  have hx₁ := (windowIncl_closed D₀ D₁ hd true).comp
    (windowHomeomorph (l := l) (t := t) (i := i) (s := s) (r := r) true).isClosedEmbedding
  have hx : range (pantsWindowIncl false : pantsWindow l t i false s r → _) ∪
      range (pantsWindowIncl true : pantsWindow l t i true s r → _) = univ := by
    change range (windowIncl false ∘ windowHomeomorph false) ∪
      range (windowIncl true ∘ windowHomeomorph true) = univ
    rw [Function.Surjective.range_comp (windowHomeomorph false).surjective,
      Function.Surjective.range_comp (windowHomeomorph true).surjective]
    exact windowIncl_cover
  have hn : IsClosed L.halfPlane := isClosed_le (score_continuous L) continuous_const
  have hp : IsClosed (opposite L) := isClosed_le continuous_const (score_continuous L)
  let f₀ := halfIncl ∘ e₀
  let f₁ := halfIncl ∘ e₁
  have hy : range f₀ ∪ range f₁ = univ := by
    dsimp only [f₀, f₁]
    rw [Function.Surjective.range_comp e₀.surjective, Function.Surjective.range_comp e₁.surjective]
    apply eq_univ_of_forall
    intro z
    rcases le_total (form (coord z.val) L.outward) 0 with h | h
    · exact Or.inl ⟨⟨z.val, z.property, h⟩, rfl⟩
    · exact Or.inr ⟨⟨z.val, z.property, h⟩, rfl⟩
  have he (x : pantsWindow l t i false s r) (y : pantsWindow l t i true s r) :
      pantsWindowIncl false x = pantsWindowIncl true y ↔ f₀ x = f₁ y := by
    constructor
    · intro hxy
      exact Subtype.ext ((hmatch x y).mp (congrArg Subtype.val hxy))
    · intro hxy
      exact Subtype.ext ((hmatch x y).mpr (congrArg Subtype.val hxy))
  obtain ⟨F, h₀, h₁⟩ := closed_pair_homeomorph hx₀ hx₁
    ((halfIncl_closed hn).comp e₀.isClosedEmbedding)
    ((halfIncl_closed hp).comp e₁.isClosedEmbedding) hx hy he
  exact ⟨Subtype.val ∘ F, hV.isOpenEmbedding_subtypeVal.comp F.isOpenEmbedding,
    fun x => congrArg Subtype.val (h₀ x), fun y => congrArg Subtype.val (h₁ y)⟩

end Bolza.ThetaFamily.Dumbbell.HalfDiskSewing
