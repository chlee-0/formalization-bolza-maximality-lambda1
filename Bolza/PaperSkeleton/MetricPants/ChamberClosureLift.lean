/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.SeamChamberOrbits

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ChamberClosureLift

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.LiftedSides MetricPants.CutPieceCover
open MetricPants.SeamLiftData MetricPants.ActualLiftedSeamChambers
open MetricPants.SeamComplementCover MetricPants.SeamChamberOrbits
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}

/-- A compact simply connected projected closure can be lifted from any
point of the chamber. Uniqueness of lifts identifies the section on the
whole chamber, and compactness extends this identification to its frontier. -/
theorem cutProject_injOn_chamberClosure (S : Fin 3 → SeamLift A b z)
    (u : closure (piece X.val (D.side b) z)) (hu : u.val ∈ liftedCutDomain S)
    (hcompact : IsCompact (closure (projects D b z (chamber S u.val))))
    [SimplyConnectedSpace (closure (projects D b z (chamber S u.val)))]
    [LocallyPathConnectedSpace (closure (projects D b z (chamber S u.val)))] :
    InjOn (cutProject X.val (piece X.val (D.side b) z))
      (Subtype.val ⁻¹' closure (chamber S u.val)) := by
  let C := piece X.val (D.side b) z
  let Ω := chamber S u.val
  let V := closure (projects D b z Ω)
  let p := cutProject X.val C
  let cov := cutProject_covering X.val C
  let incl : C(V, BaseCut D b z) := ⟨Subtype.val, continuous_subtypeVal⟩
  have huΩ : u.val ∈ Ω := mem_connectedComponentIn hu
  have hsub : Ω ⊆ closure C := fun x h => subset_closure (connectedComponentIn_subset _ _ h).1
  let u₀ : Ω := ⟨u.val, huΩ⟩
  let g : C(Ω, closure C) :=
    ⟨fun x => ⟨x.val, hsub x.property⟩, continuous_subtypeVal.subtype_mk _⟩
  let r : C(Ω, V) := ⟨fun x => ⟨p (g x), subset_closure ⟨g x, x.property, rfl⟩⟩,
    ((cutProject_continuous X.val C).comp g.continuous).subtype_mk _⟩
  haveI chamberPreconnected : PreconnectedSpace Ω :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  obtain ⟨F, ⟨hF₀, hFp⟩, _⟩ := cov.existsUnique_continuousMap_lifts incl (r u₀) u rfl
  have hsection (v : V) : p (F v) = v.val := congrFun hFp v
  have hFg : F ∘ r = g := by
    refine cov.eq_of_comp_eq (F.continuous.comp r.continuous) g.continuous ?_ u₀ hF₀
    funext x
    exact hsection (r x)
  have hclosed : IsClosed (range fun v : V => (F v).val) := by
    letI compactV : CompactSpace V := isCompact_iff_compactSpace.mp hcompact
    exact (isCompact_range (continuous_subtypeVal.comp F.continuous)).isClosed
  have hΩ : closure Ω ⊆ range fun v : V => (F v).val := by
    refine closure_minimal ?_ hclosed
    intro x hx
    refine ⟨r ⟨x, hx⟩, ?_⟩
    exact congrArg (fun v : closure C => v.val) (congrFun hFg ⟨x, hx⟩)
  intro x hx y hy hxy
  obtain ⟨v, hv⟩ := hΩ hx
  obtain ⟨w, hw⟩ := hΩ hy
  have hx' : F v = x := Subtype.ext hv
  have hy' : F w = y := Subtype.ext hw
  have h : p (F v) = p (F w) := by rw [hx', hy']; exact hxy
  have he : v = w := Subtype.ext ((hsection v).symm.trans (h.trans (hsection w)))
  exact hx'.symm.trans ((congrArg F he).trans hy')

end Bolza.PaperSkeleton.MetricPants.ChamberClosureLift
