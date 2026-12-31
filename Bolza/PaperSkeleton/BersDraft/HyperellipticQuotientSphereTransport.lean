/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientOpen
public import Bolza.PaperSkeleton.BersDraft.HyperellipticCuffsTransport
import all Bolza.ThetaFamily.DoubleAtlasClosedSewing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereTransport

open PaperSkeleton.Model Hyperelliptic
open HyperellipticCuffsTransport HyperellipticQuotientBasic HyperellipticQuotientOpen
open ThetaFamily.DoubleAtlasClosedSewing

private theorem exists_space_of_conj {X Y : GenusTwo}
    (g : Hyperelliptic X) (h : Hyperelliptic Y) (e : X.val.carrier ≃ₜ Y.val.carrier)
    (he : ∀ p, e (g.ι p) = h.ι (e p)) :
    ∃ E : Space g ≃ₜ Space h, ∀ p, E (project g p) = project h (e p) := by
  refine compare_maps (project_openQuotient g).isQuotientMap
    ((project_openQuotient h).isQuotientMap.comp e.isQuotientMap) ?_
  intro x y
  simp only [project_eq, ← he, e.injective.eq_iff]

private theorem exists_space_ofIsometryEquiv {X Y : GenusTwo}
    (f : @IsometryEquiv X.val.carrier Y.val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val))
    (h : Hyperelliptic Y) :
    ∃ E : Space (ofIsometryEquiv (X := X) f h) ≃ₜ Space h, ∀ p,
      E (project (ofIsometryEquiv (X := X) f h) p) =
        project h (@IsometryEquiv.toEquiv _ _ (intrinsicPseudoMetric X.val)
          (intrinsicPseudoMetric Y.val) f p) := by
  let e : X.val.carrier ≃ₜ Y.val.carrier :=
    @IsometryEquiv.toHomeomorph _ _ (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val) f
  exact exists_space_of_conj (ofIsometryEquiv (X := X) f h) h e (ofIsometryEquiv_conj f h)

/-- The marked isometry descends to the orbit quotients of the conjugate involutions. -/
@[no_expose] def space_ofIsometryEquiv {X Y : GenusTwo}
    (f : @IsometryEquiv X.val.carrier Y.val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val))
    (h : Hyperelliptic Y) : Space (ofIsometryEquiv (X := X) f h) ≃ₜ Space h :=
  (exists_space_ofIsometryEquiv (X := X) f h).choose

theorem space_ofIsometryEquiv_project {X Y : GenusTwo}
    (f : @IsometryEquiv X.val.carrier Y.val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val))
    (h : Hyperelliptic Y) (p : X.val.carrier) :
    space_ofIsometryEquiv (X := X) f h (project (ofIsometryEquiv (X := X) f h) p) =
      project h (@IsometryEquiv.toEquiv _ _ (intrinsicPseudoMetric X.val)
        (intrinsicPseudoMetric Y.val) f p) :=
  (exists_space_ofIsometryEquiv (X := X) f h).choose_spec p

/-- Descend the same chosen isometry as the unmarked involution constructor. -/
@[no_expose] def space_ofIsometric {X Y : GenusTwo}
    (hXY : Isometric X.val Y.val) (h : Hyperelliptic Y) :
    Space (Hyperelliptic.ofIsometric (X := X) hXY h) ≃ₜ Space h := by
  let e : X.val.carrier ≃ₜ Y.val.carrier :=
    @IsometryEquiv.toHomeomorph _ _ (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric Y.val)
      (Classical.choice hXY)
  refine (exists_space_of_conj (Hyperelliptic.ofIsometric (X := X) hXY h) h e ?_).choose
  intro p
  rw [← ofIsometryEquiv_choice_ι (X := X) hXY h]
  exact ofIsometryEquiv_conj (X := X) (Classical.choice hXY) h p

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereTransport
