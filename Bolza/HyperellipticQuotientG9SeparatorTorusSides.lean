/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorCrossingPair
public import Bolza.HyperellipticQuotientG9SeparatorSideTransport
public import Bolza.HyperellipticQuotientG9SeparatorAnnularObstruction
public import Bolza.ThetaFamily.Dumbbell.Topology

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorTorusSides

open Set Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics Bolza.PaperSkeleton.Theta
open HyperellipticQuotientG9SeparatorCrossingPair HyperellipticQuotientG9SeparatorSideTransport
open HyperellipticQuotientG9SeparatorAnnularObstruction
open Bolza.ThetaFamily.Dumbbell.Quotient (incl)

variable {X : GenusTwo}

/-- Use the same torus model as the geometry supplier. -/
def TorusModel (A : Set X.val.carrier) : Prop :=
  ∃ (l : Lengths) (t : Triple) (bank : Bool), Nonempty (A ≃ₜ range (incl l t bank))

/-- This data concerns the complement of a trace, before or after
straightening. -/
structure TorusSides (K : Set X.val.carrier) where
  anchor : Bool → X.val.carrier
  off : ∀ b, anchor b ∈ Kᶜ
  distinct : connectedComponentIn Kᶜ (anchor false) ≠ connectedComponentIn Kᶜ (anchor true)
  cover : connectedComponentIn Kᶜ (anchor false) ∪ connectedComponentIn Kᶜ (anchor true) = Kᶜ
  torus : ∀ b, TorusModel (X := X) (closure (connectedComponentIn Kᶜ (anchor b)))

/-- The open surface-topology step inside a torus: choose a compact
regular neighborhood of a spine avoiding the specified compact set
and parametrize the resulting annular exterior. The statement records
the annulus containing that compact set. -/
def AnnularRemainder (X : GenusTwo) : Prop :=
  ∀ (ξ : SimpleGeodesic X.val) (x : X.val.carrier) (P : CrossingPair X) (B : Set X.val.carrier),
    let U := connectedComponentIn (range ξ.path)ᶜ x
    TorusModel (X := X) (closure U) → P.trace ⊆ U → IsCompact B → B ⊆ U →
    Disjoint P.trace B → ∃ A : Set X.val.carrier,
      B ⊆ A ∧ A ⊆ closure U ∧ Disjoint P.trace A ∧
        Nonempty (unitInterval × UnitAddCircle ≃ₜ A)

def TorusSides.transport {K L : Set X.val.carrier} (D : TorusSides (X := X) K)
    (E : X.val.carrier ≃ₜ X.val.carrier) (he : E '' K = L) : TorusSides (X := X) L where
  anchor b := E (D.anchor b)
  off b := by
    have hc : E '' Kᶜ = Lᶜ := by rw [image_compl_eq E.bijective, he]
    exact hc ▸ mem_image_of_mem E (D.off b)
  distinct := different_complement_components E he (D.off false) (D.off true) D.distinct
  cover := by
    rw [← image_complement_component E he (D.off false),
      ← image_complement_component E he (D.off true), ← image_union, D.cover,
      image_compl_eq E.bijective, he]
  torus b := by
    obtain ⟨l, t, bank, ⟨H⟩⟩ := D.torus b
    exact ⟨l, t, bank, ⟨(closure_component_homeomorph E he (D.off b)).symm.trans H⟩⟩

theorem TorusSides.separates {K : Set X.val.carrier} (D : TorusSides (X := X) K) :
    ¬ IsPreconnected Kᶜ := by
  intro hc
  exact D.distinct (connectedComponentIn_eq
    (hc.subset_connectedComponentIn (D.off false) Subset.rfl (D.off true)))

/-- Two disjoint crossing pairs in the complement lie on different
sides. A common torus side would put the second pair in the annular
exterior of a neighborhood of the first pair. -/
theorem distinct_components_of_remainder (ξ : SimpleGeodesic X.val) (P Q : CrossingPair X)
    (D : TorusSides (X := X) (range ξ.path)) (hrem : AnnularRemainder X)
    (hPQ : Disjoint P.trace Q.trace)
    (hP : Disjoint (range ξ.path) P.trace) (hQ : Disjoint (range ξ.path) Q.trace) :
    connectedComponentIn (range ξ.path)ᶜ P.center ≠
      connectedComponentIn (range ξ.path)ᶜ Q.center := by
  intro he
  have hp : P.center ∈ (range ξ.path)ᶜ :=
    fun h => disjoint_left.mp hP h (Or.inl P.center_mem.1)
  have hmodel : TorusModel (X := X) (closure (connectedComponentIn (range ξ.path)ᶜ P.center)) := by
    have hm := D.cover.symm ▸ hp
    rcases hm with h | h
    · rw [← connectedComponentIn_eq h]
      exact D.torus false
    · rw [← connectedComponentIn_eq h]
      exact D.torus true
  obtain ⟨A, hA, _, _, ⟨E⟩⟩ := hrem ξ P.center P Q.trace hmodel
    (P.subset_component ξ hP) Q.isCompact_trace (he.symm ▸ Q.subset_component ξ hQ) hPQ
  exact crossing_pair_not_in_annulus Q.first Q.second Q.center_mem Q.traces_ne E hA

end Bolza.HyperellipticQuotientG9SeparatorTorusSides
