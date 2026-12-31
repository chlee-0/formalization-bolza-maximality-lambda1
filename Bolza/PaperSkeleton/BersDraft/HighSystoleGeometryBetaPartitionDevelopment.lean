/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionBanks
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
import Bolza.PaperSkeleton.Straightening.SimpleGeodesics

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionDevelopment

open Set Model Geodesics ClosedGeodesics ClosedGeodesicsHomotopy
open Straightening.Carriers Straightening.AxisTranslations Straightening.SimpleGeodesics
open Straightening.CrosscutLift
open HighSystoleGeometryBetaDiskBanks HighSystoleGeometryBetaPartitionBanks
open scoped UpperHalfPlane

private theorem power_preserves_axis {X : Surface} {g : X.group} (n : ℤ) :
    ((g ^ n : X.group) : ℍ ≃ᵢ ℍ) '' carrier g = carrier g :=
  Straightening.Stabilizer.stabilizes_of_commutes ((Commute.refl g).zpow_left n)

/-- Develop the embedded partition loop with the same primitive deck
element as the tightened geodesic. The two anchor lifts are on one
bank of every translated trace whose corresponding geodesic wall is
distinct from the selected axis. -/
theorem exists_partition_development {X : Surface} (β : SimpleGeodesic X)
    {x y : X.carrier} (p : Path x x)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) (hf : FreeHomotopic X p β.path)
    (hc : IsPreconnected (range p)ᶜ) (hy : y ∉ range p) :
    ∃ (g : X.group) (A : AxisData X g) (G : C(ℝ, ℍ))
      (B : RootTraceBanks A G) (z : Bool → ℍ),
      Primitive g ∧ Represents X g β.path ∧ β.length = translationLength X g ∧
      (∀ t : unitInterval, X.projection (G (t : ℝ)) = p t) ∧
      (∀ t, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) ∧
      Function.Injective G ∧
      (∀ b, X.projection (z b) = y) ∧ (∀ b, z b ∈ B.split.bank b) ∧
      ∀ k : X.group, (k : ℍ ≃ᵢ ℍ) '' carrier g ≠ carrier g →
        ∃ d, ∀ b, z b ∈ (k : ℍ ≃ᵢ ℍ) '' B.split.bank d := by
  obtain ⟨g, hg, _, hβ, hl⟩ := simpleGeodesic_class X β
  have hrep : Represents X g p :=
    (represents_iff_freeHomotopic X g hg.1 β.path p hβ).mpr (ContinuousMap.HomotopicWith.symm hf)
  obtain ⟨G, hproj, hG⟩ := exists_equivariant_lift p hrep
  have hi := injective_equivariant_lift p hp hg.1 G hproj hG
  obtain ⟨A⟩ := axisData_nonempty X g hg.1
  obtain ⟨B⟩ := exists_open_trace_banks A G hi hG
  obtain ⟨z, hz, hb, ho⟩ := exists_partition_bank_anchors p hp hc hy G hproj hG B.split
  refine ⟨g, A, G, B, z, hg, hβ, hl, hproj, hG, hi, hz, hb, fun k hk => ho k ?_⟩
  intro he
  have hm : (((k : ℍ ≃ᵢ ℍ) '' range G) ∩ range G).Nonempty := by
    rw [he]
    exact ⟨G 0, mem_range_self 0, mem_range_self 0⟩
  obtain ⟨w, hw, hw'⟩ := hm
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hw
  obtain ⟨t, ht⟩ := hw'
  obtain ⟨n, rfl⟩ := deck_eq_zpow_of_lift_eq p hp G hproj hG k (hs.trans ht.symm)
  exact hk (power_preserves_axis n)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionDevelopment
