/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomMinimum
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
import Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization
import Bolza.PaperSkeleton.Straightening.MixedStraightening
import Bolza.PaperSkeleton.Straightening.Disjointness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutBeta

open Set
open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsHomotopy
open PaperSkeleton.BersDraft.FiniteTraces.Realization (path_range_eq_periodic_range)
open PaperSkeleton.Straightening.CrosscutBridge PaperSkeleton.Straightening.AnnulusPrimitivity
open PaperSkeleton.Straightening.Simplicity PaperSkeleton.Straightening.SimpleGeodesics
open PaperSkeleton.Straightening.MixedStraightening PaperSkeleton.Straightening.Disjointness
open TorusTwoHoledGeomMinimum

/-- Choose a topological partition loop with one bank of each cuff on
each side. In the ambient surface both open pieces accumulate on both
original cuffs.
-/
def CrossPartitionLoop : Prop :=
  ∀ (S : GenusTwo) (c₀ α : SimpleGeodesic S.val),
    α ∈ alphaFamily c₀ → IsPreconnected (range c₀.path ∪ range α.path)ᶜ →
    ∃ (x : S.val.carrier) (p : Path x x),
      (¬ p.Homotopic (Path.refl x)) ∧
      InjOn p {t : unitInterval | (t : ℝ) < 1} ∧
      Disjoint (range p) (range c₀.path) ∧ Disjoint (range p) (range α.path) ∧
      (¬ (FreeHomotopic S.val p c₀.path ∨ FreeHomotopic S.val p c₀.path.symm)) ∧
      (¬ (FreeHomotopic S.val p α.path ∨ FreeHomotopic S.val p α.path.symm)) ∧
      ∃ U V : Set S.val.carrier, IsConnected U ∧ IsConnected V ∧
        U ∪ V = ((range c₀.path ∪ range α.path) ∪ range p)ᶜ ∧
        range c₀.path ∪ range α.path ⊆ closure U ∩ closure V

/-- Adding the old cuffs joins the two sides
of the partition loop in the closed surface. -/
theorem preconnected_after_regluing {M : Type*} [TopologicalSpace M]
    {U V T B : Set M} (hU : IsConnected U) (hV : IsConnected V)
    (hcover : U ∪ V = (T ∪ B)ᶜ) (hbank : T ⊆ closure U ∩ closure V)
    (hT : T.Nonempty) (hTB : Disjoint T B) : IsPreconnected Bᶜ := by
  have hu : IsConnected (U ∪ T) := hU.subset_closure
    (fun _ hx => Or.inl hx) (union_subset subset_closure (fun _ hx => (hbank hx).1))
  have hv : IsConnected (V ∪ T) := hV.subset_closure
    (fun _ hx => Or.inl hx) (union_subset subset_closure (fun _ hx => (hbank hx).2))
  obtain ⟨z, hz⟩ := hT
  have hj := IsPreconnected.union z
    (show z ∈ U ∪ T from Or.inr hz) (show z ∈ V ∪ T from Or.inr hz)
    hu.isPreconnected hv.isPreconnected
  have hopen : U ∪ V ⊆ Bᶜ := by
    rw [hcover]
    exact fun _ hx hb => hx (Or.inr hb)
  have hbank' : T ⊆ Bᶜ := fun _ hx hb => Set.disjoint_left.mp hTB hx hb
  have hfull : (U ∪ T) ∪ (V ∪ T) = Bᶜ := by
    refine Subset.antisymm
      (union_subset (union_subset (fun _ hx => hopen (Or.inl hx)) hbank')
        (union_subset (fun _ hx => hopen (Or.inr hx)) hbank')) ?_
    intro y hy
    by_cases ht : y ∈ T
    · exact Or.inl (Or.inr ht)
    · have hc : y ∈ U ∪ V := by
        rw [hcover]
        exact fun h => h.elim ht hy
      exact hc.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
  exact hfull ▸ hj

/-- The ambient-homeomorphism consequence of isotopy of essential
freely homotopic simple curves, specialized to tightening the partition
loop of -/
def EmbeddedStraighteningHomeomorph : Prop :=
  ∀ (S : GenusTwo) (c : SimpleGeodesic S.val) {x : S.val.carrier} (p : Path x x),
    InjOn p {t : unitInterval | (t : ℝ) < 1} → FreeHomotopic S.val p c.path →
    ∃ e : S.val.carrier ≃ₜ S.val.carrier, e '' range p = range c.path

/-- Use one deck representative for the tightened curve. Compare its
lifts separately with each of the two avoided geodesics. -/
theorem straighten_avoiding_pair {S : GenusTwo} (c₀ α : SimpleGeodesic S.val)
    {x : S.val.carrier} (p : Path x x)
    (he : ¬ p.Homotopic (Path.refl x)) (hs : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hd₀ : Disjoint (range p) (range c₀.path)) (hdα : Disjoint (range p) (range α.path))
    (hn₀ : ¬ (FreeHomotopic S.val p c₀.path ∨ FreeHomotopic S.val p c₀.path.symm))
    (hnα : ¬ (FreeHomotopic S.val p α.path ∨ FreeHomotopic S.val p α.path.symm)) :
    ∃ β : SimpleGeodesic S.val, FreeHomotopic S.val p β.path ∧
      Disjoint (range β.path) (range c₀.path) ∧ Disjoint (range β.path) (range α.path) := by
  obtain ⟨g, hrep, hcross⟩ := exists_represents_no_crossing S.val p he hs
  have hg := primitive_of_embedded p he hs hrep
  obtain ⟨β, hβ, hlen⟩ := exists_simpleGeodesic_of_primitive_non_crossing S.val g hg hcross
  have avoids (c : SimpleGeodesic S.val) (hd : Disjoint (range p) (range c.path))
      (hn : ¬ (FreeHomotopic S.val p c.path ∨ FreeHomotopic S.val p c.path.symm)) :
      Disjoint (range β.path) (range c.path) := by
    obtain ⟨k, hk, _, hc, hclen⟩ := simpleGeodesic_class S.val c
    obtain ⟨hm, hcar⟩ :=
      mixed_conditions_of_disjoint_embedded p c.path he c.essential hs c.simple hd hn hrep hc
    have hdis := (simpleGeodesics_disjoint_iff β c hg.1 hk.1 hβ hc hlen hclen).mpr ⟨hcar, hm⟩
    simpa only [← path_range_eq_periodic_range β, ← path_range_eq_periodic_range c] using hdis
  exact ⟨β, (represents_iff_freeHomotopic S.val g hg.1 p β.path hrep).mp hβ,
    avoids c₀ hd₀ hn₀, avoids α hdα hnα⟩

theorem betaFamilyNonempty_of_upstream
    (hLoop : CrossPartitionLoop) (hHomeomorph : EmbeddedStraighteningHomeomorph) :
    BetaFamilyNonempty := by
  intro S c₀ α hd hc
  obtain ⟨x, p, he, hs, hd₀, hdα, hn₀, hnα, U, V, hU, hV, hcover, hbank⟩ :=
    hLoop S c₀ α hd hc
  have hp := preconnected_after_regluing hU hV hcover hbank
    ⟨c₀.path 0, Or.inl (mem_range_self 0)⟩
    (Set.disjoint_left.mpr (fun _ h hc => h.elim
      (fun h₀ => Set.disjoint_left.mp hd₀ hc h₀) (fun hα => Set.disjoint_left.mp hdα hc hα)))
  obtain ⟨β, hβ, hβ₀, hβα⟩ := straighten_avoiding_pair c₀ α p he hs hd₀ hdα hn₀ hnα
  obtain ⟨e, htrace⟩ := hHomeomorph S β p hs hβ
  have hcomplement : e '' (range p)ᶜ = (range β.path)ᶜ := by
    rw [image_compl_eq e.bijective, htrace]
  exact ⟨β, hβ₀, hβα, hcomplement ▸ hp.image e e.continuous.continuousOn⟩

end Bolza.TorusTwoHoledCutBeta
