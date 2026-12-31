/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeOrbit
public import Bolza.G4AmbientBridgePower
public import Bolza.PaperSkeleton.Straightening.CrosscutLift
import Mathlib.Topology.Connected.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgeAvoidance

open Set Topology
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.ClosedGeodesics
open Bolza.PaperSkeleton.ClosedGeodesicsLoops
open Bolza.PaperSkeleton.Straightening.AxisTranslations
open Bolza.PaperSkeleton.Straightening.CrosscutLift
open Bolza.PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open Bolza.G4AmbientBridgeCylinder
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group} {x : X.carrier}

private theorem range_projection (p : Path x x) (G : ℝ → ℍ)
    (hp : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) :
    range (X.projection ∘ G) = range p := by
  have hper : Function.Periodic (X.projection ∘ G) 1 := by
    intro t
    change X.projection (G (t + 1)) = X.projection (G t)
    rw [hG, projection_invariant]
  apply Subset.antisymm
  · rw [Bolza.PaperSkeleton.Straightening.Simplicity.periodic_range_eq_image_Ico _ hper 0]
    rintro _ ⟨t, ht, rfl⟩
    have ht₁ : t ≤ 1 := by simpa only [zero_add] using ht.2.le
    exact ⟨⟨t, ht.1, ht₁⟩, (hp ⟨t, ht.1, ht₁⟩).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨(t : ℝ), hp t⟩

private theorem translate_misses_trace (a : AxisData X g) (p : Path x x)
    (hsimple : InjOn p {t : unitInterval | (t : ℝ) < 1}) (G : ℝ → ℍ)
    (hp : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (k : X.group) (hk : ¬ ∃ j : ℤ, k = g ^ j) :
    Disjoint (range (fun t => cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G t))))
      (range (cylinderPoint a ∘ G)) := by
  apply disjoint_left.mpr
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  obtain ⟨m, hm⟩ := (cylinderPoint_fibres a _ _).mp ht.symm
  have he : (((g ^ m * k : X.group) : ℍ ≃ᵢ ℍ) (G s)) = G t := hm.symm
  obtain ⟨j, hj⟩ := deck_eq_zpow_of_lift_eq p hsimple G hp hG _ he
  apply hk
  refine ⟨-m + j, ?_⟩
  rw [zpow_add, zpow_neg, ← hj]
  group

private theorem preconnected_stays_interior {K S : Set Cylinder}
    (hc : IsPreconnected S) (hd : Disjoint S (frontier K))
    (hx : (S ∩ interior K).Nonempty) : S ⊆ interior K := by
  have hcover : S ⊆ interior K ∪ (closure K)ᶜ := by
    intro y hy
    by_cases hy' : y ∈ interior K
    · exact Or.inl hy'
    · exact Or.inr (fun h => disjoint_left.mp hd hy ⟨h, hy'⟩)
  have hdis : Disjoint (interior K) (closure K)ᶜ :=
    disjoint_compl_right.mono_left (interior_subset.trans subset_closure)
  rcases hc.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl hdis hcover with h | h
  · exact h
  · obtain ⟨y, hy, hy'⟩ := hx
    exact (disjoint_left.mp hdis hy' (h hy)).elim

/-- A boundary trace with an equivariant embedded lift has no other sheet
running through the interior of a compact region between the selected lifts. -/
theorem interior_misses_trace (a : AxisData X g) (hg : Primitive g) (p : Path x x)
    (hsimple : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (G : C(ℝ, ℍ)) (hp : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    {K B : Set Cylinder} (hK : IsCompact K)
    (hfront : frontier K = range (cylinderPoint a ∘ G) ∪ B)
    (hdis : Disjoint (range p) (cylinderProjection a '' B)) :
    Disjoint (cylinderProjection a '' interior K) (range p) := by
  apply disjoint_left.mpr
  rintro _ ⟨u, hu, rfl⟩ ⟨t, ht⟩
  obtain ⟨z, hz⟩ := (cylinderPoint_openQuotient a).surjective u
  have hpr : X.projection (G (t : ℝ)) = X.projection z := by
    rw [hp t, ht, ← hz, cylinderProjection_point]
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X _ _).mp hpr
  have hnon : ¬ ∃ j : ℤ, k = g ^ j := by
    rintro ⟨j, rfl⟩
    have he : cylinderPoint a z = cylinderPoint a (G (t : ℝ)) :=
      ((cylinderPoint_fibres a _ _).mpr ⟨j, hk.symm⟩).symm
    have hmem : u ∈ frontier K := by
      rw [← hz, he, hfront]
      exact Or.inl (mem_range_self (t : ℝ))
    exact hmem.2 hu
  let F (s : ℝ) := cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G s))
  have hF : Continuous F := (cylinderPoint_openQuotient a).continuous.comp
    ((k : ℍ ≃ᵢ ℍ).continuous.comp G.continuous)
  have hFproj (s : ℝ) : cylinderProjection a (F s) ∈ range p := by
    change cylinderProjection a (cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (G s))) ∈ range p
    rw [cylinderProjection_point, projection_invariant, ← range_projection p G hp hG]
    exact mem_range_self s
  have hFB : Disjoint (range F) B := by
    apply disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ hs
    exact disjoint_left.mp hdis (hFproj s) (mem_image_of_mem _ hs)
  have hstay : range F ⊆ interior K := by
    apply preconnected_stays_interior (isConnected_range hF).isPreconnected
    · rw [hfront, disjoint_union_right]
      exact ⟨translate_misses_trace a p hsimple G hp hG k hnon, hFB⟩
    · refine ⟨u, ⟨(t : ℝ), ?_⟩, hu⟩
      exact (congrArg (cylinderPoint a) hk).trans hz
  have horbit (n : ℤ) : cylinderPoint a (((k * g ^ n : X.group) : ℍ ≃ᵢ ℍ) (G 0)) ∈ K := by
    have he := lift_add_int G hG 0 n
    rw [zero_add] at he
    exact interior_subset (hstay ⟨(n : ℝ), congrArg (fun w => cylinderPoint a ((k : ℍ ≃ᵢ ℍ) w)) he⟩)
  obtain ⟨m, n, hn, hpow⟩ := G4AmbientBridgeOrbit.power_relation_of_compact_orbit a k (G 0) hK horbit
  exact hnon (G4AmbientBridgePower.cyclic_of_power_relation a hg hn hpow)

end Bolza.G4AmbientBridgeAvoidance
