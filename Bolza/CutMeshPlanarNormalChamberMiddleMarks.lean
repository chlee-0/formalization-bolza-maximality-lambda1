/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberRunPasting
import Bolza.CutMeshPlanarNormalChamberRadiusChart
import Bolza.CutMeshPlanarNormalChamberSlit
import all Bolza.CutMeshPlanarNormalChordLine

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberMiddleMarks

open Set Metric Function
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalChamberFrontier
open CutMeshPlanarNormalChamberEnds CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalChamberRadiusChart CutMeshPlanarNormalChamberSlit
open CutMeshPlanarNormalChamberRunPasting

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

private theorem missing_band_rim_point (hr : ∀ i, 0 < r i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty) (i : ι) :
    p i ∉ frontier (closure (strictChamber p q r s)) := by
  intro h
  have hp : p i ∈ closure (strictChamber p q r s) := by
    have hcl : p i ∈ closure (closure (strictChamber p q r s)) := h.1
    simpa only [closure_closure] using hcl
  rw [closure_strictChamber_eq_weak p q r s hs] at hp
  have hlevel : r i ≤ signedSide (p i) (q i) (s i) (p i) := hp.2 i
  have hz : signedSide (p i) (q i) (s i) (p i) = 0 := by
    cases hsi : s i <;> simp [signedSide, hsi, chordSide_left]
  rw [hz] at hlevel
  exact (not_le_of_gt (hr i)) hlevel

private theorem frontier_contains_bandEnd
    (hr : ∀ i, 0 < r i)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i) (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    {z : ℂ} (hz : z ∈ frontier (closure (strictChamber p q r s)))
    (hn : z ∉ sphere (0 : ℂ) 1) :
    ∃ i, bandEnd (p i) (q i) (r i) (s i) ⊆ frontier (closure (strictChamber p q r s)) := by
  rw [closure_strictChamber_eq_weak p q r s hs, frontier_weakChamber p q r s hpq] at hz
  obtain ⟨hzweak, hzfront⟩ := hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hzfront.resolve_left hn)
  have hlevel : signedSide (p i) (q i) (s i) z = r i := hi
  have hball : z ∈ ball (0 : ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp hzweak.1)
      (fun h => hn (mem_sphere_zero_iff_norm.mpr h))
  obtain ⟨c, hc, _⟩ := exists_unique_chamber_at_bandEnd p q r hr hd i (hpq i) (s i) hball hlevel
  have hzEnd : z ∈ bandEnd (p i) (q i) (r i) (s i) := ⟨hzweak.1, hlevel⟩
  have hzC : z ∈ closure (strictChamber p q r c) := by
    have h : z ∈ closure (strictChamber p q r c) ∩ closedBand (p i) (q i) (r i) := by
      rw [hc.2.2]
      exact hzEnd
    exact h.1
  have hzS : z ∈ closure (strictChamber p q r s) := by
    rwa [closure_strictChamber_eq_weak p q r s hs]
  have hcs : c = s := by
    by_contra h
    exact Set.disjoint_left.mp (strictChamber_closure_disjoint p q r hr h) hzC hzS
  have hwhole : bandEnd (p i) (q i) (r i) (s i) ⊆ closure (strictChamber p q r s) := by
    intro x hx
    have h : x ∈ closure (strictChamber p q r c) ∩ closedBand (p i) (q i) (r i) := by
      rw [hc.2.2]
      exact hx
    exact hcs ▸ h.1
  refine ⟨i, ?_⟩
  intro x hx
  rw [closure_strictChamber_eq_weak p q r s hs, frontier_weakChamber p q r s hpq]
  have hxweak := hwhole hx
  rw [closure_strictChamber_eq_weak p q r s hs] at hxweak
  exact ⟨hxweak, Or.inr (mem_iUnion.mpr ⟨i, hx.2⟩)⟩

private theorem bandMiddle_mem_end
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hr : ∀ i, 0 < r i) (s : ι → Bool) (i : ι) :
    (F i (extremeLevel (hr i) (s i), bandMiddle)).val ∈ bandEnd (p i) (q i) (r i) (s i) := by
  refine ⟨(F i _).property.1, ?_⟩
  change signedSide (p i) (q i) (s i) (F i (extremeLevel (hr i) (s i), bandMiddle)).val = r i
  cases hsi : s i <;> simp [signedSide, hsi, hF, extremeLevel]

/-- Every nonempty chamber next to a nonempty family of round bands
has a middle seam mark on its frontier. In a leaf chamber this may
be the only such mark. -/
theorem chamber_middle_marks_nonempty
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hF : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (s : ι → Bool) (hs : (strictChamber p q r s).Nonempty)
    (i₀ : ι) (hi₀ : p i₀ ∈ sphere (0 : ℂ) 1) :
    (chamberMiddleEnds F hr s ∩ frontier (closure (strictChamber p q r s))).Nonempty := by
  obtain ⟨hK, hV⟩ := strictChamber_closure_compact_convex p q r s
  obtain ⟨A⟩ := exists_chamber_frontier_homeomorph hK hV
    (strictChamber_closure_interior_nonempty p q r s hs)
  obtain ⟨z, hz⟩ := exists_chamber_slit_off_rim A hi₀ (missing_band_rim_point hr s hs i₀)
  obtain ⟨i, hi⟩ := frontier_contains_bandEnd hr hd hpq s hs z.property hz
  exact ⟨_, mem_range_self i, hi (bandMiddle_mem_end F hF hr s i)⟩

end Bolza.CutMeshPlanarNormalChamberMiddleMarks
