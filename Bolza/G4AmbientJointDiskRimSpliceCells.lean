/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimSpliceTrace
import Bolza.G4TorusSidesNestedJordanChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimSpliceCells

open Set TauCeti
open G4AmbientJointDiskRimSpliceTrace (exists_splice_with_traces)
open G4TorusSidesNestedJordanChart (interior_hull_eq_inside)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs (CuffArcs)

/-- The old boundary path of one sector, with its two assigned marks
and its exact trace of the band being enlarged. -/
structure SectorPath (W T : Set ℂ) (l r : ℂ) where
  rim : Set ℂ
  jordan : IsJordanCurve rim
  arc : Path l r
  injective : Function.Injective arc
  onRim : range arc ⊆ rim
  inWindow : range arc ⊆ W
  trace : T ∩ filledHull rim = range arc

abbrev SectorPath.hull {W T : Set ℂ} {l r : ℂ} (A : SectorPath W T l r) :=
  filledHull A.rim

theorem inside_mono_of_hull_subset {J K : Set ℂ}
    (hJ : IsJordanCurve J) (hK : IsJordanCurve K) (h : filledHull J ⊆ filledHull K) :
    inside J ⊆ inside K := by
  rw [← interior_hull_eq_inside hJ, ← interior_hull_eq_inside hK]
  exact interior_mono h

/-- A sector retains its marked boundary path if a newly attached
arm span meets its hull only within the old band. -/
def SectorPath.addSpan {W T N : Set ℂ} {l r : ℂ} (A : SectorPath W T l r)
    (h : N ∩ A.hull ⊆ T) : SectorPath W (T ∪ N) l r where
  rim := A.rim
  jordan := A.jordan
  arc := A.arc
  injective := A.injective
  onRim := A.onRim
  inWindow := A.inWindow
  trace := by
    rw [← A.trace]
    apply Subset.antisymm
    · rintro z ⟨hz | hz, hk⟩
      · exact ⟨hz, hk⟩
      · exact ⟨h ⟨hz, hk⟩, hk⟩
    · exact fun _ hz => ⟨Or.inl hz.1, hz.2⟩

/-- Insert a mark between the two endpoints of a sector path. The
two output paths, in that order, retain the exact traces on the
two labelled closed children. -/
theorem SectorPath.split {W T : Set ℂ} {l r x y : ℂ} (A : SectorPath W T l r)
    (hW : IsOpen W) (p : Path x y) (hp : p.IsCrosscut (inside A.rim))
    (hx : x ∈ range A.arc) (hxl : x ≠ l) (hxr : x ≠ r) (hy : y ∉ W) :
    ∃ (C : CuffArcs A.rim x y) (i : Bool) (s : unitInterval)
      (L : SectorPath W (T ∪ p '' Icc 0 s) l (p s))
      (R : SectorPath W (T ∪ p '' Icc 0 s) (p s) r),
      0 < s ∧ s < 1 ∧
      L.rim = range p ∪ range (C.arc i) ∧ R.rim = range p ∪ range (C.arc (!i)) ∧
      L.hull ∪ R.hull = A.hull ∧ L.hull ∩ R.hull = range p ∧
      Disjoint (inside L.rim) (inside R.rim) ∧ L.rim ∪ R.rim = A.rim ∪ range p := by
  obtain ⟨u, hu⟩ := hx
  have hu₀ : 0 < u := lt_of_le_of_ne u.property.1 (fun h => by
    subst u
    exact hxl (hu.symm.trans A.arc.source))
  have hu₁ : u < 1 := lt_of_le_of_ne u.property.2 (fun h => by
    subst u
    exact hxr (hu.symm.trans A.arc.target))
  obtain ⟨C, i, s, b, c, hs₀, hs₁, hJ, hcover, hmeet, hb, hc, hbw, hcw, hbt, hct⟩ :=
    exists_splice_with_traces A.jordan hW p hp A.arc A.injective A.onRim A.inWindow A.trace
      hu₀ hu₁ hu hy
  let L : SectorPath W (T ∪ p '' Icc 0 s) l (p s) :=
    ⟨_, hJ i, b, hb, hbw.trans inter_subset_left, hbw.trans inter_subset_right, hbt⟩
  let R : SectorPath W (T ∪ p '' Icc 0 s) (p s) r :=
    ⟨_, hJ (!i), c, hc, hcw.trans inter_subset_left, hcw.trans inter_subset_right, hct⟩
  refine ⟨C, i, s, L, R, hs₀, hs₁, rfl, rfl, hcover, hmeet, ?_, ?_⟩
  · exact disjoint_left.mpr fun z hl hr => hl.2 (Or.inl (hmeet.subset ⟨hl.1, hr.1⟩))
  · have he : range (C.arc i) ∪ range (C.arc (!i)) = A.rim := by
      cases i
      · exact C.union_eq
      · exact (union_comm _ _).trans C.union_eq
    change (range p ∪ range (C.arc i)) ∪ (range p ∪ range (C.arc (!i))) = _
    calc
      _ = (range (C.arc i) ∪ range (C.arc (!i))) ∪ range p := by
        apply Subset.antisymm
        · rintro z ((hpz | hl) | hpz | hr)
          · exact Or.inr hpz
          · exact Or.inl (Or.inl hl)
          · exact Or.inr hpz
          · exact Or.inl (Or.inr hr)
        · rintro z ((hl | hr) | hpz)
          · exact Or.inl (Or.inr hl)
          · exact Or.inr (Or.inr hr)
          · exact Or.inl (Or.inl hpz)
      _ = _ := congrArg (fun S : Set ℂ => S ∪ range p) he

end Bolza.G4AmbientJointDiskRimSpliceCells
