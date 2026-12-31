/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedCellRefinement
public import Mathlib.Data.Sym.Sym2

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshFanBases

open Set Topology
open CutTopologyMarkedCellRefinement
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

/-- One base label per unordered pair of endpoints in the marked frontier. -/
def fanBases (W : Set ℍ) (K : Set Plane) : Set (Sym2 ℍ) :=
  {i | ∃ a b : ℍ, i = s(a, b) ∧
    (coordinates a, coordinates b) ∈ markedSegments (coordinates '' W) K}

theorem mem_marks_of_coordinates_mem {W : Set ℍ} {a : ℍ}
    (ha : coordinates a ∈ coordinates '' W) : a ∈ W := by
  obtain ⟨u, hu, he⟩ := ha
  exact coordinates_injective he ▸ hu

theorem fanBases_finite {W : Set ℍ} (hW : W.Finite) (K : Set Plane) :
    (fanBases W K).Finite := by
  apply ((hW.prod hW).image (fun p : ℍ × ℍ => s(p.1, p.2))).subset
  rintro _ ⟨a, b, rfl, hm⟩
  exact ⟨(a, b), ⟨mem_marks_of_coordinates_mem hm.1,
    mem_marks_of_coordinates_mem hm.2.1⟩, rfl⟩

def baseLeft {W : Set ℍ} {K : Set Plane} (i : fanBases W K) : ℍ :=
  i.property.choose

def baseRight {W : Set ℍ} {K : Set Plane} (i : fanBases W K) : ℍ :=
  i.property.choose_spec.choose

theorem base_spec {W : Set ℍ} {K : Set Plane} (i : fanBases W K) :
    i.val = s(baseLeft i, baseRight i) ∧
      (coordinates (baseLeft i), coordinates (baseRight i)) ∈
        markedSegments (coordinates '' W) K :=
  i.property.choose_spec.choose_spec

private theorem segment_eq_of_sym2_eq {a b u v : ℍ} (h : s(a, b) = s(u, v)) :
    segment ℝ (coordinates a) (coordinates b) = segment ℝ (coordinates u) (coordinates v) := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_symm ℝ _ _

/-- Forgetting the ordering of endpoints leaves the same frontier union. -/
theorem union_markedSegments_eq_fanBases (W : Set ℍ) (K : Set Plane) :
    (⋃ i : markedSegments (coordinates '' W) K, segment ℝ i.val.1 i.val.2) =
      ⋃ i : fanBases W K, segment ℝ (coordinates (baseLeft i)) (coordinates (baseRight i)) := by
  apply le_antisymm
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨a, _, ha⟩ := i.property.1
    obtain ⟨b, _, hb⟩ := i.property.2.1
    have he : (coordinates a, coordinates b) = i.val := Prod.ext ha hb
    have hm : (coordinates a, coordinates b) ∈ markedSegments (coordinates '' W) K :=
      he.symm ▸ i.property
    let j : fanBases W K := ⟨s(a, b), a, b, rfl, hm⟩
    have hends : s(baseLeft j, baseRight j) = s(a, b) := (base_spec j).1.symm
    refine mem_iUnion.mpr ⟨j, ?_⟩
    rw [segment_eq_of_sym2_eq hends, ha, hb]
    exact hi
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨⟨_, (base_spec i).2⟩, hi⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshFanBases
