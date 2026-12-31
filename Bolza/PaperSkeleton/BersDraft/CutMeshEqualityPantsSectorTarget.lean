/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsFilledSectorFibresWave44
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCappedSectorFibresWave44

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorTarget

open Set CutMeshExistPeriodMarks CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalSectorIntervals CutMeshPlanarNormalNormalizedSectorSource
open CutMeshEqualityPantsFilledSectorFibresWave44 CutMeshEqualityPantsCappedSectorFibresWave44
open PeakMarkedChart.AnnularSlit (angle)

variable {S : Set UnitAddCircle} {M : PeriodMarks S}

abbrev SectorParameterFamily (M : PeriodMarks S) :=
  Fin (M.length + 1) → unitInterval → unitInterval

/-- The maps of one chamber on the same sector sources used for attachment.
The outer and inner readouts keep their respective frontier labels. -/
structure SectorTarget
    (E : ∀ j, unitInterval ≃ₜ ↥(sectorInterval M j)) (c : Bool)
    (g : SectorParameterFamily M) (hm : ∀ j, Monotone (g j))
    (C K : Set ℂ) (B : UnitAddCircle ≃ₜ ↥(frontier C)) where
  map : ∀ j, NormalizedSectorSource c (g j) → ℂ
  continuous_map : ∀ j, Continuous (map j)
  chamber_range : (⋃ j, range (map j)) = C \ interior K
  outer : ∀ j u, map j (normalizedSectorParameter (g j) (hm j) c 1 u) =
    (B (circlePoint (E j u).val)).val
  outer_mem : ∀ j t u, map j (normalizedSectorParameter (g j) (hm j) c t u) ∈ frontier C ↔ t = 1
  cap_mem : c = true → ∀ j t u,
    map j (normalizedSectorParameter (g j) (hm j) c t u) ∈ frontier K ↔ t = 0
  fibre : ∀ j k t u s v,
    map j (normalizedSectorParameter (g j) (hm j) c t u) =
      map k (normalizedSectorParameter (g k) (hm k) c s v) ↔
    t = s ∧ ((t = 0 ∧ (c = false ∨ angle (g j u) = angle (g k v))) ∨
      (t ≠ 0 ∧ circlePoint (E j u).val = circlePoint (E k v).val))

theorem exists_filled_target
    (E : ∀ j, unitInterval ≃ₜ ↥(sectorInterval M j))
    (g : SectorParameterFamily M) (hm : ∀ j, Monotone (g j))
    {C : Set ℂ} (hc : IsCompact C) (hv : Convex ℝ C)
    (hi : (interior C).Nonempty) (B : UnitAddCircle ≃ₜ ↥(frontier C)) :
    Nonempty (SectorTarget E false g hm C ∅ B) := by
  obtain ⟨G, hG, hr, ho, hf, he⟩ := exists_filledSector_maps M E hc hv hi B
  -- At a filled sector the source and its parameters are independent of g.
  refine ⟨⟨G, hG, ?_, ho, hf, ?_, ?_⟩⟩
  · change (⋃ j, range (G j)) = C \ interior (∅ : Set ℂ)
    rw [interior_empty, sdiff_empty]
    exact hr
  · intro h
    cases h
  · intro j k t u s v
    refine (he j k t u s v).trans ?_
    by_cases ht : t = 0 <;> simp [ht]

theorem exists_capped_target {ι : Type} [Fintype ι] [Nonempty ι]
    (a d : ι → unitInterval) (had : ∀ i, a i < d i)
    (E : ∀ j, unitInterval ≃ₜ ↥(sectorInterval M j))
    (he : ∀ j t, (E j t).val = Path.segment (M.cuts j.castSucc) (M.cuts j.succ) t)
    {C K : Set ℂ} (hc : IsCompact C) (hv : Convex ℝ C)
    (hK : IsCompact K) (hKv : Convex ℝ K) (hn : (interior K).Nonempty)
    (hsub : K ⊆ interior C) (B : UnitAddCircle ≃ₜ ↥(frontier C)) :
    let g := fun j => cappedSectorAngle a d had M j (E j)
    let hm := fun j => cappedSectorAngle_monotone a d had M j (E j) (he j)
    Nonempty (SectorTarget E true g hm C K B) := by
  obtain ⟨G, hG, hr, ho, hf, hk, heq⟩ :=
    exists_cappedSector_maps a d had M E he hc hv hK hKv hn hsub B
  refine ⟨⟨G, hG, hr, ho, hf, fun _ => hk, ?_⟩⟩
  intro j k t u s v
  simpa using heq j k t u s v

/-- The target can use the angular coordinates already fixed on the source
disk when they are the restrictions of one cumulative cuff map. -/
theorem exists_synchronized_capped_target {ι : Type} [Fintype ι] [Nonempty ι]
    (a d : ι → unitInterval) (had : ∀ i, a i < d i)
    (E : ∀ j, unitInterval ≃ₜ ↥(sectorInterval M j))
    (he : ∀ j t, (E j t).val = Path.segment (M.cuts j.castSucc) (M.cuts j.succ) t)
    (g : SectorParameterFamily M) (hm : ∀ j, Monotone (g j))
    (hg : g = fun j => cappedSectorAngle a d had M j (E j))
    {C K : Set ℂ} (hc : IsCompact C) (hv : Convex ℝ C)
    (hK : IsCompact K) (hKv : Convex ℝ K) (hn : (interior K).Nonempty)
    (hsub : K ⊆ interior C) (B : UnitAddCircle ≃ₜ ↥(frontier C)) :
    Nonempty (SectorTarget E true g hm C K B) := by
  subst g
  exact exists_capped_target a d had E he hc hv hK hKv hn hsub B

/-- The radius-zero faces of the sectors cover the entire designated
cap frontier. The original cuff arcs are read on these same faces. -/
theorem SectorTarget.cap_range
    {E : ∀ j, unitInterval ≃ₜ ↥(sectorInterval M j)} {c : Bool}
    {g : SectorParameterFamily M} {hm : ∀ j, Monotone (g j)}
    {C K : Set ℂ} {B : UnitAddCircle ≃ₜ ↥(frontier C)}
    (T : SectorTarget E c g hm C K B) (hc : c = true) (hg : ∀ j, Continuous (g j))
    (hK : IsClosed K) (hsub : K ⊆ interior C) :
    (⋃ j, range (fun u => T.map j (normalizedSectorParameter (g j) (hm j) c 0 u))) =
      frontier K := by
  ext z
  constructor
  · intro hz
    obtain ⟨j, u, rfl⟩ := mem_iUnion.mp hz
    exact (T.cap_mem hc j 0 u).mpr rfl
  · intro hz
    have hzi := hz
    rw [hK.frontier_eq] at hzi
    have hr : z ∈ ⋃ j, range (T.map j) := by
      rw [T.chamber_range]
      exact ⟨interior_subset (hsub hzi.1), hzi.2⟩
    obtain ⟨j, x, rfl⟩ := mem_iUnion.mp hr
    obtain ⟨⟨t, u⟩, rfl⟩ :=
      normalizedSectorParameter_surjective (g j) (hg j) (hm j) c x
    have ht := (T.cap_mem hc j t u).mp hz
    subst t
    exact mem_iUnion.mpr ⟨j, mem_range_self u⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorTarget
