/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorTurnWave44
public import Bolza.CutMeshPlanarNormalFilledChamberPatch
public import Bolza.CutMeshPlanarNormalSectorMapFactor
import all Bolza.CutMeshPlanarNormalLocalCapTransport
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsFilledSectorFibresWave44

open Set
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshEqualityPantsSectorTurnWave44
open CutMeshPlanarNormalSectorIntervals CutMeshPlanarNormalCapGauge
open CutMeshPlanarNormalFilledChamberPatch CutMeshPlanarNormalNormalizedSectorSource
open CutMeshPlanarNormalSectorMapFactor CutMeshPlanarNormalLocalCapTransport
open PeakMarkedChart.AnnularSlit (angle)

variable {S : Set UnitAddCircle}

private theorem exists_filled_chamber_in_place {C : Set ℂ} (hc : IsCompact C) (hv : Convex ℝ C)
    (hi : (interior C).Nonempty) (B : UnitAddCircle ≃ₜ ↥(frontier C)) :
    ∃ f : unitInterval × unitInterval → ℂ, Continuous f ∧ range f = C ∧
      (∀ u, f (1, u) = (B (angle u)).val) ∧
      (∀ t u, f (t, u) ∈ frontier C ↔ t = 1) ∧
      ∀ t u s v, f (t, u) = f (s, v) ↔ t = s ∧ (t = 0 ∨ angle u = angle v) := by
  obtain ⟨c, hci⟩ := hi
  let H : ℂ ≃ₜ ℂ := Homeomorph.addLeft (-c)
  let U := centered C c hc hv hci
  have hU : U.carrier = H '' C := rfl
  have hfront : H '' frontier C = frontier U.carrier := by rw [hU, H.image_frontier]
  let D := (H.image (frontier C)).trans (Homeomorph.setCongr hfront)
  obtain ⟨f, hf, hr, houter, hboundary, hfib⟩ := exists_filled_chamber_patch U (B.trans D)
  refine ⟨H.symm ∘ f, H.symm.continuous.comp hf, ?_, ?_, ?_, ?_⟩
  · rw [range_comp, hr, hU]
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [H.symm_apply_apply]
    · intro hz
      exact ⟨H z, ⟨z, hz, rfl⟩, H.symm_apply_apply z⟩
  · intro u
    change H.symm (f (1, u)) = _
    rw [houter]
    change H.symm (H (B (angle u)).val) = _
    exact H.symm_apply_apply _
  · intro t u
    change H.symm (f (t, u)) ∈ frontier C ↔ _
    refine Iff.trans ?_ (hboundary t u)
    rw [← hfront]
    constructor
    · intro h
      exact ⟨H.symm (f (t, u)), h, H.apply_symm_apply _⟩
    · rintro ⟨x, hx, he⟩
      rwa [← he, H.symm_apply_apply]
  · intro t u s v
    exact H.symm.injective.eq_iff.trans (hfib t s u v)

/-- Restrict the filled patch to the marked sectors and descend each
restriction to its normalized triangle. The central fibre consists of
all the sector tips of this chamber. At positive radius the only angular
contacts come from the original circle. -/
theorem exists_filledSector_maps (M : PeriodMarks S)
    (E : ∀ j, unitInterval ≃ₜ ↥(sectorInterval M j))
    {C : Set ℂ} (hc : IsCompact C) (hv : Convex ℝ C)
    (hi : (interior C).Nonempty) (B : UnitAddCircle ≃ₜ ↥(frontier C)) :
    ∃ G : Fin (M.length + 1) → NormalizedSectorSource false (fun _ => 0) → ℂ,
      (∀ j, Continuous (G j)) ∧ (⋃ j, range (G j)) = C ∧
      (∀ j u, G j (normalizedSectorParameter (fun _ => 0) (fun _ _ _ => le_rfl) false 1 u) =
        (B (circlePoint (E j u).val)).val) ∧
      (∀ j t u, G j (normalizedSectorParameter (fun _ => 0) (fun _ _ _ => le_rfl) false t u) ∈
        frontier C ↔ t = 1) ∧
      ∀ j k t u s v,
        G j (normalizedSectorParameter (fun _ => 0) (fun _ _ _ => le_rfl) false t u) =
          G k (normalizedSectorParameter (fun _ => 0) (fun _ _ _ => le_rfl) false s v) ↔
        t = s ∧ (t = 0 ∨ circlePoint (E j u).val = circlePoint (E k v).val) := by
  classical
  let B' : UnitAddCircle ≃ₜ ↥(frontier C) :=
    (Homeomorph.addLeft (circlePoint M.start)).trans B
  obtain ⟨f, hf, hfRange, hfOuter, hfFrontier, hfFibre⟩ := exists_filled_chamber_in_place hc hv hi B'
  let coord (j : Fin (M.length + 1)) := sectorTurn M j (E j)
  let patch (j : Fin (M.length + 1)) (x : unitInterval × unitInterval) := f (x.1, coord j x.2)
  let g : unitInterval → unitInterval := fun _ => 0
  have hm : Monotone g := fun _ _ _ => le_rfl
  have hpatch (j : Fin (M.length + 1)) : Continuous (patch j) :=
    hf.comp (continuous_fst.prodMk ((sectorTurn_continuous M j (E j)).comp continuous_snd))
  have htip (u v : unitInterval) : f (0, u) = f (0, v) :=
    (hfFibre 0 u 0 v).mpr ⟨rfl, Or.inl rfl⟩
  have hlocal (j : Fin (M.length + 1)) := exists_normalizedSectorMap g continuous_const hm false
    (patch j) (hpatch j) (fun u v _ => htip (coord j u) (coord j v))
  choose G hGc hGr hG using hlocal
  refine ⟨G, hGc, ?_, ?_, ?_, ?_⟩
  · rw [← hfRange]
    ext z
    constructor
    · intro hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      rw [hGr j] at hj
      obtain ⟨⟨t, u⟩, rfl⟩ := hj
      exact mem_range_self (t, coord j u)
    · rintro ⟨⟨t, x⟩, rfl⟩
      obtain ⟨j, u, hu⟩ := sectorTurn_cover M E x
      apply mem_iUnion.mpr
      refine ⟨j, ?_⟩
      rw [hGr j]
      exact ⟨(t, u), congrArg (fun y => f (t, y)) hu⟩
  · intro j u
    rw [hG j 1 u]
    change f (1, coord j u) = _
    rw [hfOuter]
    change (B (circlePoint M.start + angle (coord j u))).val = _
    rw [sectorTurn_angle M j (E j)]
  · intro j t u
    rw [hG j t u]
    exact hfFrontier t (coord j u)
  · intro j k t u s v
    rw [hG j t u, hG k s v]
    change f (t, coord j u) = f (s, coord k v) ↔ _
    rw [hfFibre, ← sectorTurn_angle M j (E j) u, ← sectorTurn_angle M k (E k) v]
    exact and_congr_right fun _ => or_congr Iff.rfl
      ⟨congrArg (fun x => circlePoint M.start + x), fun h => add_left_cancel h⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsFilledSectorFibresWave44
