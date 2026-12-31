/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorTurnWave44
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaChamberTargetShell
public import Bolza.CutMeshPlanarNormalSectorMapFactor
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCappedSectorFibresWave44

open Set
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshEqualityPantsSectorTurnWave44
open CutMeshPlanarNormalSectorIntervals HighSystoleGeometryBetaChamberTargetShell
open CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalCuffChamberPatch
open CutMeshPlanarNormalNormalizedSectorSource CutMeshPlanarNormalSectorMapFactor
open PeakMarkedChart.AnnularSlit (angle)

variable {S : Set UnitAddCircle} {ι : Type} [Fintype ι] [Nonempty ι]
variable (a b : ι → unitInterval) (hab : ∀ i, a i < b i)

def cappedSectorAngle (M : PeriodMarks S) (j : Fin (M.length + 1))
    (E : unitInterval ≃ₜ ↥(sectorInterval M j)) : unitInterval → unitInterval :=
  cuffAngle a b hab ∘ sectorTurn M j E

theorem cappedSectorAngle_monotone (M : PeriodMarks S) (j : Fin (M.length + 1))
    (E : unitInterval ≃ₜ ↥(sectorInterval M j))
    (he : ∀ t, (E t).val = Path.segment (M.cuts j.castSucc) (M.cuts j.succ) t) :
    Monotone (cappedSectorAngle a b hab M j E) :=
  (cuffAngle_monotone a b hab).comp (sectorTurn_strictMono M j E he).monotone

/-- Two ordered lifts give the same inner point exactly on a run that
crosses no cuff interval or when their compressed angles straddle the slit. -/
theorem cappedSector_inner_fibre_of_lt (M : PeriodMarks S) (j k : Fin (M.length + 1))
    (E : ∀ l, unitInterval ≃ₜ ↥(sectorInterval M l)) (u v : unitInterval)
    (hlt : sectorTurn M j (E j) u < sectorTurn M k (E k) v) :
    angle (cappedSectorAngle a b hab M j (E j) u) =
      angle (cappedSectorAngle a b hab M k (E k) v) ↔
      (∀ i, b i ≤ sectorTurn M j (E j) u ∨ sectorTurn M k (E k) v ≤ a i) ∨
        (cappedSectorAngle a b hab M j (E j) u = 0 ∧
          cappedSectorAngle a b hab M k (E k) v = 1) :=
  cuff_chamber_inner_fibre a b hab hlt

/-- Restrict the cuff shell to the marked sectors, using cumulative
cuff length in the same closed turn for every sector. In the normalized
sources each flat inner interval is a single point. Across the cap circle
the only remaining inner contacts are the equal cumulative marks and the
two ends of the turn. -/
theorem exists_cappedSector_maps (M : PeriodMarks S)
    (E : ∀ j, unitInterval ≃ₜ ↥(sectorInterval M j))
    (he : ∀ j t, (E j t).val = Path.segment (M.cuts j.castSucc) (M.cuts j.succ) t)
    {C K : Set ℂ} (hc : IsCompact C) (hv : Convex ℝ C)
    (hK : IsCompact K) (hKv : Convex ℝ K) (hn : (interior K).Nonempty)
    (hsub : K ⊆ interior C) (B : UnitAddCircle ≃ₜ ↥(frontier C)) :
    let g := fun j => cappedSectorAngle a b hab M j (E j)
    let hm := fun j => cappedSectorAngle_monotone a b hab M j (E j) (he j)
    ∃ G : ∀ j, NormalizedSectorSource true (g j) → ℂ,
      (∀ j, Continuous (G j)) ∧ (⋃ j, range (G j)) = C \ interior K ∧
      (∀ j u, G j (normalizedSectorParameter (g j) (hm j) true 1 u) =
        (B (circlePoint (E j u).val)).val) ∧
      (∀ j t u, G j (normalizedSectorParameter (g j) (hm j) true t u) ∈ frontier C ↔ t = 1) ∧
      (∀ j t u, G j (normalizedSectorParameter (g j) (hm j) true t u) ∈ frontier K ↔ t = 0) ∧
      ∀ j k t u s v,
        G j (normalizedSectorParameter (g j) (hm j) true t u) =
          G k (normalizedSectorParameter (g k) (hm k) true s v) ↔
        t = s ∧ ((t = 0 ∧ angle (g j u) = angle (g k v)) ∨
          (t ≠ 0 ∧ circlePoint (E j u).val = circlePoint (E k v).val)) := by
  classical
  intro g hm
  let B' : UnitAddCircle ≃ₜ ↥(frontier C) :=
    (Homeomorph.addLeft (circlePoint M.start)).trans B
  obtain ⟨f, hf, hfRange, hfOuter, hfFrontier, hfCap, hfFibre⟩ :=
    exists_chamber_target_shell hc hv hK hKv hn hsub B' (cuffAngle a b hab) (cuffAngle_continuous a b hab)
      (cuffAngle_monotone a b hab) (cuffAngle_zero a b hab) (cuffAngle_one a b hab)
  let coord (j : Fin (M.length + 1)) := sectorTurn M j (E j)
  let patch (j : Fin (M.length + 1)) (x : unitInterval × unitInterval) := f (x.1, coord j x.2)
  have hg (j : Fin (M.length + 1)) : Continuous (g j) :=
    (cuffAngle_continuous a b hab).comp (sectorTurn_continuous M j (E j))
  have hpatch (j : Fin (M.length + 1)) : Continuous (patch j) :=
    hf.comp (continuous_fst.prodMk ((sectorTurn_continuous M j (E j)).comp continuous_snd))
  have hzero (j : Fin (M.length + 1)) (u v : unitInterval)
      (h : true = false ∨ g j u = g j v) : patch j (0, u) = patch j (0, v) := by
    have heq : g j u = g j v := h.resolve_left (fun h => Bool.noConfusion h)
    exact (hfFibre 0 0 (coord j u) (coord j v)).mpr ⟨rfl, Or.inl ⟨rfl, congrArg angle heq⟩⟩
  choose G hGc hGr hG using (fun j =>
    exists_normalizedSectorMap (g j) (hg j) (hm j) true (patch j) (hpatch j) (hzero j))
  refine ⟨G, hGc, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro j t u
    rw [hG j t u]
    exact hfCap t (coord j u)
  · intro j k t u s v
    rw [hG j t u, hG k s v]
    change f (t, coord j u) = f (s, coord k v) ↔ _
    rw [hfFibre, ← sectorTurn_angle M j (E j) u, ← sectorTurn_angle M k (E k) v]
    exact and_congr_right fun _ => or_congr Iff.rfl (and_congr_right fun _ =>
      ⟨congrArg (fun x => circlePoint M.start + x), fun h => add_left_cancel h⟩)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCappedSectorFibresWave44
