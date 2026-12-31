/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorTarget
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCuffGapAngle

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCuffInnerImage

open Set CutMeshExistPeriodMarks CutMeshEqualityPantsSectorTarget
open CutMeshPlanarNormalSectorIntervals CutMeshPlanarNormalNormalizedSectorSource
open CutMeshPlanarNormalCuffAngularLength HighSystoleGeometryBetaCuffGapAngle
open PeakMarkedChart.AnnularSlit (angle)

variable {S : Set UnitAddCircle} {M : PeriodMarks S}
variable {I : Type} [Fintype I] [Nonempty I]

private theorem compressed_angle_on_closed_slot (a d : I → unitInterval) (had : ∀ i, a i < d i)
    (x : unitInterval) :
    ∃ i y, y ∈ Icc (a i) (d i) ∧ angle (cuffAngle a d had x) = angle (cuffAngle a d had y) := by
  by_cases h : ∃ i, x ∈ Ioo (a i) (d i)
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, x, ⟨hi.1.le, hi.2.le⟩, rfl⟩
  · obtain ⟨i, hi⟩ := exists_cuff_gap_angle a d had x (fun i hx => h ⟨i, hx⟩)
    exact ⟨i, d i, ⟨(had i).le, le_rfl⟩, hi⟩

/-- The original closed cuff slots alone exhaust their cap frontier.
The flat angular gaps add no points to this image. -/
theorem cuff_inner_image_eq_frontier
    {E : ∀ j, unitInterval ≃ₜ ↥(sectorInterval M j)} {c : Bool}
    {g : SectorParameterFamily M} {hm : ∀ j, Monotone (g j)}
    {C K : Set ℂ} {B : UnitAddCircle ≃ₜ ↥(frontier C)}
    (T : SectorTarget E c g hm C K B) (hc : c = true) (hg : ∀ j, Continuous (g j))
    (hK : IsClosed K) (hsub : K ⊆ interior C)
    (a d : I → unitInterval) (had : ∀ i, a i < d i)
    (θ : SectorParameterFamily M) (hθ : ∀ j, g j = cuffAngle a d had ∘ θ j)
    (slotSector : I → Fin (M.length + 1)) (u : I → unitInterval → unitInterval)
    (hu : ∀ i, range (θ (slotSector i) ∘ u i) = Icc (a i) (d i)) :
    (⋃ i, range (fun t => T.map (slotSector i)
      (normalizedSectorParameter (g (slotSector i)) (hm (slotSector i)) c 0 (u i t)))) =
        frontier K := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hz
    exact (T.cap_mem hc (slotSector i) 0 (u i t)).mpr rfl
  · intro hz
    rw [← T.cap_range hc hg hK hsub] at hz
    obtain ⟨j, v, rfl⟩ := mem_iUnion.mp hz
    obtain ⟨i, y, hy, he⟩ := compressed_angle_on_closed_slot a d had (θ j v)
    have hy' : y ∈ range (θ (slotSector i) ∘ u i) := by rwa [hu i]
    obtain ⟨t, ht⟩ := hy'
    have he' : angle (g j v) = angle (g (slotSector i) (u i t)) := by
      rw [hθ j, hθ (slotSector i)]
      change angle (cuffAngle a d had (θ j v)) = angle (cuffAngle a d had ((θ (slotSector i) ∘ u i) t))
      rw [ht]
      exact he
    have hf := (T.fibre j (slotSector i) 0 v 0 (u i t)).mpr
      ⟨rfl, Or.inl ⟨rfl, Or.inr he'⟩⟩
    exact mem_iUnion.mpr ⟨i, t, hf.symm⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCuffInnerImage
