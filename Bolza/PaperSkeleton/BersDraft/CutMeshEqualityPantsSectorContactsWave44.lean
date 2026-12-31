/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorRim
public import Bolza.CutMeshPlanarNormalNormalizedChamberDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorContactsWave44

open Set Metric
open ThinPartFermi (Plane)
open CutMeshPlanarNormalAllChamberArcs (ChamberIndex)
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalFamilyDiskIncidence
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalFiniteDiskCharts
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalNormalizedSectorSource CutMeshEqualityPantsSectorRim

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

private theorem parameter_eq_outer (m : unitInterval → unitInterval) (hm : Monotone m)
    (c : Bool) (t u v : unitInterval) :
    normalizedSectorParameter m hm c t u = normalizedSectorOuter m hm c v ↔ t = 1 ∧ u = v := by
  change normalizedSectorParameter m hm c t u = normalizedSectorParameter m hm c 1 v ↔ _
  rw [normalizedSectorParameter_fibre]
  constructor
  · rintro ⟨rfl, ⟨h, _⟩ | ⟨_, huv⟩⟩
    · exact (one_ne_zero h).elim
    · exact ⟨rfl, huv⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, Or.inr ⟨one_ne_zero, rfl⟩⟩

/-- A sector point reaches the band source only on its attaching edge,
with precisely its old band parameter. -/
theorem normalizedSector_band_contact [Finite ι] (N : NormalizedChamberDisk A g hm)
    (j : ChamberSector orders) (x : BandAttachment F) (t u : unitInterval) :
    familyBasePoint N.attach x =
      familyPatchPoint N.attach j (normalizedSectorParameter (g j) (hm j) (capped j.1) t u) ↔
        t = 1 ∧ x = A.attach.baseArc j u := by
  classical
  letI sectorFintype : Fintype (ChamberSector orders) := Fintype.ofFinite _
  letI sectorCompact (k : ChamberSector orders) :
      CompactSpace (NormalizedSectorSource (capped k.1) (g k)) :=
    (N.sectorChart k).symm.compactSpace
  rw [(familyAttachment_incidence N.attach).2.2.1 j x _]
  constructor
  · rintro ⟨v, hx, hv⟩
    rw [N.patchArc_eq, parameter_eq_outer] at hv
    exact ⟨hv.1, hx.trans ((N.baseArc_eq j v).trans (congrArg (A.attach.baseArc j) hv.2.symm))⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨u, (N.baseArc_eq j u).symm, (N.patchArc_eq j u).symm⟩

private theorem openParameters_iff (u : unitInterval) :
    u ∈ openParameters ↔ u ∈ Ioo (0 : unitInterval) 1 :=
  ⟨fun h => ⟨lt_of_le_of_ne u.property.1 (Ne.symm h.1), lt_of_le_of_ne u.property.2 h.2⟩,
    fun h => ⟨h.1.ne', h.2.ne⟩⟩

/-- The surviving sector rim consists of its inner side and its
two radial sides. The open attaching arc has become interior. -/
theorem normalizedSector_assembled_rim (N : NormalizedChamberDisk A g hm)
    (j : ChamberSector orders) (t u : unitInterval) :
    (N.disk (familyPatchPoint N.attach j
      (normalizedSectorParameter (g j) (hm j) (capped j.1) t u))).val ∈ sphere (0 : Plane) 1 ↔
        t = 0 ∨ u = 0 ∨ u = 1 := by
  rw [N.patch_rim, normalizedSector_frontier_iff]
  have hOuter :
      normalizedSectorParameter (g j) (hm j) (capped j.1) t u ∈
        normalizedSectorOuter (g j) (hm j) (capped j.1) '' openParameters ↔
        t = 1 ∧ u ∈ Ioo (0 : unitInterval) 1 := by
    constructor
    · rintro ⟨v, hv, he⟩
      obtain ⟨ht, rfl⟩ := (parameter_eq_outer (g j) (hm j) (capped j.1) t u v).mp he.symm
      exact ⟨ht, (openParameters_iff u).mp hv⟩
    · rintro ⟨rfl, hu⟩
      exact ⟨u, (openParameters_iff u).mpr hu, rfl⟩
  rw [hOuter]
  constructor
  · rintro ⟨hi, ho⟩
    by_cases hu0 : u = 0
    · exact Or.inr (Or.inl hu0)
    by_cases hu1 : u = 1
    · exact Or.inr (Or.inr hu1)
    have hu := (openParameters_iff u).mp ⟨hu0, hu1⟩
    have ht1 : t ≠ 1 := fun h => ho ⟨h, hu⟩
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    · exact (hi ⟨(openParameters_iff t).mp ⟨ht0, ht1⟩, hu⟩).elim
  · rintro (rfl | rfl | rfl)
    · exact ⟨fun h => (lt_irrefl _) h.1.1, fun h => zero_ne_one h.1⟩
    · exact ⟨fun h => (lt_irrefl _) h.2.1, fun h => (lt_irrefl _) h.2.1⟩
    · exact ⟨fun h => (lt_irrefl _) h.2.2, fun h => (lt_irrefl _) h.2.2⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorContactsWave44
