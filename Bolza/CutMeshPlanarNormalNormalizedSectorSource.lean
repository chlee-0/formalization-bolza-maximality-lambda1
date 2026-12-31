/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCuffSectorDisk
public import Bolza.CutMeshPlanarNormalSectorSourceRim

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalNormalizedSectorSource

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open CutMeshPlanarNormalCuffSectorCoordinates CutMeshPlanarNormalCuffSectorDisk
open CutMeshPlanarNormalSectorSourceCoordinates CutMeshPlanarNormalSectorSourceRim

def normalizedSectorBody (g : unitInterval → unitInterval) : Bool → Set Plane
  | false => sectorSourceBody false
  | true => cuffSectorBody (g 0) (g 1)

abbrev NormalizedSectorSource (capped : Bool) (g : unitInterval → unitInterval) :=
  ↥(normalizedSectorBody g capped)

def normalizedSectorParameter (g : unitInterval → unitInterval) (hm : Monotone g) :
    (capped : Bool) → unitInterval → unitInterval → NormalizedSectorSource capped g
  | false, t, u => sectorParameter false t u
  | true, t, u => cuffSectorParameter g hm t u

theorem normalizedSectorParameter_continuous (g : unitInterval → unitInterval)
    (hg : Continuous g) (hm : Monotone g) (capped : Bool) :
    Continuous (fun x : unitInterval × unitInterval => normalizedSectorParameter g hm capped x.1 x.2) := by
  cases capped
  · exact sectorParameter_continuous false
  · exact cuffSectorParameter_continuous g hg hm

theorem normalizedSectorParameter_surjective (g : unitInterval → unitInterval)
    (hg : Continuous g) (hm : Monotone g) (capped : Bool) :
    Function.Surjective (fun x : unitInterval × unitInterval => normalizedSectorParameter g hm capped x.1 x.2) := by
  cases capped
  · exact sectorParameter_surjective false
  · exact cuffSectorParameter_surjective g hg hm

theorem normalizedSectorParameter_fibre (g : unitInterval → unitInterval)
    (hm : Monotone g) (capped : Bool) (t u s v : unitInterval) :
    normalizedSectorParameter g hm capped t u = normalizedSectorParameter g hm capped s v ↔
      t = s ∧ ((t = 0 ∧ (capped = false ∨ g u = g v)) ∨ (t ≠ 0 ∧ u = v)) := by
  cases capped
  · change sectorParameter false t u = sectorParameter false s v ↔ _
    rw [sectorParameter_fibre]
    by_cases h : t = 0 <;> simp [h]
  · change cuffSectorParameter g hm t u = cuffSectorParameter g hm s v ↔ _
    rw [cuffSectorParameter_fibre]
    simp

theorem normalizedSectorParameter_radius (g : unitInterval → unitInterval)
    (hm : Monotone g) (capped : Bool) (t u : unitInterval) :
    (normalizedSectorParameter g hm capped t u).val.1 = t.val := by
  cases capped <;> rfl

theorem normalizedInner_fibre_of_capped (g : unitInterval → unitInterval)
    (hm : Monotone g) {capped : Bool} (hc : capped = true) (u v : unitInterval) :
    normalizedSectorParameter g hm capped 0 u = normalizedSectorParameter g hm capped 0 v ↔
      g u = g v := by
  subst capped
  change cuffSectorParameter g hm 0 u = cuffSectorParameter g hm 0 v ↔ g u = g v
  rw [cuffSectorParameter_fibre]
  simp

theorem normalizedInner_mem_frontier (g : unitInterval → unitInterval)
    (hm : Monotone g) {capped : Bool} (hc : capped = true) (u : unitInterval) :
    (normalizedSectorParameter g hm capped 0 u).val ∈ frontier (normalizedSectorBody g capped) := by
  subst capped
  exact cuffSectorParameter_radial_end_mem_frontier g hm 0 u (Or.inl rfl)

def normalizedSectorOuter (g : unitInterval → unitInterval) (hm : Monotone g)
    (capped : Bool) (u : unitInterval) : NormalizedSectorSource capped g :=
  normalizedSectorParameter g hm capped 1 u

theorem normalizedSectorOuter_val (g : unitInterval → unitInterval) (hm : Monotone g)
    (capped : Bool) (u : unitInterval) :
    (normalizedSectorOuter g hm capped u).val = (1, u.val) := by
  cases capped
  · exact sectorOuter_val false u
  · change ((1 : ℝ), 1 * u.val + (1 - 1) * (g u).val) = (1, u.val)
    rw [one_mul, sub_self, zero_mul, add_zero]

theorem normalizedSectorOuter_continuous (g : unitInterval → unitInterval)
    (hg : Continuous g) (hm : Monotone g) (capped : Bool) :
    Continuous (normalizedSectorOuter g hm capped) :=
  (normalizedSectorParameter_continuous g hg hm capped).comp (continuous_const.prodMk continuous_id)

theorem normalizedSectorOuter_injective (g : unitInterval → unitInterval)
    (hm : Monotone g) (capped : Bool) : Function.Injective (normalizedSectorOuter g hm capped) := by
  intro u v h
  have hv := congrArg (fun x : NormalizedSectorSource capped g => x.val) h
  rw [normalizedSectorOuter_val, normalizedSectorOuter_val] at hv
  exact Subtype.ext (congrArg Prod.snd hv)

theorem normalizedSectorOuter_mem_frontier (g : unitInterval → unitInterval)
    (hm : Monotone g) (capped : Bool) (u : unitInterval) :
    (normalizedSectorOuter g hm capped u).val ∈ frontier (normalizedSectorBody g capped) := by
  cases capped
  · exact sectorOuter_mem_frontier false u
  · exact cuffSectorParameter_radial_end_mem_frontier g hm 1 u (Or.inr rfl)

theorem exists_normalizedSector_disk (g : unitInterval → unitInterval) (hm : Monotone g)
    (capped : Bool) :
    ∃ H : NormalizedSectorSource capped g ≃ₜ Disk,
      ∀ x, (H x).val ∈ sphere (0 : Plane) 1 ↔ x.val ∈ frontier (normalizedSectorBody g capped) := by
  cases capped
  · exact exists_sectorSource_disk false
  · exact exists_cuffSector_disk g hm

end Bolza.CutMeshPlanarNormalNormalizedSectorSource
