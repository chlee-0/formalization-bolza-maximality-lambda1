/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandDepth
public import Bolza.CutMeshPlanarNormalSphereDisks

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandPatchMap

open Set Metric Topology
open scoped ComplexConjugate
open PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells
open CutMeshPlanarNormalSphereDisks CutMeshPlanarNormalSphereCapInversion
open R2EOctagonBelyiSide.SphereReciprocal
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalBandDepth

/-- A half-band parameter rectangle keeps the common secant level and
runs from its original rim side to the middle seam. -/
def halfBandDisk {p q : ℂ} {r : ℝ}
    (F : (LevelInterval r × unitInterval) ≃ₜ ↥(closedBand p q r))
    (b : Bool) (x : LevelInterval r × unitInterval) : Disk :=
  ⟨(F (x.1, bandDepth b x.2)).val, (F (x.1, bandDepth b x.2)).property.1⟩

theorem halfBandDisk_continuous {p q : ℂ} {r : ℝ}
    (F : (LevelInterval r × unitInterval) ≃ₜ ↥(closedBand p q r)) (b : Bool) :
    Continuous (halfBandDisk F b) :=
  (continuous_subtypeVal.comp
    (F.continuous.comp (continuous_fst.prodMk ((bandDepth_continuous b).comp continuous_snd)))).subtype_mk _

theorem halfBandDisk_range {p q : ℂ} {r : ℝ}
    (F : (LevelInterval r × unitInterval) ≃ₜ ↥(closedBand p q r)) (b : Bool) :
    range (fun x => (halfBandDisk F b x).val) = halfBand F b := by
  ext z
  constructor
  · rintro ⟨⟨t, u⟩, rfl⟩
    have hu : bandDepth b u ∈ {u | if b then bandMiddle ≤ u else u ≤ bandMiddle} := by
      rw [← bandDepth_range b]
      exact mem_range_self u
    exact ⟨(t, bandDepth b u), hu, rfl⟩
  · rintro ⟨⟨t, v⟩, hv, rfl⟩
    have hv' : v ∈ range (bandDepth b) := by
      rw [bandDepth_range b]
      exact hv
    obtain ⟨u, hu⟩ := hv'
    exact ⟨(t, u), congrArg (fun a => (F (t, a)).val) hu⟩

theorem halfBandDisk_fibre {p q : ℂ} {r : ℝ}
    (F : (LevelInterval r × unitInterval) ≃ₜ ↥(closedBand p q r)) (b c : Bool)
    (x y : LevelInterval r × unitInterval) :
    halfBandDisk F b x = halfBandDisk F c y ↔
      x.1 = y.1 ∧ ((b = c ∧ x.2 = y.2) ∨ (x.2 = 1 ∧ y.2 = 1)) := by
  constructor
  · intro h
    have hv := congrArg (fun z : Disk => z.val) h
    change (F (x.1, bandDepth b x.2)).val = (F (y.1, bandDepth c y.2)).val at hv
    have he : (x.1, bandDepth b x.2) = (y.1, bandDepth c y.2) :=
      F.injective (Subtype.ext hv)
    have ht := congrArg (fun z : LevelInterval r × unitInterval => z.1) he
    have hd := congrArg (fun z : LevelInterval r × unitInterval => z.2) he
    exact ⟨ht, (bandDepth_fibre b c x.2 y.2).mp hd⟩
  · rintro ⟨h, hd⟩
    have he : (x.1, bandDepth b x.2) = (y.1, bandDepth c y.2) :=
      Prod.ext h ((bandDepth_fibre b c x.2 y.2).mpr hd)
    exact Subtype.ext (congrArg (fun a => (F a).val) he)

theorem round_back_injective : Function.Injective roundSphereBack := by
  intro x y h
  change reciprocal (includeComplex (conj x.val)) = reciprocal (includeComplex (conj y.val)) at h
  exact Subtype.ext (Complex.conjCLE.injective (OnePoint.coe_eq_coe.mp (reciprocal.injective h)))

theorem round_back_continuous : Continuous roundSphereBack :=
  reciprocal.continuous.comp (OnePoint.isOpenEmbedding_coe.continuous.comp
    (Complex.continuous_conj.comp continuous_subtypeVal))

theorem round_front_injective : Function.Injective roundSphereFront :=
  fun _ _ h => Subtype.ext (OnePoint.coe_eq_coe.mp h)

theorem round_front_continuous : Continuous roundSphereFront :=
  OnePoint.isOpenEmbedding_coe.continuous.comp continuous_subtypeVal

/-- The attaching side is the entire overlap of a half-band with the
back disk. The back disk point uses the same round-rim coordinate. -/
theorem halfBand_back_fibre {p q : ℂ} {r : ℝ}
    (F : (LevelInterval r × unitInterval) ≃ₜ ↥(closedBand p q r))
    (hF : ∀ t u, (F (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (b : Bool) (x : LevelInterval r × unitInterval) (y : Disk) :
    roundSphereFront (halfBandDisk F b x) = roundSphereBack y ↔
      x.2 = 0 ∧ y = halfBandDisk F b x := by
  have hr : (halfBandDisk F b x).val ∈ sphere (0 : ℂ) 1 ↔ x.2 = 0 :=
    (hF x.1 _).trans (bandDepth_on_rim b x.2)
  constructor
  · intro h
    let z := halfBandDisk F b x
    have hB : roundSphereFront z ∈ range roundSphereBack := ⟨y, h.symm⟩
    rw [roundSphereBack_range] at hB
    have hball : z.val ∉ ball (0 : ℂ) 1 := fun hz => hB ⟨z.val, hz, rfl⟩
    have hs : z.val ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr
      (le_antisymm (mem_closedBall_zero_iff.mp z.property)
        (le_of_not_gt fun hn => hball (mem_ball_zero_iff.mpr hn)))
    exact ⟨hr.mp hs, round_back_injective (h.symm.trans (roundSphereBack_eq_front_on_rim z hs).symm)⟩
  · rintro ⟨h, rfl⟩
    exact (roundSphereBack_eq_front_on_rim _ (hr.mpr h)).symm

end Bolza.CutMeshPlanarNormalBandPatchMap
