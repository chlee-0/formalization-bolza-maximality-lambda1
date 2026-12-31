/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusSlotIncidence
public import Bolza.G4AnnulusCuffSlotCompression
import Bolza.CutMeshPlanarNormalFamilyDiskIncidence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsInnerCuffParameter

open Set Metric Function Topology
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalCuffSectorCoordinates
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalFamilyDiskIncidence
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalNormalizedSectorSource
open G4AnnulusCuffSlotCompression G4AnnulusNormalizedRadialSide G4AnnulusSlotIncidence

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

private theorem inner_snd (f : unitInterval → unitInterval) (hf : Monotone f)
    {b : Bool} (hb : b = true) (u : unitInterval) :
    (normalizedSectorParameter f hf b 0 u).val.2 = (f u).val := by
  subst b
  change cuffSectorAngle f 0 u = (f u).val
  change 0 * u.val + (1 - 0) * (f u).val = _
  rw [zero_mul, sub_zero, one_mul, zero_add]

/-- The inner-side embedding retains the compressed coordinate,
which is the second coordinate in the normalized sector. -/
theorem compressed_inner_parameter (N : NormalizedChamberDisk A g hm)
    (j : ChamberSector orders) (hj : capped j.1 = true) (u : unitInterval → unitInterval)
    (he : IsClosedEmbedding (fun t => radialSide N j (u t) 0)) :
    Continuous (g j ∘ u) ∧ Injective (g j ∘ u) := by
  classical
  letI sectorFintype : Fintype (ChamberSector orders) := Fintype.ofFinite _
  letI sectorCompact (l : ChamberSector orders) :
      CompactSpace (NormalizedSectorSource (capped l.1) (g l)) := (N.sectorChart l).symm.compactSpace
  letI sourceHausdorff : T2Space N.Source := N.disk.isEmbedding.t2Space
  let w := fun t => normalizedSectorParameter (g j) (hm j) (capped j.1) 0 (u t)
  have hp : Continuous (familyPatchPoint N.attach j) := continuous_quot_mk.comp
    (continuous_inr.comp (continuous_sigmaMk
      (σ := fun k : ChamberSector orders => NormalizedSectorSource (capped k.1) (g k)) (i := j)))
  have hpe := hp.isClosedEmbedding ((familyAttachment_incidence N.attach).2.1 j)
  have hw : Continuous w := hpe.isEmbedding.continuous_iff.mpr he.continuous
  have hval : Continuous (fun t => (w t).val.2) :=
    (continuous_snd.comp continuous_subtypeVal).comp hw
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun t => (g j (u t)).val) :=
      hval.congr (fun t => inner_snd (g j) (hm j) hj (u t))
    exact hc.subtype_mk _
  · intro s t h
    apply he.injective
    exact (radialSide_contact_same N j 0 (u s) 0 (u t)).mpr ⟨rfl, Or.inl ⟨rfl, Or.inr h⟩⟩

/-- On a closed cuff interval the angular compression is invertible
onto its image, so its retained parameter is continuous. -/
theorem continuous_cuff_parameter {I : Type} [Fintype I] [Nonempty I]
    (a d : I → unitInterval) (had : ∀ i, a i < d i) (i : I)
    (θ u : unitInterval → unitInterval) (hθ : Continuous θ) (hθi : Injective θ)
    (himage : range (θ ∘ u) = Icc (a i) (d i))
    (hcomp : Continuous (cuffAngle a d had ∘ θ ∘ u)) : Continuous u := by
  have hmem (t : unitInterval) : θ (u t) ∈ Icc (a i) (d i) := by
    rw [← himage]
    exact mem_range_self (f := θ ∘ u) t
  let v (t : unitInterval) : Icc (a i) (d i) := ⟨θ (u t), hmem t⟩
  let f (x : Icc (a i) (d i)) := cuffAngle a d had x.val
  letI intervalCompact : CompactSpace (Icc (a i) (d i)) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hf : Continuous f := (cuffAngle_continuous a d had).comp continuous_subtypeVal
  have hfi : Injective f := by
    intro x y he
    exact Subtype.ext ((strictMonoOn_cuffAngle_slot a d had i).injOn x.property y.property he)
  have hv : Continuous v := (hf.isClosedEmbedding hfi).isEmbedding.continuous_iff.mpr hcomp
  exact (hθ.isClosedEmbedding hθi).isEmbedding.continuous_iff.mpr (continuous_subtypeVal.comp hv)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsInnerCuffParameter
