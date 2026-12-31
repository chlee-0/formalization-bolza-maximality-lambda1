/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusAttachedRadialTail
public import Bolza.CutMeshPlanarNormalNormalizedChamberDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusNormalizedRadialSide

open Set Metric
open ThinPartFermi (Plane)
open CutMeshPlanarNormalAllChamberArcs
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalFiniteDiskCharts
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalNormalizedSectorSource G4AnnulusAttachedRadialTail

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

def radialSide (N : NormalizedChamberDisk A g hm) (j : ChamberSector orders)
    (u t : unitInterval) : N.Source :=
  familyPatchPoint N.attach j (normalizedSectorParameter (g j) (hm j) (capped j.1) t u)

private theorem normalized_coordinate (g₀ : unitInterval → unitInterval) (hm₀ : Monotone g₀)
    (c : Bool) (t u : unitInterval) :
    (normalizedSectorParameter g₀ hm₀ c t u).val.2 =
      if c then t.val * u.val + (1 - t.val) * (g₀ u).val else t.val * u.val := by
  cases c <;> rfl

/-- The normalized chart supplies the actual radial side and its
rim and attaching-point equations. -/
theorem radialSide_on_rim (N : NormalizedChamberDisk A g hm)
    (j : ChamberSector orders) (hg : Continuous (g j)) (u : unitInterval) (hu : u = 0 ∨ u = 1) :
    Continuous (radialSide N j u) ∧
      (∀ t, (N.disk (radialSide N j u t)).val ∈ sphere (0 : Plane) 1) ∧
      radialSide N j u 1 = familyPatchPoint N.attach j (N.attach.patchArc j u) := by
  let param := fun t => normalizedSectorParameter (g j) (hm j) (capped j.1) t u
  have houter (v : unitInterval) : (N.attach.patchArc j v).val = (1, v.val) := by
    rw [N.patchArc_eq, normalizedSectorOuter_val]
  have hpatch (x : NormalizedSectorSource (capped j.1) (g j)) :
      (N.disk (familyPatchPoint N.attach j x)).val ∈ sphere (0 : Plane) 1 ↔
        x.val ∈ frontier (normalizedSectorBody (g j) (capped j.1)) ∧
          x ∉ N.attach.patchArc j '' openParameters := by
    rw [show N.attach.patchArc j = normalizedSectorOuter (g j) (hm j) (capped j.1)
      from funext (N.patchArc_eq j)]
    exact N.patch_rim j x
  have hc : Continuous param :=
    (normalizedSectorParameter_continuous (g j) hg (hm j) (capped j.1)).comp
      (continuous_id.prodMk continuous_const)
  have h := attached_radial_tail
    (S := fun k : ChamberSector orders => normalizedSectorBody (g k) (capped k.1))
    N.attach N.disk j (g j) (capped j.1)
    (by cases capped j.1 <;> rfl) houter hpatch u hu param hc
    (fun t => normalizedSectorParameter_radius (g j) (hm j) (capped j.1) t u)
    (fun t => normalized_coordinate (g j) (hm j) (capped j.1) t u)
  exact ⟨h.1, h.2.1, congrArg (familyPatchPoint N.attach j) (N.patchArc_eq j u).symm⟩

end Bolza.G4AnnulusNormalizedRadialSide
