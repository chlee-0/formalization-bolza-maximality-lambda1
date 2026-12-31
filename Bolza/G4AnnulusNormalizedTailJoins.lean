/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusNormalizedRadialSide
public import Bolza.G4AnnulusOuterTailJoins
public import Bolza.CutMeshPlanarNormalSourceDiskForestWindow
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusNormalizedTailJoins

open Set Metric
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalAllChamberArcs
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalSourceDiskForestWindow
open CutMeshPlanarNormalSphereCapInversion
open G4AnnulusNormalizedRadialSide G4AnnulusOuterTailJoins G4AnnulusWindowExtremeLevels

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- Both closed radial sides of a forest slot attach to its original
window. Their chambers have opposite signs at the selected band. -/
theorem exists_normalized_window_tail_joins (N : NormalizedChamberDisk A g hm)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i) (hg : ∀ j, Continuous (g j))
    (i : ι) (bit : Bool) (L : LevelInterval (r i) ≃ₜ QuarterWindow) :
    let l : QuarterWindow := ⟨1 / 4, le_rfl, by norm_num⟩
    let h : QuarterWindow := ⟨3 / 4, by norm_num, le_rfl⟩
    ∃ (j k : ChamberSector orders) (u v : unitInterval),
      j.1 ≠ k.1 ∧ (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1) ∧
      Continuous (radialSide N j u) ∧ Continuous (radialSide N k v) ∧
      (∀ t, (N.disk (radialSide N j u t)).val ∈ sphere (0 : Plane) 1) ∧
      (∀ t, (N.disk (radialSide N k v t)).val ∈ sphere (0 : Plane) 1) ∧
      radialSide N j u 1 = markedForestWindow N i bit L l ∧
      radialSide N k v 1 = markedForestWindow N i bit L h := by
  let hF := fun i t u => And.intro (hlevel i t u) (hR i t u)
  have hproj (j : ChamberSector orders) (t : unitInterval) :
      attachedBandMap F hR (N.attach.baseArc j t) =
        includeComplex ((orders j.1).chart (circlePoint (A.angleChart j t).val)).val := by
    rw [N.baseArc_eq]
    exact A.projection j t
  obtain ⟨side, hl, hh⟩ := window_endpoints_are_extreme_levels (hr i) L
  obtain ⟨j, u, hjs, hu, hjoin⟩ :=
    exists_outer_tail_join F hF hr hd hpq N.attach A.angleChart A.angleChart_val hproj i side bit
  obtain ⟨k, v, hks, hv, hjoin'⟩ :=
    exists_outer_tail_join F hF hr hd hpq N.attach A.angleChart A.angleChart_val hproj i (!side) bit
  have hne : j.1 ≠ k.1 := by
    intro he
    have hs : side = !side := hjs.symm.trans ((congrArg (fun s : ChamberIndex p q r => s.val i) he).trans hks)
    cases side <;> contradiction
  obtain ⟨hc, hrc, houter⟩ := radialSide_on_rim N j (hg j) u hu
  obtain ⟨hc', hrc', houter'⟩ := radialSide_on_rim N k (hg k) v hv
  refine ⟨j, k, u, v, hne, hu, hv, hc, hc', hrc, hrc', ?_, ?_⟩
  · exact houter.trans (hjoin.trans (congrArg
      (fun t => familyBasePoint N.attach (bandMiddleSource F i bit t)) hl.symm))
  · exact houter'.trans (hjoin'.trans (congrArg
      (fun t => familyBasePoint N.attach (bandMiddleSource F i bit t)) hh.symm))

end Bolza.G4AnnulusNormalizedTailJoins
