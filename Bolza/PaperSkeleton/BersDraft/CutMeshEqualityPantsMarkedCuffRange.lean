/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCuffInnerImage
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsChamberTargets
public import Bolza.CutMeshPlanarNormalCuffTrace
public import Bolza.G4AnnulusNormalizedRadialSide
import Bolza.CutMeshPlanarNormalBoundaryEndCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedCuffRange

open Set Metric Model Geodesics
open CutMeshSideData CutMeshDualTree CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs
open CutMeshEqualityPantsCuffInnerImage CutMeshEqualityPantsChamberTargets
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBoundaryEndCoordinates
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalCuffTrace
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalFiniteDiskAssembly
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalNormalizedSectorSource CutMeshPlanarNormalSphereCapInversion
open G4AnnulusNormalizedRadialSide

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A₀ : CuffCollars c}
variable {C : CutCore A₀} {k : Fin C.count} {K : PieceCW C k}

private theorem cutCuff_eq_slot_union (T : SideMeshData C k K)
    {removed : Finset (Fin T.e)} (D : DualTree T.mesh Finset.univ removed)
    (i : Fin (C.boundaryCount k))
    (slot : Fin ((T.mesh.cycle i).length + 1) → RetainedSlot T.mesh removed)
    (hslot : ∀ j, slotLabel (slot j) = (T.mesh.cycle i).edge j) :
    cutCuff T removed i =
      ⋃ j, range (fun t : unitInterval => cutSide T.cells removed (slot j).val (edgeInterval.symm t)) := by
  ext x
  constructor
  · rintro ⟨j, p, t, hp, rfl⟩
    let q : RetainedSlot T.mesh removed := ⟨p, cutCuff_outside_removed T D i hp⟩
    have hb : (T.mesh.cycle i).edge j ∈ T.mesh.boundaryEdges :=
      (T.mesh.boundaryCover _).mpr ⟨i, j, rfl⟩
    obtain ⟨s, _, hs⟩ := exists_unique_boundary_slot D hb
    have he : q = slot j := (hs q hp).trans (hs (slot j) (hslot j)).symm
    refine mem_iUnion.mpr ⟨j, edgeInterval t, ?_⟩
    change cutSide T.cells removed (slot j).val (edgeInterval.symm (edgeInterval t)) =
      cutSide T.cells removed p t
    rw [edgeInterval.symm_apply_apply, ← he]
  · intro hx
    obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hx
    exact ⟨j, (slot j).val, edgeInterval.symm t, hslot j, rfl⟩

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- The marked cuff, with its original slot parameters, has exactly the
frontier of the cap assigned to its chamber as its image. -/
theorem marked_cutCuff_image (N : NormalizedChamberDisk A g hm) (T : SideMeshData C k K)
    {removed : Finset (Fin T.e)} (D : DualTree T.mesh Finset.univ removed)
    (J : TreeCut T.cells removed ≃ₜ N.Source) (P : N.Source → OnePoint ℂ)
    (i : Fin (C.boundaryCount k)) (s : ChamberIndex p q r)
    (cap : (ι → Bool) → Set ℂ) (U : ChamberTarget A g hm cap s)
    (hc : capped s = true) (hg : ∀ j, Continuous (g j))
    (hK : IsClosed (cap s.val)) (hsub : cap s.val ⊆ interior (closure (strictChamber p q r s.val)))
    (hP : ∀ j x, P (familyPatchPoint N.attach ⟨s, j⟩ x) = includeComplex (U.map j x))
    (a d : Fin ((T.mesh.cycle i).length + 1) → unitInterval) (had : ∀ j, a j < d j)
    (θ : Fin ((orders s).marks.length + 1) → unitInterval → unitInterval)
    (hθ : ∀ j, g ⟨s, j⟩ = cuffAngle a d had ∘ θ j)
    (slot : Fin ((T.mesh.cycle i).length + 1) → RetainedSlot T.mesh removed)
    (hslot : ∀ j, slotLabel (slot j) = (T.mesh.cycle i).edge j)
    (sector : Fin ((T.mesh.cycle i).length + 1) → Fin ((orders s).marks.length + 1))
    (u : Fin ((T.mesh.cycle i).length + 1) → unitInterval → unitInterval)
    (hu : ∀ j, range (θ (sector j) ∘ u j) = Icc (a j) (d j))
    (hmark : ∀ j t, J (cutSide T.cells removed (slot j).val (edgeInterval.symm t)) =
      radialSide N ⟨s, sector j⟩ (u j t) 0) :
    (P ∘ J) '' cutCuff T removed i = includeComplex '' frontier (cap s.val) := by
  have h := cuff_inner_image_eq_frontier U hc (fun j => hg ⟨s, j⟩) hK hsub
    a d had θ hθ sector u hu
  rw [cutCuff_eq_slot_union T D i slot hslot, ← h]
  simp only [image_iUnion]
  apply iUnion_congr
  intro j
  rw [← range_comp, ← range_comp]
  apply congrArg range
  funext t
  change P (J (cutSide T.cells removed (slot j).val (edgeInterval.symm t))) = _
  rw [hmark]
  exact hP (sector j) (normalizedSectorParameter (g ⟨s, sector j⟩)
    (hm ⟨s, sector j⟩) (capped s) 0 (u j t))

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedCuffRange
