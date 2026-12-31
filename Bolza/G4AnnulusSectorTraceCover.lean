/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSectorSourceCover
public import Bolza.CutMeshPlanarNormalChamberSourceDisk
import Bolza.G4AnnulusClosedSectorCover

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusSectorTraceCover

open Set Metric Topology
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskCharts CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalSectorSourceCover CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}

/-- Read the checked frontier-preimage cover in the attaching
parameters of the same chamber source disk. -/
theorem sector_attaching_cover (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i k => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p k) (q k) (r k)))
    (hpq : ∀ i, p i ≠ q i) (s : ChamberIndex p q r) :
    (⋃ k : Fin ((orders s).marks.length + 1), range (A.attach.baseArc ⟨s, k⟩)) =
      attachedBandMap F hR ⁻¹' (includeComplex '' frontier (closure (strictChamber p q r s.val))) := by
  let lift (k : Fin ((orders s).marks.length + 1)) :=
    A.attach.baseArc ⟨s, k⟩ ∘ (A.angleChart ⟨s, k⟩).symm
  have hc (k : Fin ((orders s).marks.length + 1)) : Continuous (lift k) :=
    (A.attach.base_continuous ⟨s, k⟩).comp (A.angleChart ⟨s, k⟩).symm.continuous
  have hproj (k : Fin ((orders s).marks.length + 1)) (x : sectorAngleInterval orders ⟨s, k⟩) :
      attachedBandMap F hR (lift k x) = includeComplex ((orders s).chart (circlePoint x.val)).val := by
    have h := A.projection ⟨s, k⟩ ((A.angleChart ⟨s, k⟩).symm x)
    rwa [(A.angleChart ⟨s, k⟩).apply_symm_apply] at h
  have hcover := sector_lifts_cover_frontier_preimage F
    (fun i t u => ⟨hlevel i t u, hR i t u⟩) hd hr hpq s.val s.property (orders s) lift hc hproj
  have hrange (k : Fin ((orders s).marks.length + 1)) :
      range (lift k) = range (A.attach.baseArc ⟨s, k⟩) := by
    change range (A.attach.baseArc ⟨s, k⟩ ∘ (A.angleChart ⟨s, k⟩).symm) = _
    rw [range_comp, (A.angleChart ⟨s, k⟩).symm.surjective.range_eq, image_univ]
  simp_rw [hrange] at hcover
  exact hcover

/-- A connected lift through a marked attaching point stays on that
sector. The disjoint sector lifts keep the two bank copies distinct. -/
theorem preconnected_trace_in_attached_sector (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i k => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p k) (q k) (r k)))
    (hpq : ∀ i, p i ≠ q i) (j : ChamberSector orders) (u : unitInterval)
    {P : Set (BandAttachment F)} (hP : IsPreconnected P)
    (hfront : P ⊆ attachedBandMap F hR ⁻¹'
      (includeComplex '' frontier (closure (strictChamber p q r j.1.val))))
    (hu : A.attach.baseArc j u ∈ P) : P ⊆ range (A.attach.baseArc j) := by
  letI bandT2 : T2Space (BandAttachment F) := A.bandChart.isEmbedding.t2Space
  let U (k : Fin ((orders j.1).marks.length + 1)) := range (A.attach.baseArc ⟨j.1, k⟩)
  have hclosed (k : Fin ((orders j.1).marks.length + 1)) : IsClosed (U k) :=
    (isCompact_range (A.attach.base_continuous ⟨j.1, k⟩)).isClosed
  have hdis : Pairwise fun k l => Disjoint (U k) (U l) := by
    intro k l hkl
    apply A.attach.base_disjoint
    intro he
    exact hkl (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  have hcover : P ⊆ ⋃ k, U k := by
    change P ⊆ ⋃ k : Fin ((orders j.1).marks.length + 1), range (A.attach.baseArc ⟨j.1, k⟩)
    rw [sector_attaching_cover A hlevel hd hpq j.1]
    exact hfront
  exact G4AnnulusClosedSectorCover.preconnected_subset_of_closed_cover U hclosed hdis
    hP hcover j.2 hu (mem_range_self u)

end Bolza.G4AnnulusSectorTraceCover
