/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsChamberTargets
public import Bolza.CutMeshPlanarNormalChamberAttachmentFibres
public import Bolza.CutMeshPlanarNormalNormalizedChamberDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsPositiveSectorContact

open Set Metric
open CutMeshEqualityPantsChamberTargets CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalBandHalfPatches (extremeLevel)
open CutMeshPlanarNormalChamberAttachmentFibres CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskCharts CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalNormalizedSectorSource
open CutMeshPlanarNormalSphereCapInversion

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

private theorem outer_contact (N : NormalizedChamberDisk A g hm)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i) (s : ChamberIndex p q r)
    (j k : Fin ((orders s).marks.length + 1)) (u v : unitInterval) :
    circlePoint (A.angleChart ⟨s, j⟩ u).val = circlePoint (A.angleChart ⟨s, k⟩ v).val ↔
      (j = k ∧ u = v) ∨ ∃ (i : ι) (b : Bool),
        N.attach.baseArc ⟨s, j⟩ u = bandMiddleSource F i b (extremeLevel (hr i) (s.val i)) ∧
        N.attach.baseArc ⟨s, k⟩ v = bandMiddleSource F i (!b) (extremeLevel (hr i) (s.val i)) := by
  let B := (orders s).chart
  let x := N.attach.baseArc ⟨s, j⟩ u
  let y := N.attach.baseArc ⟨s, k⟩ v
  let z (l : Fin ((orders s).marks.length + 1)) (w : unitInterval) :=
    B (circlePoint (A.angleChart ⟨s, l⟩ w).val)
  have hp (l : Fin ((orders s).marks.length + 1)) (w : unitInterval) :
      attachedBandMap F hR (N.attach.baseArc ⟨s, l⟩ w) = includeComplex (z l w).val := by
    rw [N.baseArc_eq]
    exact A.projection ⟨s, l⟩ w
  have heq : circlePoint (A.angleChart ⟨s, j⟩ u).val = circlePoint (A.angleChart ⟨s, k⟩ v).val ↔
      attachedBandMap F hR x = attachedBandMap F hR y := by
    change _ ↔ attachedBandMap F hR (N.attach.baseArc ⟨s, j⟩ u) =
      attachedBandMap F hR (N.attach.baseArc ⟨s, k⟩ v)
    rw [hp j, hp k]
    exact ⟨fun h => congrArg (fun w => includeComplex (B w).val) h,
      fun h => B.injective (Subtype.ext (OnePoint.coe_eq_coe.mp h))⟩
  refine heq.trans ((attachedBand_chamber_frontier_fibre F (fun i l w => ⟨hlevel i l w, hR i l w⟩)
    hd hr hpq s.val s.property (z j u).property x y (hp j u)).trans ?_)
  refine or_congr ?_ Iff.rfl
  constructor
  · intro h
    have hjk : j = k := by
      by_contra hne
      have hσ : (⟨s, j⟩ : ChamberSector orders) ≠ ⟨s, k⟩ := fun h =>
        hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      exact disjoint_left.mp (N.attach.base_disjoint hσ) (mem_range_self u) ⟨v, h.symm⟩
    subst k
    exact ⟨rfl, N.attach.base_injective _ h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- At positive radius, equality within a chamber either keeps the same
sector and parameter or pairs the two radial sides at one extreme
forest-window level. The criterion includes the ends of a full-turn sector. -/
theorem positive_sector_contact (N : NormalizedChamberDisk A g hm)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i) (s : ChamberIndex p q r)
    (cap : (ι → Bool) → Set ℂ) (U : ChamberTarget A g hm cap s)
    (j k : Fin ((orders s).marks.length + 1)) (t u t' v : unitInterval) (ht : t ≠ 0) :
    U.map j (normalizedSectorParameter (g ⟨s, j⟩) (hm ⟨s, j⟩) (capped s) t u) =
      U.map k (normalizedSectorParameter (g ⟨s, k⟩) (hm ⟨s, k⟩) (capped s) t' v) ↔
    t = t' ∧ ((j = k ∧ u = v) ∨ ∃ (i : ι) (b : Bool),
        N.attach.baseArc ⟨s, j⟩ u = bandMiddleSource F i b (extremeLevel (hr i) (s.val i)) ∧
        N.attach.baseArc ⟨s, k⟩ v = bandMiddleSource F i (!b) (extremeLevel (hr i) (s.val i))) := by
  refine (U.fibre j k t u t' v).trans (and_congr_right fun _ => ?_)
  have houter := outer_contact N hlevel hd hpq s j k u v
  constructor
  · rintro (⟨hzero, _⟩ | ⟨_, h⟩)
    · exact (ht hzero).elim
    · exact houter.mp h
  · intro h
    exact Or.inr ⟨ht, houter.mpr h⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsPositiveSectorContact
