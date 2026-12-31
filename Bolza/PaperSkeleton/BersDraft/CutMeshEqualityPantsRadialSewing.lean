/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsChamberTargets
public import Bolza.G4AnnulusForestSlotCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRadialSewing

open Set Metric
open CutMeshEqualityPantsChamberTargets CutMeshEqualityPantsCircleInterval
open CutMeshEqualityPantsCappedSectorFibresWave44 (cappedSectorAngle)
open CutMeshEqualityPantsSectorTurnWave44 (sectorTurn sectorTurn_angle)
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalBandAttachmentFibres CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalNormalizedSectorSource
open CutMeshPlanarNormalSourceDiskForestWindow CutMeshPlanarNormalSphereCapInversion
open G4AnnulusForestSlotCoordinates G4AnnulusNormalizedRadialSide
open PeakMarkedChart.AnnularSlit (angle angle_eq_iff)

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

private theorem compressed_circle_eq {n : ℕ} (s : ChamberIndex p q r)
    (a d : Fin (n + 1) → unitInterval) (had : ∀ i, a i < d i)
    (hangle : ∀ j, g ⟨s, j⟩ =
      cappedSectorAngle a d had (orders s).marks j (A.angleChart ⟨s, j⟩))
    (j k : Fin ((orders s).marks.length + 1)) (u v : unitInterval)
    (he : circlePoint (A.angleChart ⟨s, j⟩ u).val = circlePoint (A.angleChart ⟨s, k⟩ v).val) :
    angle (g ⟨s, j⟩ u) = angle (g ⟨s, k⟩ v) := by
  let θ (l : Fin ((orders s).marks.length + 1)) := sectorTurn (orders s).marks l (A.angleChart ⟨s, l⟩)
  have hθ : angle (θ j u) = angle (θ k v) := by
    exact add_left_cancel ((sectorTurn_angle (orders s).marks j (A.angleChart ⟨s, j⟩) u).trans
      (he.trans (sectorTurn_angle (orders s).marks k (A.angleChart ⟨s, k⟩) v).symm))
  rw [hangle j, hangle k]
  change angle (cuffAngle a d had (θ j u)) = angle (cuffAngle a d had (θ k v))
  rcases (angle_eq_iff _ _).mp hθ with h | ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · rw [h]
  · rw [h₀, h₁, cuffAngle_zero, cuffAngle_one]
    exact (angle_eq_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · rw [h₁, h₀, cuffAngle_one, cuffAngle_zero]
    exact (angle_eq_iff _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- Equality of two outer points propagates to every common radial
parameter, including the compressed angles at the two ends of the turn. -/
theorem radial_target_eq_of_outer_eq (N : NormalizedChamberDisk A g hm)
    (cap : (ι → Bool) → Set ℂ) (U : ∀ s, ChamberTarget A g hm cap s)
    (hcompression : ∀ s, capped s = true →
      ∃ (n : ℕ) (a d : Fin (n + 1) → unitInterval) (had : ∀ i, a i < d i),
        ∀ j, g ⟨s, j⟩ = cappedSectorAngle a d had (orders s).marks j (A.angleChart ⟨s, j⟩))
    (P : N.Source → OnePoint ℂ)
    (hP : ∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((U j.1).map j.2 x))
    (j k : ChamberSector orders) (u v t : unitInterval)
    (he : P (radialSide N j u 1) = P (radialSide N k v 1)) :
    P (radialSide N j u t) = P (radialSide N k v t) := by
  obtain ⟨s, j⟩ := j
  obtain ⟨s', k⟩ := k
  let x := (orders s).chart (circlePoint (A.angleChart ⟨s, j⟩ u).val)
  let y := (orders s').chart (circlePoint (A.angleChart ⟨s', k⟩ v).val)
  have hout (l : ChamberSector orders) (w : unitInterval) :
      P (radialSide N l w 1) =
        includeComplex ((orders l.1).chart (circlePoint (A.angleChart l w).val)).val :=
    (hP l _).trans (congrArg includeComplex ((U l.1).outer l.2 w))
  have hxy : x.val = y.val := OnePoint.coe_eq_coe.mp
    ((hout ⟨s, j⟩ u).symm.trans (he.trans (hout ⟨s', k⟩ v)))
  have hs : s = s' := by
    by_contra hne
    have hsval : s.val ≠ s'.val := fun h => hne (Subtype.ext h)
    have hx : x.val ∈ closure (strictChamber p q r s.val) :=
      frontier_subset_closure.trans isClosed_closure.closure_eq.subset x.property
    have hy : y.val ∈ closure (strictChamber p q r s'.val) :=
      frontier_subset_closure.trans isClosed_closure.closure_eq.subset y.property
    exact disjoint_left.mp (strictChamber_closure_disjoint p q r hr hsval) hx (hxy.symm ▸ hy)
  subst s'
  have hangle : circlePoint (A.angleChart ⟨s, j⟩ u).val =
      circlePoint (A.angleChart ⟨s, k⟩ v).val :=
    (orders s).chart.injective (Subtype.ext hxy)
  have hf : (U s).map j (normalizedSectorParameter (g ⟨s, j⟩) (hm ⟨s, j⟩) (capped s) t u) =
      (U s).map k (normalizedSectorParameter (g ⟨s, k⟩) (hm ⟨s, k⟩) (capped s) t v) := by
    refine ((U s).fibre j k t u t v).mpr ⟨rfl, ?_⟩
    by_cases ht : t = 0
    · refine Or.inl ⟨ht, ?_⟩
      cases hc : capped s
      · exact Or.inl rfl
      · obtain ⟨_, a, d, had, h⟩ := hcompression s hc
        exact Or.inr (compressed_circle_eq s a d had h j k u v hangle)
    · exact Or.inr ⟨ht, hangle⟩
  exact (hP ⟨s, j⟩ _).trans ((congrArg includeComplex hf).trans (hP ⟨s, k⟩ _).symm)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRadialSewing
