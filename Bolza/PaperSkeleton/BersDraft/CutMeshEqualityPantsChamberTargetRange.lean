/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsChamberTargets
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorPaste

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsChamberTargetRange

open Set Metric
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalChamberCappedRange CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalFiniteDiskAssembly
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalNormalizedSectorSource CutMeshPlanarNormalSphereCapInversion
open CutMeshEqualityPantsChamberTargets CutMeshEqualityPantsLabelledTargetCaps
open CutMeshEqualityPantsSectorPaste CutMeshEqualityPantsSectorTarget
open CutMeshEqualityPantsCappedSectorFibresWave44 (cappedSectorAngle)

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

private theorem chamberTarget_range_union (K : (ι → Bool) → Set ℂ)
    (T : ∀ s, ChamberTarget A g hm K s) :
    (⋃ j : ChamberSector orders, includeComplex '' range ((T j.1).map j.2)) =
      ⋃ s : ι → Bool, includeComplex '' (closure (strictChamber p q r s) \ interior (K s)) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨⟨s, j⟩, y, hy, rfl⟩ := mem_iUnion.mp hz
    have h : y ∈ ⋃ j, range ((T s).map j) := mem_iUnion.mpr ⟨j, hy⟩
    rw [(T s).chamber_range] at h
    exact mem_iUnion.mpr ⟨s.val, y, h, rfl⟩
  · intro hz
    obtain ⟨s, y, hy, rfl⟩ := mem_iUnion.mp hz
    have hs : (strictChamber p q r s).Nonempty := by
      by_contra h
      have he : closure (strictChamber p q r s) = ∅ := by
        rw [not_nonempty_iff_eq_empty.mp h, closure_empty]
      exact (notMem_empty y) (he ▸ hy.1)
    let s' : ChamberIndex p q r := ⟨s, hs⟩
    have he : y ∈ ⋃ j, range ((T s').map j) := by
      rw [(T s').chamber_range]
      exact hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp he
    exact mem_iUnion.mpr ⟨⟨s', j⟩, y, hj, rfl⟩

private theorem pasted_inner_faces_image (N : NormalizedChamberDisk A g hm)
    (P : N.Source → OnePoint ℂ) (K : (ι → Bool) → Set ℂ) (s : ChamberIndex p q r)
    (T : ChamberTarget A g hm K s) (hb : capped s = true)
    (hg : ∀ j, Continuous (g j))
    (hc : IsClosed (K s.val)) (hsub : K s.val ⊆ interior (closure (strictChamber p q r s.val)))
    (hP : ∀ j x, P (familyPatchPoint N.attach ⟨s, j⟩ x) = includeComplex (T.map j x)) :
    (⋃ j : Fin ((orders s).marks.length + 1),
      range (fun u => P (familyPatchPoint N.attach ⟨s, j⟩
        (normalizedSectorParameter (g ⟨s, j⟩) (hm ⟨s, j⟩) (capped s) 0 u)))) =
      includeComplex '' frontier (K s.val) := by
  rw [← T.cap_range hb (fun j => hg ⟨s, j⟩) hc hsub, image_iUnion]
  apply iUnion_congr
  intro j
  rw [← range_comp]
  exact congrArg range (funext fun u => hP j
    (normalizedSectorParameter (g ⟨s, j⟩) (hm ⟨s, j⟩) (capped s) 0 u))

/-- The pasted map on the normalized disk fills the sphere minus precisely
the three open cap interiors. Its patch equations retain the source
parameters for the forest comparison. -/
theorem exists_pasted_three_cap_map (N : NormalizedChamberDisk A g hm)
    (hpq : ∀ i, p i ≠ q i)
    (hg : ∀ j, Continuous (g j))
    (label : Fin 3 ↪ ChamberIndex p q r) (hlabel : ∀ s, capped s = true ↔ s ∈ range label)
    (cap : Fin 3 → Set ℂ)
    (hcap : ∀ i, IsCompact (cap i) ∧ Convex ℝ (cap i) ∧ (interior (cap i)).Nonempty)
    (hsub : ∀ i, cap i ⊆ interior (closure (strictChamber p q r (label i).val)))
    (hangle : ∀ i, ∃ (n : ℕ) (a d : Fin (n + 1) → unitInterval) (had : ∀ l, a l < d l),
      ∀ j, g ⟨label i, j⟩ =
        cappedSectorAngle a d had (orders (label i)).marks j (A.angleChart ⟨label i, j⟩)) :
    ∃ (T : ∀ s, ChamberTarget A g hm (labelledTargetCap (chamberSignLabel label) cap) s)
      (P : N.Source → OnePoint ℂ), Continuous P ∧
      (∀ x, P (familyBasePoint N.attach x) = attachedBandMap F hR x) ∧
      (∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((T j.1).map j.2 x)) ∧
      range P = (⋃ i, includeComplex '' interior (cap i))ᶜ ∧
      ∀ i, (⋃ j : Fin ((orders (label i)).marks.length + 1),
        range (fun u => P (familyPatchPoint N.attach ⟨label i, j⟩
          (normalizedSectorParameter (g ⟨label i, j⟩) (hm ⟨label i, j⟩) (capped (label i)) 0 u)))) =
          includeComplex '' frontier (cap i) := by
  classical
  let L := chamberSignLabel label
  let K := labelledTargetCap L cap
  let T (s : ChamberIndex p q r) : ChamberTarget A g hm K s :=
    Classical.choice (exists_labelled_chamberTargets A g hm label hlabel cap hcap hsub hangle s)
  have hk (s : ι → Bool) : K s ⊆ interior (closure (strictChamber p q r s)) := by
    by_cases hs : s ∈ range L
    · obtain ⟨i, rfl⟩ := hs
      change labelledTargetCap L cap (L i) ⊆ _
      rw [labelledTargetCap_label]
      exact hsub i
    · change labelledTargetCap L cap s ⊆ _
      rw [labelledTargetCap_empty L cap hs]
      exact empty_subset _
  obtain ⟨P, hP, hb, hs, hrange⟩ := exists_normalizedSectorPaste N
    (fun j => (T j.1).map j.2) (fun j => (T j.1).continuous_map j.2)
    (fun j u => (T j.1).outer j.2 u)
  refine ⟨T, P, hP, hb, hs, ?_, ?_⟩
  · rw [hrange, chamberTarget_range_union K T,
      attachedBand_union_chambers_capped_range F hR hr hpq K hk]
    exact congrArg (fun V : Set (OnePoint ℂ) => Vᶜ) (labelledTargetCap_open_union L cap)
  · intro i
    have hKi : K (label i).val = cap i := labelledTargetCap_label L cap i
    have hclosed : IsClosed (K (label i).val) := hKi.symm ▸ (hcap i).1.isClosed
    rw [← hKi]
    exact pasted_inner_faces_image N P K (label i) (T (label i))
      ((hlabel (label i)).mpr (mem_range_self i)) hg hclosed (hk (label i).val)
      (fun j x => hs ⟨label i, j⟩ x)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsChamberTargetRange
