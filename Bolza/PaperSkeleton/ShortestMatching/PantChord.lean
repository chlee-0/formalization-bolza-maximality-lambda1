/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.DevelopedChord
import Bolza.PaperSkeleton.ShortestMatching.SeamPathDistance

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.PantChord

open Set Model Theta
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientBranchProjection (projectCover)
open BersDraft.HyperellipticQuotientBranchArc (BranchArc project_mem_branch_values)
open BersDraft.HyperellipticQuotientSphereThetaFibers (pantMap pantMap_eq_iff modelHomeomorph)
open BersDraft.HyperellipticQuotientThetaSwapModel
open HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.DoubleCuffs ThetaFamily.DoubleSwap
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open scoped UpperHalfPlane

private theorem cuff_of_same_projection {l : Lengths} {t : Triple}
    {p q : Pants (thetaHexagon l)} {i : Fin 3}
    (hq : q ∈ range (cuffParam (thetaHexagon l) i)) (he : pantMap l t p = pantMap l t q) :
    p ∈ range (cuffParam (thetaHexagon l) i) := by
  rcases (pantMap_eq_iff l t p q).mp he with rfl | ⟨j, s, hp, hpair⟩
  · exact hq
  have hqj : q ∈ range (cuffParam (thetaHexagon l) j) := ⟨_, hpair.symm⟩
  have hji : j = i := by
    by_contra hji
    exact (disjoint_left.mp (cuffParam_disjoint (thetaHexagon l) hji)) hqj hq
  subst j
  exact ⟨s, hp.symm⟩

private theorem cuff_of_branch_projection {l : Lengths} {t : Triple}
    {p : Pants (thetaHexagon l)}
    (hp : pantMap l t p ∈ project (thetaHyperelliptic l t) '' fixedPoints (thetaHyperelliptic l t)) :
    ∃ i : Fin 3, p ∈ range (cuffParam (thetaHexagon l) i) := by
  let E := modelHomeomorph l t
  let z := E.symm (incl (thetaHexagon l) t false p)
  have hz : z ∈ fixedPoints (thetaHyperelliptic l t) :=
    (project_mem_branch_values _ z).mp hp
  have hfixed : thetaSwap l t z = z :=
    (thetaHyperelliptic_apply l t z).symm.trans hz
  have hsw := (thetaSwap_conj l t z).symm.trans (congrArg E hfixed)
  have he : swap (thetaHexagon l) t (incl (thetaHexagon l) t false p) =
      incl (thetaHexagon l) t false p := by
    change swap (thetaHexagon l) t (E z) = E z at hsw
    simpa only [z, E.apply_symm_apply] using hsw
  rw [swap_incl, Bool.not_false, incl_eq_iff] at he
  rcases he with ⟨hbad, _⟩ | ⟨_, i, s, hi, _⟩
  · cases hbad
  · exact ⟨i, s, hi.symm⟩

/-- The developed chord is a branch arc when its embedded pant representative
runs between distinct cuffs and its interior misses all cuffs. The quotient
marking preserves the native branch values. -/
def branchArc_of_pant_path {X : GenusTwo} {h : Hyperelliptic X} {l : Lengths} {t : Triple}
    (Q : Space h ≃ₜ Space (thetaHyperelliptic l t))
    (hbranch : Q '' (project h '' fixedPoints h) =
      project (thetaHyperelliptic l t) '' fixedPoints (thetaHyperelliptic l t))
    (F : ℝ → ℍ) (hF : Isometry F) {L : ℝ} (hL : 0 < L)
    (p : unitInterval → Pants (thetaHexagon l)) (hp : Function.Injective p)
    (hdev : ∀ u : unitInterval, Q (projectCover h (F (L * u))) = pantMap l t (p u))
    {i j : Fin 3} (hij : i ≠ j)
    (h0 : p 0 ∈ range (cuffParam (thetaHexagon l) i))
    (h1 : p 1 ∈ range (cuffParam (thetaHexagon l) j))
    (hinterior : ∀ u : unitInterval, u ≠ 0 → u ≠ 1 →
      ∀ k : Fin 3, p u ∉ range (cuffParam (thetaHexagon l) k))
    (hfix0 : X.val.projection (F 0) ∈ fixedPoints h)
    (hfix1 : X.val.projection (F L) ∈ fixedPoints h) :
    BranchArc h (projectCover h (F 0)) (projectCover h (F L)) := by
  apply DevelopedChord.branchArc h F hF hL
  · intro u v he
    have hev := congrArg Q he
    rw [hdev, hdev] at hev
    rcases (pantMap_eq_iff l t (p u) (p v)).mp hev with hpeq | ⟨k, s, hu, hv⟩
    · exact hp hpeq
    have huk : p u ∈ range (cuffParam (thetaHexagon l) k) := ⟨s, hu.symm⟩
    have hvk : p v ∈ range (cuffParam (thetaHexagon l) k) := ⟨_, hv.symm⟩
    have hend (w : unitInterval) (hw : p w ∈ range (cuffParam (thetaHexagon l) k)) :
        w = 0 ∨ w = 1 := by
      by_contra hn
      push_neg at hn
      exact hinterior w hn.1 hn.2 k hw
    rcases hend u huk with rfl | rfl <;> rcases hend v hvk with rfl | rfl
    · rfl
    · have hki : k = i := by
        by_contra hki
        exact disjoint_left.mp (cuffParam_disjoint (thetaHexagon l) hki) huk h0
      subst k
      exact (disjoint_left.mp (cuffParam_disjoint (thetaHexagon l) hij) hvk h1).elim
    · have hki : k = i := by
        by_contra hki
        exact disjoint_left.mp (cuffParam_disjoint (thetaHexagon l) hki) hvk h0
      subst k
      exact (disjoint_left.mp (cuffParam_disjoint (thetaHexagon l) hij) huk h1).elim
    · rfl
  · intro u
    constructor
    · intro hfix
      have hproj : pantMap l t (p u) ∈
          project (thetaHyperelliptic l t) '' fixedPoints (thetaHyperelliptic l t) := by
        rw [← hbranch, ← hdev u]
        exact mem_image_of_mem Q (mem_image_of_mem (project h) hfix)
      obtain ⟨k, hk⟩ := cuff_of_branch_projection hproj
      by_contra hn
      push_neg at hn
      exact hinterior u hn.1 hn.2 k hk
    · rintro (rfl | rfl)
      · simpa using hfix0
      · simpa using hfix1

/-- A projected pant chord can meet the image of its starting cuff only
at its first endpoint. -/
theorem intersection_start_cuff {l : Lengths} {t : Triple}
    (p : unitInterval → Pants (thetaHexagon l)) {i j : Fin 3} (hij : i ≠ j)
    (h0 : p 0 ∈ range (cuffParam (thetaHexagon l) i))
    (h1 : p 1 ∈ range (cuffParam (thetaHexagon l) j))
    (hinterior : ∀ u : unitInterval, u ≠ 0 → u ≠ 1 →
      p u ∉ range (cuffParam (thetaHexagon l) i)) :
    range (pantMap l t ∘ p) ∩ pantMap l t '' range (cuffParam (thetaHexagon l) i) =
      {pantMap l t (p 0)} := by
  ext z
  constructor
  · rintro ⟨⟨u, rfl⟩, ⟨q, hq, hproj⟩⟩
    have hpu := cuff_of_same_projection hq hproj.symm
    have hu : u = 0 := by
      by_contra hn
      by_cases hlast : u = 1
      · exact disjoint_left.mp (cuffParam_disjoint (thetaHexagon l) hij) (hlast ▸ hpu) h1
      · exact hinterior u hn hlast hpu
    subst u
    exact mem_singleton _
  · rintro (rfl : z = pantMap l t (p 0))
    exact ⟨mem_range_self 0, mem_image_of_mem _ h0⟩

end Bolza.PaperSkeleton.ShortestMatching.PantChord

#print axioms Bolza.PaperSkeleton.ShortestMatching.PantChord.branchArc_of_pant_path
#print axioms Bolza.PaperSkeleton.ShortestMatching.PantChord.intersection_start_cuff
