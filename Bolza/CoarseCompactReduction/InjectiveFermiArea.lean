/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.SurfaceArea.NullTrace
import Mathlib.MeasureTheory.Constructions.Polish.Basic

public section
set_option autoImplicit false

namespace Bolza.CoarseCompactReduction.InjectiveFermiArea

open MeasureTheory Set
open scoped ENNReal MatrixGroups UpperHalfPlane
open PaperSkeleton.Model (Surface)
open ThinPartFermi (Plane lift_continuous)
open ThinPartUniformizingAction (nativeSL2)
open ThinPartAmbientCharts (branch)
open ThinBalancedCut.SurfaceArea (normalLift normalMap normalMap_measurable normal_patch_map)

private theorem measure_patch_image (X : Surface) {s : ℝ} (m : SL(2, ℝ)) (hs : 0 < s)
    (z : ℍ) (P : Set Plane) (hP : MeasurableSet P)
    (hz : normalLift s m '' P ⊆ (branch X.group X.disjoint z).target) :
    PaperSkeleton.Model.volume X (normalMap X s m '' P) = ThinPartFermiVolume.area s P := by
  have hmap := normal_patch_map X s m hs z P hP hz
  have h := congrArg (fun ν : Measure X.carrier => ν univ) hmap
  simpa only [Measure.map_apply (normalMap_measurable X s m hs) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] using h.symm

/-- Change of variables on an injective part of the native projection of a
Fermi chart. The branch partition measures every point exactly once. -/
theorem measure_image (X : Surface) {s : ℝ} (m : SL(2, ℝ)) (hs : 0 < s)
    (Q : Set Plane) (hQ : MeasurableSet Q) (hinj : InjOn (normalMap X s m) Q) :
    PaperSkeleton.Model.volume X (normalMap X s m '' Q) = ThinPartFermiVolume.area s Q := by
  obtain ⟨z, hz⟩ := ThinBalancedCut.SurfaceArea.NullTrace.countable_branches X
  let B (n : ℕ) : Set Plane := Q ∩ normalLift s m ⁻¹' (branch X.group X.disjoint (z n)).target
  let P := disjointed B
  let F := normalMap X s m
  have hlift : Continuous (normalLift s m) :=
    (nativeSL2 m).continuous.comp (lift_continuous s)
  have hF : Continuous F := X.localDiffeo.contMDiff.continuous.comp hlift
  have hB (n : ℕ) : MeasurableSet (B n) :=
    hQ.inter (hlift.measurable (branch X.group X.disjoint (z n)).open_target.measurableSet)
  have hP : ∀ n, MeasurableSet (P n) := MeasurableSet.disjointed hB
  have hPQ (n : ℕ) : P n ⊆ Q := fun _ hp => (disjointed_le B n hp).1
  have hcover : (⋃ n, P n) = Q := by
    change (⋃ n, disjointed B n) = Q
    rw [iUnion_disjointed]
    apply Subset.antisymm (iUnion_subset fun n => inter_subset_left)
    intro p hp
    have hu : normalLift s m p ∈ ⋃ n, (branch X.group X.disjoint (z n)).target := by
      rw [hz]
      exact mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨n, ⟨hp, hn⟩⟩
  have hdisj : Pairwise (fun i j => Disjoint (P i) (P j)) := disjoint_disjointed B
  have himg : Pairwise (fun i j => Disjoint (F '' P i) (F '' P j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    have hpq := hinj (hPQ j hq) (hPQ i hp) he
    exact Set.disjoint_left.mp (hdisj hij) hp (hpq ▸ hq)
  have hpatch (n : ℕ) :
      PaperSkeleton.Model.volume X (F '' P n) = ThinPartFermiVolume.area s (P n) := by
    apply measure_patch_image X m hs (z n) (P n) (hP n)
    rintro _ ⟨p, hp, rfl⟩
    exact (disjointed_le B n hp).2
  have hmimg (n : ℕ) : MeasurableSet (F '' P n) :=
    (hP n).image_of_continuousOn_injOn hF.continuousOn (hinj.mono (hPQ n))
  rw [← hcover, image_iUnion, measure_iUnion himg hmimg, measure_iUnion hdisj hP]
  exact tsum_congr hpatch

end Bolza.CoarseCompactReduction.InjectiveFermiArea
