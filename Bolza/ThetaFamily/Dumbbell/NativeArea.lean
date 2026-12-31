/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.PatchPartition
public import Bolza.ThetaFamily.Dumbbell.Surface
public import Bolza.ThetaFamily.OrbitSurface.PatchVolume
import Bolza.ThetaFamily.OrbitSurface.NativeTransport
import Bolza.PaperSkeleton.GenusExhaustion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.NativeArea

open scoped UpperHalfPlane MatrixGroups ENNReal
open Filter Set _root_.Topology MeasureTheory
open PaperSkeleton.Theta (Lengths Triple)
open PaperSkeleton.Model (area HasGenus GenusTwo)
open ThetaFamily.DoubleAtlasBall
open ThetaFamily.Dumbbell.Quotient ThetaFamily.Dumbbell.Topology ThetaFamily.Dumbbell.PieceChart
open ThetaFamily.Dumbbell.FullAtlas ThetaFamily.Dumbbell.Surface ThetaFamily.Dumbbell.PieceMeasures
open ThetaFamily.Dumbbell.PatchPartition
open ThetaFamily.Developing.DevelopedCover ThetaFamily.OrbitSurface.QuotientIdentification
open ThetaFamily.OrbitSurface.PatchVolume ThetaFamily.OrbitSurface.NativeTransport
open ThinPartAmbientCharts (branch projection_localHomeomorph)
open ThinPartAmbientVolume (metricVolume)
open ThinPartUniformizingAction (nativeSL2)

variable {l : Lengths} {t : Triple}

private theorem exists_volume_patch (D : DevelopedCover (Dumbbell l t) (dumbbellAtlas l t))
    (x : Dumbbell l t) :
    ∃ (z : ℍ) (c : PieceChart l t (fun b j => sewingFrame l b * pieceOrientation j))
        (a : SL(2, ℝ)) (U : Set ℍ),
      IsOpen U ∧ x ∈ D.pr '' U ∧ U ⊆ (branch D.G D.localDisjoint z).target ∧
      ∀ w ∈ U, D.pr w ∈ c.dom ∧ chartTotal c (D.pr w) = nativeSL2 a w := by
  obtain ⟨z, rfl⟩ := D.surjective x
  obtain ⟨c, hc, a, ha⟩ := D.local_mobius z
  change PieceChart l t (fun b j => sewingFrame l b * pieceOrientation j) at c
  change D.pr z ∈ c.dom at hc
  change ∀ᶠ w in 𝓝 z, chartTotal c (D.pr w) = nativeSL2 a w at ha
  have hd : ∀ᶠ w in 𝓝 z, D.pr w ∈ c.dom :=
    (c.isOpen_dom.preimage D.covering.continuous).mem_nhds hc
  obtain ⟨V, hV, hVo, hz⟩ := eventually_nhds_iff.mp (hd.and ha)
  let B := (branch D.G D.localDisjoint z).target
  have hzB : z ∈ B :=
    (projection_localHomeomorph D.G D.localDisjoint).self_mem_localInverseAt_target
  exact ⟨z, c, a, V ∩ B, hVo.inter (branch D.G D.localDisjoint z).open_target,
    ⟨z, ⟨hz, hzB⟩, rfl⟩, inter_subset_right, fun w hw => hV w hw.1⟩

private theorem native_volume_restrict (D : DevelopedCover (Dumbbell l t) (dumbbellAtlas l t))
    (z : ℍ) (c : PieceChart l t (fun b j => sewingFrame l b * pieceOrientation j))
    (a : SL(2, ℝ)) (U : Set ℍ) (ho : IsOpen U)
    (hbranch : U ⊆ (branch D.G D.localDisjoint z).target)
    (hchart : ∀ w ∈ U, D.pr w ∈ c.dom ∧ chartTotal c (D.pr w) = nativeSL2 a w) :
    (Measure.map (orbitHomeomorph D) (metricVolume D.G D.localDisjoint)).restrict (D.pr '' U) =
      (sewnVolume l t).restrict (D.pr '' U) := by
  rw [← developed_patch_volume D z ho hbranch]
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply D.covering.continuous.measurable hS,
    Measure.restrict_apply (D.covering.continuous.measurable hS), Measure.restrict_apply hS]
  have ho' : IsOpen (D.pr '' U) := D.covering.isOpenMap U ho
  have he : D.pr ⁻¹' S ∩ U = D.pr ⁻¹' (S ∩ D.pr '' U) ∩ U := by
    ext w
    exact ⟨fun h => ⟨⟨h.1, ⟨w, h.2, rfl⟩⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [he]
  exact native_piece_partition c a ho.measurableSet (hS.inter ho'.measurableSet) hchart
    inter_subset_right

theorem native_volume_eq_sewn (D : DevelopedCover (Dumbbell l t) (dumbbellAtlas l t)) :
    Measure.map (orbitHomeomorph D) (metricVolume D.G D.localDisjoint) = sewnVolume l t := by
  classical
  choose z c a U ho hx hsub hchart using exists_volume_patch D
  have hc : (univ : Set (Dumbbell l t)) ⊆ ⋃ x, D.pr '' U x :=
    fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => D.pr '' U x)
    (fun x => D.covering.isOpenMap _ (ho x)) hc
  have hcover : (⋃ x ∈ (F : Set (Dumbbell l t)), D.pr '' U x) = univ :=
    eq_univ_of_univ_subset hF
  have h : (Measure.map (orbitHomeomorph D) (metricVolume D.G D.localDisjoint)).restrict
      (⋃ x ∈ (F : Set (Dumbbell l t)), D.pr '' U x) =
      (sewnVolume l t).restrict (⋃ x ∈ (F : Set (Dumbbell l t)), D.pr '' U x) :=
    (Measure.restrict_biUnion_congr F.finite_toSet.countable).mpr
      (fun x _ => native_volume_restrict D (z x) (c x) (a x) (U x) (ho x) (hsub x) (hchart x))
  simpa only [hcover, Measure.restrict_univ] using h

theorem dumbbell_area (l : Lengths) (t : Triple) : area (dumbbellSurface l t) = 4 * Real.pi := by
  let X := dumbbellSurface l t
  have hv : PaperSkeleton.Model.volume X = metricVolume X.group X.disjoint := by
    have h := (quotient_volume X).map_eq
    exact h.symm.trans Measure.map_id
  have ht : Measure.map (dumbbellHomeomorph l t) (PaperSkeleton.Model.volume X) =
      sewnVolume l t := by
    rw [hv]
    exact native_volume_eq_sewn (dumbbellCover l t)
  have hm : (sewnVolume l t) univ = PaperSkeleton.Model.volume X univ := by
    rw [← ht, Measure.map_apply (dumbbellHomeomorph l t).continuous.measurable
      MeasurableSet.univ, preimage_univ]
  change (PaperSkeleton.Model.volume X univ).toReal = _
  rw [← hm, sewnVolume_total]

theorem dumbbell_hasGenusTwo (l : Lengths) (t : Triple) :
    HasGenus (dumbbellSurface l t) 2 :=
  PaperSkeleton.GenusExhaustion.hasGenusTwo_of_area_eq_four_pi _ (dumbbell_area l t)

def dumbbellFamily (l : Lengths) (t : Triple) : GenusTwo :=
  ⟨dumbbellSurface l t, dumbbell_hasGenusTwo l t⟩

end Bolza.ThetaFamily.Dumbbell.NativeArea
