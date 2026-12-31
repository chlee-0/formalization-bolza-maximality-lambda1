/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.OrbitSurface.PieceVolume
public import Bolza.ThetaFamily.OrbitSurface.PatchVolume
public import Bolza.ThetaFamily.OrbitSurface.DoubleNativeVolume
public import Bolza.PaperSkeleton.GenusExhaustion

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.DoubleArea

open scoped UpperHalfPlane MatrixGroups ENNReal
open Filter Set Topology MeasureTheory
open HyperbolicPolygons.Hexagon
open PaperSkeleton.Theta (Lengths Triple)
open PaperSkeleton.Model (HasGenus area)
open ThetaFamily.Double
open ThetaFamily.Developing.DevelopedCover
open ThetaFamily.DoubleAtlasPieceChart
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.QuotientIdentification
open ThetaFamily.OrbitSurface.PatchVolume
open ThetaFamily.OrbitSurface.DoubleVolumeData
open ThetaFamily.OrbitSurface.DoubleNativeVolume
open ThetaFamily.OrbitSurface.PieceVolume
open ThinPartAmbientCharts (branch projection_localHomeomorph)
open ThinPartAmbientVolume (metricVolume)
open ThinPartUniformizingAction (nativeSL2)

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ}

/-- Near every point of the sewn double, the positive development has a
single native inverse branch in one concrete G3f piece chart. -/
theorem exists_piece_volume_patch (D : DevelopedCover (Double H t) (pieceAtlas H t))
    (x : Double H t) :
    ∃ (z : ℍ) (c : PieceChart H t) (a : SL(2, ℝ)) (U : Set ℍ),
      IsOpen U ∧ x ∈ D.pr '' U ∧ U ⊆ (branch D.G D.localDisjoint z).target ∧
      ∀ w ∈ U, D.pr w ∈ c.dom ∧ chartTotal c (D.pr w) = nativeSL2 a w := by
  obtain ⟨z, rfl⟩ := D.surjective x
  obtain ⟨c, hc, a, ha⟩ := D.local_mobius z
  change PieceChart H t at c
  change D.pr z ∈ c.dom at hc
  change ∀ᶠ w in 𝓝 z, chartTotal c (D.pr w) = nativeSL2 a w at ha
  have hd : ∀ᶠ w in 𝓝 z, D.pr w ∈ c.dom :=
    (c.isOpen_dom.preimage D.covering.continuous).mem_nhds hc
  obtain ⟨V, hV, hVo, hz⟩ := eventually_nhds_iff.mp (hd.and ha)
  let B := (branch D.G D.localDisjoint z).target
  have hzB : z ∈ B :=
    (projection_localHomeomorph D.G D.localDisjoint).self_mem_localInverseAt_target
  exact ⟨z, c, a, V ∩ B,
    hVo.inter (branch D.G D.localDisjoint z).open_target,
    ⟨z, ⟨hz, hzB⟩, rfl⟩, inter_subset_right, fun w hw => hV w hw.1⟩

/-- The native quotient measure on the double agrees locally with the sum of
the four transported closed hexagon measures. -/
theorem native_volume_restrict (D : DevelopedCover (Double H t) (pieceAtlas H t))
    (z : ℍ) (c : PieceChart H t) (a : SL(2, ℝ)) (U : Set ℍ) (ho : IsOpen U)
    (hbranch : U ⊆ (branch D.G D.localDisjoint z).target)
    (hchart : ∀ w ∈ U, D.pr w ∈ c.dom ∧ chartTotal c (D.pr w) = nativeSL2 a w) :
    (Measure.map (orbitHomeomorph D) (metricVolume D.G D.localDisjoint)).restrict (D.pr '' U) =
      (sewnVolume H t).restrict (D.pr '' U) := by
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
  exact native_piece_partition D c a U hchart _ (hS.inter ho'.measurableSet) inter_subset_right

/-- The native volume of the quotient is the stated sum of the pants measures
on the entire sewn double. -/
theorem native_volume_eq_sewn (D : DevelopedCover (Double H t) (pieceAtlas H t)) :
    Measure.map (orbitHomeomorph D) (metricVolume D.G D.localDisjoint) = sewnVolume H t := by
  classical
  choose z c a U ho hx hsub hchart using exists_piece_volume_patch D
  have hc : (univ : Set (Double H t)) ⊆ ⋃ x, D.pr '' U x :=
    fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => D.pr '' U x)
    (fun x => D.covering.isOpenMap _ (ho x)) hc
  have hcover : (⋃ x ∈ (F : Set (Double H t)), D.pr '' U x) = univ :=
    eq_univ_of_univ_subset hF
  have h : (Measure.map (orbitHomeomorph D) (metricVolume D.G D.localDisjoint)).restrict
      (⋃ x ∈ (F : Set (Double H t)), D.pr '' U x) =
      (sewnVolume H t).restrict (⋃ x ∈ (F : Set (Double H t)), D.pr '' U x) :=
    (Measure.restrict_biUnion_congr F.finite_toSet.countable).mpr
      (fun x _ => native_volume_restrict D (z x) (c x) (a x) (U x) (ho x) (hsub x) (hchart x))
  simpa only [hcover, Measure.restrict_univ] using h

theorem closedDouble_volume_transport (l : Lengths) (t : Triple) :
    closedDoubleNativeVolume l t = sewnVolume (thetaHexagon l) t := by
  calc
    _ = Measure.map (closedDoubleHomeomorph l t)
        (metricVolume (closedDoubleSurface l t).group (closedDoubleSurface l t).disjoint) :=
      congrArg (Measure.map (closedDoubleHomeomorph l t)) (closedDouble_volume_eq_native l t)
    _ = _ := native_volume_eq_sewn (pieceCover (thetaHexagon l) t)

theorem closedDouble_area (l : Lengths) (t : Triple) :
    area (closedDoubleSurface l t) = 4 * Real.pi := by
  have hm : (closedDoubleNativeVolume l t) univ =
      PaperSkeleton.Model.volume (closedDoubleSurface l t) univ := by
    rw [closedDoubleNativeVolume,
      Measure.map_apply (closedDoubleHomeomorph l t).continuous.measurable
        MeasurableSet.univ, preimage_univ]
  change (PaperSkeleton.Model.volume (closedDoubleSurface l t) univ).toReal = _
  rw [← hm, closedDouble_volume_transport, sewnVolume_total]

theorem closedDouble_hasGenusTwo (l : Lengths) (t : Triple) :
    HasGenus (closedDoubleSurface l t) 2 :=
  PaperSkeleton.GenusExhaustion.hasGenusTwo_of_area_eq_four_pi _
    (closedDouble_area l t)

end Bolza.ThetaFamily.OrbitSurface.DoubleArea
