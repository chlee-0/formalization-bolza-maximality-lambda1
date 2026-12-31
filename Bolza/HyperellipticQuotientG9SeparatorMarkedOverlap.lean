/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorCollarBands
public import Bolza.HyperellipticQuotientG9SeparatorFermiCrossing
import all Bolza.HyperellipticQuotientG9SeparatorCrossingSquare
import Mathlib.Topology.Separation.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorMarkedOverlap

open Set Topology Metric Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesicsLoops MetricPants.LiftedSides
open Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder
open HyperellipticQuotientG9SeparatorCrossingPair HyperellipticQuotientG9SeparatorCenteredCylinder
open HyperellipticQuotientG9SeparatorCollarBands HyperellipticQuotientG9SeparatorFermiCrossing
open HyperellipticQuotientG9SeparatorSignedCayley ThinPartUniformizingAction
open HyperellipticQuotientG9SeparatorCrossingSquare (exists_projection_injOn_ball)
open scoped UpperHalfPlane

variable {X : GenusTwo}

def rectangle (r s : ℝ) : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-s) s

/-- The actual common rectangle, with its sides marked by the two
signed collar coordinates. The first collar attaches across the
second-coordinate sides and the second across the first-coordinate sides. -/
structure MarkedOverlap (P : CrossingPair X) (U : Set X.val.carrier) where
  lift : ℍ
  first : CenteredCylinder P.first lift
  second : CenteredCylinder P.second lift
  r : ℝ
  s : ℝ
  positive_r : 0 < r
  positive_s : 0 < s
  narrow_r : r < first.width
  narrow_s : s < second.width
  map : rectangle r s → X.val.carrier
  embedded : IsEmbedding map
  center : ∀ p : rectangle r s, p.val = (0, 0) → map p = P.center
  first_inside : band first r ⊆ U
  second_inside : band second s ⊆ U
  overlap : range map = band first r ∩ band second s
  first_coordinate : ∀ p : rectangle r s, ∀ q : Radial × UnitAddCircle,
    first.map q = map p → (first.width / 2) * q.1.val = p.val.1
  second_coordinate : ∀ p : rectangle r s, ∀ q : Radial × UnitAddCircle,
    second.map q = map p → (second.width / 2) * q.1.val = p.val.2

private theorem band_pair_inside (P : CrossingPair X) {z : ℍ}
    (A : CenteredCylinder P.first z) (B : CenteredCylinder P.second z)
    {U W : Set X.val.carrier} (hU : IsOpen U) (hW : IsOpen W)
    (hP : P.trace ⊆ U) (hcenter : P.center ∈ W) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a < A.width ∧ b < B.width ∧
      band A a ⊆ U ∧ band B b ⊆ U ∧
      band A a ∩ band B b ⊆ W := by
  let K := range P.first.path ∩ Wᶜ
  let L := range P.second.path
  have hK : IsClosed K := (isCompact_range P.first.path.continuous).isClosed.inter hW.isClosed_compl
  have hL : IsClosed L := (isCompact_range P.second.path.continuous).isClosed
  have hd : Disjoint K L := by
    apply disjoint_left.mpr
    intro w hw hy
    have he : w ∈ range P.first.path ∩ range P.second.path := ⟨hw.1, hy⟩
    rw [P.meeting] at he
    exact hw.2 ((mem_singleton_iff.mp he).symm ▸ hcenter)
  obtain ⟨V, Z, hV, hZ, hKV, hLZ, hVZ⟩ := normal_separation hK hL hd
  have hfirst : range P.first.path ⊆ U ∩ (W ∪ V) := by
    intro p hp
    refine ⟨hP (Or.inl hp), ?_⟩
    by_cases hw : p ∈ W
    · exact Or.inl hw
    · exact Or.inr (hKV ⟨hp, hw⟩)
  have hsecond : L ⊆ U ∩ Z := fun _ hp => ⟨hP (Or.inr hp), hLZ hp⟩
  obtain ⟨a, ha, ha', hA⟩ := exists_band_inside A (hU.inter (hW.union hV)) hfirst
  obtain ⟨b, hb, hb', hB⟩ := exists_band_inside B (hU.inter hZ) hsecond
  refine ⟨a, b, ha, hb, ha', hb', hA.trans inter_subset_left, hB.trans inter_subset_left, ?_⟩
  intro p hp
  rcases (hA hp.1).2 with hw | hv
  · exact hw
  · exact (disjoint_left.mp hVZ hv (hB hp.2).2).elim

private theorem exists_small_rectangle {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (h₀ : (0, 0) ∈ V) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r ≤ a ∧ s ≤ b ∧ rectangle r s ⊆ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV (0, 0) h₀
  refine ⟨min a (ε / 2), min b (ε / 2), lt_min ha (half_pos hε), lt_min hb (half_pos hε),
    min_le_left _ _, min_le_left _ _, ?_⟩
  intro p hp
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff]
  exact ⟨((abs_le.mpr hp.1).trans (min_le_right _ _)).trans_lt (half_lt_self hε),
    ((abs_le.mpr hp.2).trans (min_le_right _ _)).trans_lt (half_lt_self hε)⟩

private theorem rectangle_image {P : CrossingPair X} {z : ℍ}
    (A : CenteredCylinder P.first z) (B : CenteredCylinder P.second z)
    (E : ℍ ≃ₜ (ℝ × ℝ))
    (hE : ∀ w : ℍ, E w = (ThinPartFermi.radius ((nativeSL2 A.frame).symm w),
      ThinPartFermi.radius ((nativeSL2 B.frame).symm w)))
    {V : Set ℍ} {r s : ℝ} (hV : ∀ w ∈ V, |(E w).1| < A.width ∧ |(E w).2| < B.width)
    (hrect : rectangle r s ⊆ E '' V) (hoverlap : band A r ∩ band B s ⊆ X.val.projection '' V) :
    range (fun p : rectangle r s => X.val.projection (E.symm p.val)) =
      band A r ∩ band B s := by
  have hv (p : rectangle r s) : E.symm p.val ∈ V := by
    obtain ⟨w, hw, he⟩ := hrect p.property
    rw [← he, E.symm_apply_apply]
    exact hw
  have hmem (w : ℍ) (hw : w ∈ V) :
      X.val.projection w ∈ band A r ∩ band B s ↔ E w ∈ rectangle r s := by
    obtain ⟨hA, hB⟩ := hV w hw
    rw [hE w] at hA hB
    change X.val.projection w ∈ band A r ∧ X.val.projection w ∈ band B s ↔
      (E w).1 ∈ Icc (-r) r ∧ (E w).2 ∈ Icc (-s) s
    rw [hE w]
    exact and_congr ((mem_band_iff A r w hA).trans abs_le)
      ((mem_band_iff B s w hB).trans abs_le)
  apply Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    apply (hmem _ (hv p)).mpr
    rw [E.apply_symm_apply]
    exact p.property
  · intro p hp
    obtain ⟨w, hw, hw'⟩ := hoverlap hp
    refine ⟨⟨E w, (hmem w hw).mp (hw'.symm ▸ hp)⟩, ?_⟩
    change X.val.projection (E.symm (E w)) = p
    rw [E.symm_apply_apply, hw']

/-- The two narrow closed bands can be chosen with one common rectangle.
Its coordinate functions agree with the two actual collar radii. -/
theorem exists_marked_overlap (P : CrossingPair X) (U : Set X.val.carrier)
    (hU : IsOpen U) (hP : P.trace ⊆ U) : Nonempty (MarkedOverlap P U) := by
  obtain ⟨z, hz⟩ := projection_surjective X.val P.center
  obtain ⟨A⟩ := exists_centered_cylinder P.first z (hz.symm ▸ P.center_mem.1)
  obtain ⟨B⟩ := exists_centered_cylinder P.second z (hz.symm ▸ P.center_mem.2)
  have hco : nativeSL2 A.frame '' vertical ≠ nativeSL2 B.frame '' vertical := by
    intro h
    apply P.traces_ne
    rw [← A.axis_trace, ← B.axis_trace, h]
  obtain ⟨E, hE⟩ := exists_fermi_crossing A.frame B.frame A.axis B.axis hco
  have hr₀ (F : ℍ ≃ᵢ ℍ) (h : z ∈ F '' vertical) :
      ThinPartFermi.radius (F.symm z) = 0 := by
    obtain ⟨w, hw, hwz⟩ := h
    have hre : w.re = 0 := hw
    rw [← hwz, F.symm_apply_apply, ThinPartFermi.radius, hre, zero_div, Real.arsinh_zero]
  have hEz : E z = (0, 0) := by rw [hE, hr₀ _ A.axis, hr₀ _ B.axis]
  obtain ⟨d, hd, hinj⟩ := exists_projection_injOn_ball X.val z
  let V := ball z d ∩ {w : ℍ | |(E w).1| < A.width} ∩ {w : ℍ | |(E w).2| < B.width}
  have hopen : IsOpen V := (isOpen_ball.inter
    (isOpen_lt (continuous_fst.comp E.continuous).abs continuous_const)).inter
    (isOpen_lt (continuous_snd.comp E.continuous).abs continuous_const)
  have hzV : z ∈ V := by
    refine ⟨⟨mem_ball_self hd, ?_⟩, ?_⟩
    · change |(E z).1| < A.width
      simpa only [hEz, abs_zero] using A.positive
    · change |(E z).2| < B.width
      simpa only [hEz, abs_zero] using B.positive
  obtain ⟨a, b, ha, hb, ha', hb', haU, hbU, hab⟩ :=
    band_pair_inside P A B hU (projection_open X.val _ hopen) hP ⟨z, hzV, hz⟩
  obtain ⟨r, s, hr, hs, hra, hsb, hrect⟩ :=
    exists_small_rectangle (E.isOpenMap _ hopen) ⟨z, hzV, hEz⟩ ha hb
  have hloc (w : ℍ) (hw : w ∈ V) : |(E w).1| < A.width ∧ |(E w).2| < B.width :=
    ⟨hw.1.2, hw.2⟩
  have hmap (p : rectangle r s) : E.symm p.val ∈ V := by
    obtain ⟨w, hw, he⟩ := hrect p.property
    rw [← he, E.symm_apply_apply]
    exact hw
  let F : rectangle r s → X.val.carrier := fun p => X.val.projection (E.symm p.val)
  letI compactRectangle : CompactSpace (rectangle r s) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hFc : Continuous F :=
    (projection_continuous X.val).comp (E.symm.continuous.comp continuous_subtypeVal)
  have hFi : Function.Injective F := fun p q h =>
    Subtype.ext (E.symm.injective (hinj (hmap p).1.1 (hmap q).1.1 h))
  have hF : IsEmbedding F := (hFc.isClosedEmbedding hFi).isEmbedding
  refine ⟨⟨z, A, B, r, s, hr, hs, hra.trans_lt ha', hsb.trans_lt hb', F, hF, ?_, (band_mono A hra).trans haU,
    (band_mono B hsb).trans hbU, rectangle_image A B E hE hloc hrect ?_, ?_, ?_⟩⟩
  · intro p hp
    change X.val.projection (E.symm p.val) = P.center
    rw [hp, ← hEz, E.symm_apply_apply]
    exact hz
  · exact (inter_subset_inter (band_mono A hra) (band_mono B hsb)).trans hab
  · intro p q hq
    obtain ⟨hA, _⟩ := hloc _ (hmap p)
    have hp := hE (E.symm p.val)
    rw [E.apply_symm_apply] at hp
    rw [hE (E.symm p.val)] at hA
    exact (radial_eq A _ hA q hq).trans (congrArg Prod.fst hp).symm
  · intro p q hq
    obtain ⟨_, hB⟩ := hloc _ (hmap p)
    have hp := hE (E.symm p.val)
    rw [E.apply_symm_apply] at hp
    rw [hE (E.symm p.val)] at hB
    exact (radial_eq B _ hB q hq).trans (congrArg Prod.snd hp).symm

end Bolza.HyperellipticQuotientG9SeparatorMarkedOverlap
