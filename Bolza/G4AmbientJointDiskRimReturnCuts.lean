/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimReturnFeet
public import Bolza.G4AmbientJointDiskRimSectorCut

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimReturnCuts

open Set TauCeti
open G4AmbientJointDiskArmBracket (ArmBracket)
open G4AmbientJointDiskRimSectorCut (span_is_sector_crosscut)
open G4TorusSidesReturnSpan (spanPath range_spanPath injective_spanPath)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)

private theorem reverse_span_cut (G : C(ℝ, ℂ)) (hi : Function.Injective G)
    {a b : ℝ} (hab : a < b) {J : Set ℂ} (hJ : IsJordanCurve J)
    (ha : G a ∈ J) (hb : G b ∈ J) (hopen : G '' Ioo a b ⊆ inside J) :
    (spanPath G b a).IsCrosscut (inside J) := by
  have hs := injective_spanPath G hi hab.ne.symm
  have hf : frontier (inside J) = J := hJ.frontier_filledHull_sdiff
  rw [Path.isCrosscut_def, hf]
  refine ⟨hs, hb, ha, fun t ht => ?_⟩
  have hz : spanPath G b a t ∈ range (spanPath G b a) \ {G b, G a} := by
    rw [← Path.image_Ioo_eq_range_sdiff_endpoints hs]
    exact mem_image_of_mem _ ht
  rw [range_spanPath, uIcc_of_ge hab.le] at hz
  obtain ⟨u, hu, he⟩ := hz.1
  have ha' : a ≠ u := fun h => hz.2 (Or.inr (he.symm.trans (congrArg G h.symm)))
  have hb' : u ≠ b := fun h => hz.2 (Or.inl (he.symm.trans (congrArg G h)))
  exact hopen ⟨u, ⟨lt_of_le_of_ne hu.1 ha', lt_of_le_of_ne hu.2 hb'⟩, he⟩

/-- Orient both actual second-lift arms outwards from the inner
rim. The arms are proper cuts of their assigned sectors and their
closed ranges are disjoint even if they are assigned to one sector. -/
theorem return_arms_are_cuts (G : C(ℝ, ℂ)) (hi : Function.Injective G)
    {u v : ℝ} (hne : u ≠ v) {O J K : Set ℂ}
    (B : ArmBracket G u v O) (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
    (ha₀ : G B.low ∈ J) (ha₁ : G (min u v) ∈ J)
    (hA : G '' Ioo B.low (min u v) ⊆ inside J)
    (hb₀ : G (max u v) ∈ K) (hb₁ : G B.high ∈ K)
    (hB : G '' Ioo (max u v) B.high ⊆ inside K) :
    let a := spanPath G (min u v) B.low
    let b := spanPath G (max u v) B.high
    a.IsCrosscut (inside J) ∧ b.IsCrosscut (inside K) ∧ Disjoint (range a) (range b) := by
  dsimp only
  refine ⟨reverse_span_cut G hi B.low_lt hJ ha₀ ha₁ hA,
    span_is_sector_crosscut G hi B.high_gt hK hb₀ hb₁ hB, ?_⟩
  rw [range_spanPath, range_spanPath, uIcc_of_ge B.low_lt.le, uIcc_of_le B.high_gt.le]
  have huv : min u v < max u v := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [min_eq_left h.le, max_eq_right h.le] using h
    · simpa only [min_eq_right h.le, max_eq_left h.le] using h
  apply disjoint_left.mpr
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
  have ht' : t = s := hi he
  subst t
  exact huv.not_ge (ht.1.trans hs.2)

end Bolza.G4AmbientJointDiskRimReturnCuts
