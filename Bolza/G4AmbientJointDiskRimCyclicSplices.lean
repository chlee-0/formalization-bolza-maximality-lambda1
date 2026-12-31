/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimSameSector
import Bolza.G4AmbientJointDiskRimSecondCut

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimCyclicSplices

open Set TauCeti
open G4AmbientJointDiskRimSameSector (splice_two_in_one_sector)
open G4AmbientJointDiskRimSecondCut (initial_span_meet_neighbor)
open G4AmbientJointDiskRimSpliceCells (SectorPath inside_mono_of_hull_subset)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside inside_open)

private theorem inside_disjoint_hull {J K : Set ℂ} (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
    (h : Disjoint (inside J) (inside K)) : Disjoint (inside J) (filledHull K) := by
  refine disjoint_left.mpr fun z hz hk => ?_
  have hcl : closure (inside K) = filledHull K := hK.closure_filledHull_sdiff
  have hsub : inside K ⊆ (inside J)ᶜ := fun _ hv hv' => disjoint_left.mp h hv' hv
  exact closure_minimal hsub (inside_open hJ).isClosed_compl (hcl.symm.subset hk) hz

/-- Two closed sectors with disjoint interiors share only points
on both rims. -/
theorem hull_overlap_on_rims {J K : Set ℂ} (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
    (hd : Disjoint (inside J) (inside K)) : filledHull J ∩ filledHull K ⊆ J ∩ K := by
  intro z hz
  exact ⟨Classical.byContradiction fun h =>
      disjoint_left.mp (inside_disjoint_hull hJ hK hd) ⟨hz.1, h⟩ hz.2,
    Classical.byContradiction fun h =>
      disjoint_left.mp (inside_disjoint_hull hK hJ hd.symm) ⟨hz.2, h⟩ hz.1⟩

private theorem cut_open_disjoint {J K : Set ℂ} (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
    (h : Disjoint (inside J) (inside K)) {x y : ℂ} (p : Path x y)
    (hp : p.IsCrosscut (inside J)) : Disjoint (p '' Ioo (0 : unitInterval) 1) (filledHull K) :=
  (inside_disjoint_hull hJ hK h).mono_left (by
    rintro _ ⟨t, ht, rfl⟩
    exact hp.mapsTo_interior ht)

/-- The four paths after both splices, indexed along their cyclic
join. Each path carries its exact closed-sector trace. -/
structure FourSectorPaths (W T Ω Γ : Set ℂ) where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  first : SectorPath W T a b
  second : SectorPath W T b c
  third : SectorPath W T c d
  fourth : SectorPath W T d a
  cover : (first.hull ∪ second.hull) ∪ (third.hull ∪ fourth.hull) = Ω
  rim_cover : (first.rim ∪ second.rim) ∪ (third.rim ∪ fourth.rim) = Γ
  disjoint_first_second : Disjoint (inside first.rim) (inside second.rim)
  disjoint_first_third : Disjoint (inside first.rim) (inside third.rim)
  disjoint_first_fourth : Disjoint (inside first.rim) (inside fourth.rim)
  disjoint_second_third : Disjoint (inside second.rim) (inside third.rim)
  disjoint_second_fourth : Disjoint (inside second.rim) (inside fourth.rim)
  disjoint_third_fourth : Disjoint (inside third.rim) (inside fourth.rim)

/-- Insert both outgoing arms into the two initial sectors. The
paths are returned in cyclic order for either placement of the
second arm. The only marks are the old pair and the new two. -/
theorem exists_cyclic_splices {W T : Set ℂ} {l r x y v w : ℂ}
    (A : SectorPath W T l r) (B : SectorPath W T r l) (hW : IsOpen W)
    (hd : Disjoint (inside A.rim) (inside B.rim))
    (p : Path x y) (q : Path v w) (hp : p.IsCrosscut (inside A.rim))
    (hq : q.IsCrosscut (inside A.rim) ∨ q.IsCrosscut (inside B.rim))
    (hdis : Disjoint (range q) (range p))
    (hx : x ∈ range A.arc) (hva : v ∈ range A.arc) (hvb : v ∈ range B.arc)
    (hxl : x ≠ l) (hxr : x ≠ r) (hvl : v ≠ l) (hvr : v ≠ r) (hy : y ∉ W) (hw : w ∉ W) :
    ∃ (s t : unitInterval)
      (F : FourSectorPaths W ((T ∪ p '' Icc 0 s) ∪ q '' Icc 0 t)
        (A.hull ∪ B.hull) ((A.rim ∪ B.rim) ∪ (range p ∪ range q))),
      0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
      ({F.a, F.b, F.c, F.d} : Set ℂ) = {l, r, p s, q t} := by
  have hxT : x ∈ T := (A.trace.symm.subset hx).1
  have hvT : v ∈ T := (A.trace.symm.subset hva).1
  have hpB := cut_open_disjoint A.jordan B.jordan hd p hp
  rcases hq with hq | hq
  · obtain ⟨s, t, j, L, M, R, hs₀, hs₁, ht₀, ht₁, hc, hLM, hLR, hMR, hRims⟩ :=
      splice_two_in_one_sector A hW p q hp hq hdis hx hxl hxr hy hva hvl hvr hw
    let B₁ := B.addSpan (initial_span_meet_neighbor p hpB hxT hs₁)
    have hqB := cut_open_disjoint A.jordan B.jordan hd q hq
    let B₂ := B₁.addSpan (initial_span_meet_neighbor q hqB (Or.inl hvT) ht₁)
    have hcover : (L.hull ∪ M.hull) ∪ (R.hull ∪ B₂.hull) = A.hull ∪ B.hull := by
      rw [← union_assoc, hc] <;> rfl
    have hRim : (L.rim ∪ M.rim) ∪ (R.rim ∪ B₂.rim) =
        (A.rim ∪ B.rim) ∪ (range p ∪ range q) := by
      change (L.rim ∪ M.rim) ∪ (R.rim ∪ B.rim) = _
      rw [← union_assoc, hRims]
      ac_rfl
    have hL := inside_mono_of_hull_subset L.jordan A.jordan
      (subset_union_left.trans (subset_union_left.trans hc.subset))
    have hM := inside_mono_of_hull_subset M.jordan A.jordan
      (subset_union_right.trans (subset_union_left.trans hc.subset))
    have hR := inside_mono_of_hull_subset R.jordan A.jordan (subset_union_right.trans hc.subset)
    let F : FourSectorPaths W ((T ∪ p '' Icc 0 s) ∪ q '' Icc 0 t)
        (A.hull ∪ B.hull) ((A.rim ∪ B.rim) ∪ (range p ∪ range q)) :=
      ⟨l, (if j then q t else p s), (if j then p s else q t), r, L, M, R, B₂, hcover, hRim,
        hLM, hLR, hd.mono_left hL, hMR, hd.mono_left hM, hd.mono_left hR⟩
    refine ⟨s, t, F, hs₀, hs₁, ht₀, ht₁, ?_⟩
    ext z
    cases j <;> simp [F, or_assoc, or_comm, or_left_comm]
  · obtain ⟨_, _, s, L, M, hs₀, hs₁, _, _, hLM, _, hdLM, hrLM⟩ := A.split hW p hp hx hxl hxr hy
    let B₁ := B.addSpan (initial_span_meet_neighbor p hpB hxT hs₁)
    have hq₁ : q.IsCrosscut (inside B₁.rim) := hq
    obtain ⟨_, _, t, R, D, ht₀, ht₁, _, _, hRD, _, hdRD, hrRD⟩ := B₁.split hW q hq₁ hvb hvr hvl hw
    have hqA := cut_open_disjoint B.jordan A.jordan hd.symm q hq
    have hqL := hqA.mono_right (subset_union_left.trans hLM.subset)
    have hqM := hqA.mono_right (subset_union_right.trans hLM.subset)
    let L₁ := L.addSpan (initial_span_meet_neighbor q hqL (Or.inl hvT) ht₁)
    let M₁ := M.addSpan (initial_span_meet_neighbor q hqM (Or.inl hvT) ht₁)
    have hcover : (L₁.hull ∪ M₁.hull) ∪ (R.hull ∪ D.hull) = A.hull ∪ B.hull := by
      change (L.hull ∪ M.hull) ∪ (R.hull ∪ D.hull) = _
      rw [hLM, hRD] <;> rfl
    have hRim : (L₁.rim ∪ M₁.rim) ∪ (R.rim ∪ D.rim) =
        (A.rim ∪ B.rim) ∪ (range p ∪ range q) := by
      change (L.rim ∪ M.rim) ∪ (R.rim ∪ D.rim) = _
      rw [hrLM, hrRD]
      change (A.rim ∪ range p) ∪ (B.rim ∪ range q) = _
      ac_rfl
    have hL := inside_mono_of_hull_subset L.jordan A.jordan (subset_union_left.trans hLM.subset)
    have hM := inside_mono_of_hull_subset M.jordan A.jordan (subset_union_right.trans hLM.subset)
    have hR := inside_mono_of_hull_subset R.jordan B.jordan (subset_union_left.trans hRD.subset)
    have hD := inside_mono_of_hull_subset D.jordan B.jordan (subset_union_right.trans hRD.subset)
    let F : FourSectorPaths W ((T ∪ p '' Icc 0 s) ∪ q '' Icc 0 t)
        (A.hull ∪ B.hull) ((A.rim ∪ B.rim) ∪ (range p ∪ range q)) :=
      ⟨l, p s, r, q t, L₁, M₁, R, D, hcover, hRim, hdLM, hd.mono hL hR,
        hd.mono hL hD, hd.mono hM hR, hd.mono hM hD, hdRD⟩
    refine ⟨s, t, F, hs₀, hs₁, ht₀, ht₁, ?_⟩
    ext z
    simp [F, or_assoc, or_comm, or_left_comm]

/-- No open sector contains a point of the union of the four rims.
For the actual cycle that union contains all four closed arms. -/
theorem FourSectorPaths.open_sectors_avoid_rims {W T Ω Γ : Set ℂ}
    (D : FourSectorPaths W T Ω Γ) :
    Disjoint (inside D.first.rim) Γ ∧ Disjoint (inside D.second.rim) Γ ∧
      Disjoint (inside D.third.rim) Γ ∧ Disjoint (inside D.fourth.rim) Γ := by
  have hR {J K : Set ℂ} (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
      (hd : Disjoint (inside J) (inside K)) : Disjoint (inside J) K :=
    (inside_disjoint_hull hJ hK hd).mono_right subset_filledHull
  have hself (J : Set ℂ) : Disjoint (inside J) J :=
    disjoint_left.mpr fun _ h hz => h.2 hz
  have h₁₂ := hR D.first.jordan D.second.jordan D.disjoint_first_second
  have h₁₃ := hR D.first.jordan D.third.jordan D.disjoint_first_third
  have h₁₄ := hR D.first.jordan D.fourth.jordan D.disjoint_first_fourth
  have h₂₁ := hR D.second.jordan D.first.jordan D.disjoint_first_second.symm
  have h₂₃ := hR D.second.jordan D.third.jordan D.disjoint_second_third
  have h₂₄ := hR D.second.jordan D.fourth.jordan D.disjoint_second_fourth
  have h₃₁ := hR D.third.jordan D.first.jordan D.disjoint_first_third.symm
  have h₃₂ := hR D.third.jordan D.second.jordan D.disjoint_second_third.symm
  have h₃₄ := hR D.third.jordan D.fourth.jordan D.disjoint_third_fourth
  have h₄₁ := hR D.fourth.jordan D.first.jordan D.disjoint_first_fourth.symm
  have h₄₂ := hR D.fourth.jordan D.second.jordan D.disjoint_second_fourth.symm
  have h₄₃ := hR D.fourth.jordan D.third.jordan D.disjoint_third_fourth.symm
  have avoid (J : Set ℂ) (h₁ : Disjoint (inside J) D.first.rim)
      (h₂ : Disjoint (inside J) D.second.rim) (h₃ : Disjoint (inside J) D.third.rim)
      (h₄ : Disjoint (inside J) D.fourth.rim) : Disjoint (inside J) Γ := by
    have h : Disjoint (inside J)
        ((D.first.rim ∪ D.second.rim) ∪ (D.third.rim ∪ D.fourth.rim)) := by
      simp only [disjoint_union_right]
      exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact h.mono_right D.rim_cover.symm.subset
  exact ⟨avoid _ (hself _) h₁₂ h₁₃ h₁₄, avoid _ h₂₁ (hself _) h₂₃ h₂₄,
    avoid _ h₃₁ h₃₂ (hself _) h₃₄, avoid _ h₄₁ h₄₂ h₄₃ (hself _)⟩

end Bolza.G4AmbientJointDiskRimCyclicSplices
