/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimCyclicSplices
public import Bolza.G4AmbientJointDiskRimReturnCuts
public import Bolza.PeakTriple.AnnularHull
import Bolza.G4AmbientJointDiskRimInitialTrace
import Bolza.G4AmbientJointDiskRimMarkHits

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimActualCycle

open Set TauCeti
open G4AmbientJointDiskArmBracket (ArmBracket)
open G4AmbientJointDiskRimCyclicSplices (FourSectorPaths exists_cyclic_splices)
open G4AmbientJointDiskRimInitialPaths (exists_initial_sector_paths)
open G4AmbientJointDiskRimInitialTrace (initial_hull_traces)
open G4AmbientJointDiskRimMarkHits (arm_mark_intersections)
open G4AmbientJointDiskRimReturnCuts (return_arms_are_cuts)
open G4AmbientJointDiskRimReturnFeet (read_return_feet)
open G4AmbientJointDiskRimSpliceCells (SectorPath)
open G4TorusSidesReturnRegion (ReturnRegion)
open G4TorusSidesReturnSpan (spanPath)
open PeakTriple.AnnularCut (Cut banks)
open PeakTriple.AnnularHull (sectorRim rimChoice closedAnnulus)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)

private def reverseCell {W T : Set ℂ} {l r : ℂ} (D : SectorPath W T l r) :
    SectorPath W T r l where
  rim := D.rim
  jordan := D.jordan
  arc := D.arc.symm
  injective := D.injective.comp unitInterval.symm_involutive.injective
  onRim := by rw [Path.symm_range]; exact D.onRim
  inWindow := by rw [Path.symm_range]; exact D.inWindow
  trace := by rw [Path.symm_range]; exact D.trace

/-- Apply both splices to the actual prepared arms. The four
boundary paths lie in the retained window in cyclic order. Their
common band is the inner rim and the four actual initial spans. -/
theorem exists_actual_sector_cycle {ι κ : Type*} {F : ι → C(ℝ, ℂ)} {G : κ → C(ℝ, ℂ)}
    (E : ReturnRegion F G) (P : Cut)
    (A : ArmBracket (F E.i) E.s E.t (filledHull P.outer))
    (B : ArmBracket (G E.j) E.u E.v (filledHull P.outer))
    {W : Set ℂ} (hW : IsOpen W) (hIW : E.region ⊆ W)
    (hinner : P.inner = E.rim)
    (hpre : F E.i ⁻¹' E.region = uIcc E.s E.t)
    (hfirst : range P.first.path = F E.i '' Icc A.low (min E.s E.t))
    (hsecond : range P.second.path = F E.i '' Icc (max E.s E.t) A.high)
    (hGW : G E.j ⁻¹' W ⊆ Ioo B.low B.high)
    (hiF : ∀ i, Function.Injective (F i)) (hiG : Function.Injective (G E.j))
    (k j n : Bool)
    (hJ : ∀ i, IsJordanCurve (sectorRim P k i))
    (hd : Disjoint (inside (sectorRim P k false)) (inside (sectorRim P k true)))
    (hcover : inside (sectorRim P k false) ∪ inside (sectorRim P k true) =
      (inside P.outer \ filledHull P.inner) \ banks P)
    (hl₀ : G E.j B.low ∈ sectorRim P k j) (hl₁ : G E.j (min E.u E.v) ∈ sectorRim P k j)
    (hl : G E.j '' Ioo B.low (min E.u E.v) ⊆ inside (sectorRim P k j))
    (hr₀ : G E.j (max E.u E.v) ∈ sectorRim P k n) (hr₁ : G E.j B.high ∈ sectorRim P k n)
    (hr : G E.j '' Ioo (max E.u E.v) B.high ⊆ inside (sectorRim P k n)) :
    let p := spanPath (G E.j) (min E.u E.v) B.low
    let q := spanPath (G E.j) (max E.u E.v) B.high
    ∃ (s t u v : unitInterval),
      let T := ((P.first.path '' Icc s 1 ∪ P.inner) ∪ P.second.path '' Icc 0 t)
      ∃ D : FourSectorPaths W ((T ∪ p '' Icc 0 u) ∪ q '' Icc 0 v) (closedAnnulus P)
          ((sectorRim P k false ∪ sectorRim P k true) ∪ (range p ∪ range q)),
        0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
        let Z : Set ℂ := {D.a, D.b, D.c, D.d}
        Z = {P.first.path s, P.second.path t, p u, q v} ∧
        Z ∩ range P.first.path = {P.first.path s} ∧
        Z ∩ range P.second.path = {P.second.path t} ∧
        Z ∩ range p = {p u} ∧ Z ∩ range q = {q v} := by
  let p := spanPath (G E.j) (min E.u E.v) B.low
  let q := spanPath (G E.j) (max E.u E.v) B.high
  have hI : P.inner ⊆ W := hinner.symm ▸ (subset_filledHull.trans hIW : E.rim ⊆ W)
  obtain ⟨s, t, a, hs₀, hs₁, ht₀, ht₁, ha⟩ := exists_initial_sector_paths P hW hI
  let T := ((P.first.path '' Icc s 1 ∪ P.inner) ∪ P.second.path '' Icc 0 t)
  obtain ⟨hK, ht, hls, hrt⟩ := initial_hull_traces P k hcover s t hs₁ ht₀
  let D (i : Bool) : SectorPath W T (P.first.path s) (P.second.path t) :=
    ⟨sectorRim P k i, hJ i, a (rimChoice k i), (ha _).1, (ha _).2.2.1 i,
      (ha _).2.1, (ht i).trans (ha _).2.2.2.symm⟩
  obtain ⟨hf, hy, hw⟩ := read_return_feet E P A B hinner hpre hfirst hsecond hGW
  have hmin : G E.j (min E.u E.v) ∈ ({P.x₁, P.y₁} : Set ℂ) := hf.symm.subset (Or.inl rfl)
  have hmax : G E.j (max E.u E.v) ∈ ({P.x₁, P.y₁} : Set ℂ) := hf.symm.subset (Or.inr rfl)
  have hfoot (i : Bool) {z : ℂ} (hz : z ∈ ({P.x₁, P.y₁} : Set ℂ)) :
      z ∈ range (D i).arc ∧ z ∈ P.inner := by
    have ha' : z ∈ range (P.innerArcs.arc (rimChoice k i)) := by
      rcases hz with rfl | rfl
      · exact (P.innerArcs.arc _).source_mem_range
      · exact (P.innerArcs.arc _).target_mem_range
    exact ⟨(ha _).2.2.2.symm.subset (Or.inl (Or.inr ha')), P.innerArcs.range_subset _ ha'⟩
  obtain ⟨hp, hq, hpq⟩ := return_arms_are_cuts (G E.j) hiG (E.swap hiF).distinct
    B (hJ j) (hJ n) hl₀ hl₁ hl hr₀ hr₁ hr
  let L := D j
  let R := reverseCell (D (!j))
  have hd' : Disjoint (inside L.rim) (inside R.rim) := by
    cases j
    · exact hd
    · exact hd.symm
  have hp' : p.IsCrosscut (inside L.rim) := hp
  have hq' : q.IsCrosscut (inside L.rim) ∨ q.IsCrosscut (inside R.rim) := by
    cases j <;> cases n
    · exact Or.inl hq
    · exact Or.inr hq
    · exact Or.inr hq
    · exact Or.inl hq
  have hqR : G E.j (max E.u E.v) ∈ range R.arc := by
    change G E.j (max E.u E.v) ∈ range (D (!j)).arc.symm
    rw [Path.symm_range]
    exact (hfoot (!j) hmax).1
  have hx := hfoot j hmin
  have hv := hfoot j hmax
  obtain ⟨u, v, Q, hu₀, hu₁, hv₀, hv₁, hm⟩ := exists_cyclic_splices L R hW
    hd' p q hp' hq' hpq.symm hx.1 hv.1 hqR
    (fun h => hls (h ▸ hx.2)) (fun h => hrt (h ▸ hx.2))
    (fun h => hls (h ▸ hv.2)) (fun h => hrt (h ▸ hv.2)) hy hw
  have hΩ : L.hull ∪ R.hull = closedAnnulus P := by
    cases j
    · exact hK
    · exact (union_comm _ _).trans hK
  have hBoff (i : Bool) : Disjoint (inside (sectorRim P k i)) (banks P) := by
    apply disjoint_left.mpr
    intro z hz hzB
    have hc : z ∈ inside (sectorRim P k false) ∪ inside (sectorRim P k true) := by
      cases i
      · exact Or.inl hz
      · exact Or.inr hz
    exact (hcover.subset hc).2 hzB
  have hlsW := (ha false).2.1 (a false).source_mem_range
  have hrtW := (ha false).2.1 (a false).target_mem_range
  have hmarks := arm_mark_intersections P p q hp hq hpq (hBoff j) (hBoff n)
    hx.2 hv.2 hy hw s t u v hlsW hrtW hls hrt ⟨hu₀, hu₁⟩ ⟨hv₀, hv₁⟩
  have hΓ : L.rim ∪ R.rim = sectorRim P k false ∪ sectorRim P k true := by
    cases j
    · rfl
    · exact union_comm _ _
  refine ⟨s, t, u, v, ?_⟩
  rw [← hΩ, ← hΓ]
  refine ⟨Q, hs₀, hs₁, ht₀, ht₁, hu₀, hu₁, hv₀, hv₁, hm, ?_⟩
  rw [hm]
  exact hmarks

end Bolza.G4AmbientJointDiskRimActualCycle
