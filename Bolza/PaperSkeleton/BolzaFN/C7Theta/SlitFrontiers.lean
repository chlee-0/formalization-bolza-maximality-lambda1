/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitFrontierAnchors
import Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCollars
import Bolza.TorusTwoHoledCutIndexedHalfTubes
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitFrontiers

open Set Topology
open GluedCurve (Space)
open Reference (surface)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open BranchMarks (quotientMap)
open SlitSideSets (uncutPreimage Trivialization side side_open sides_union sides_disjoint mem_side_iff)
open SlitFrontierAnchors (fixed_mem_frontier exists_fixed_point_on_edge)
open TorusTwoHoledCutIndexedCore (Collars)
open TorusTwoHoledCutIndexedBands (ambientChart clearAt clearAt_zero chart_mem_clearAt_iff)
open TorusTwoHoledCutIndexedHalfTubes
  (halfMap halfMap_openEmbedding halfMap_mem_clearAt halfMap_exists center_mem_half_closure)
open BersDraft.CutTopologyCuffCollars (exists_cuffCollars)

private theorem side_label_unique (E : Trivialization) {x : Space} {b k : Bool}
    (hb : x ∈ side E b) (hk : x ∈ side E k) : b = k := by
  obtain ⟨_, h₁⟩ := (mem_side_iff E b).mp hb
  obtain ⟨_, h₂⟩ := (mem_side_iff E k).mp hk
  exact h₁.symm.trans h₂

private theorem side_frontier_subset (E : Trivialization) (b : Bool) :
    frontier (side E b) ⊆ uncutPreimageᶜ := by
  intro x hx ho
  have hu : x ∈ side E false ∪ side E true :=
    (congrArg (fun s : Set Space => x ∈ s) (sides_union E)).mpr ho
  have hx' : x ∈ closure (side E b) \ side E b :=
    (congrArg (fun s : Set Space => x ∈ s) (side_open E b).frontier_eq).mp hx
  cases b
  · rcases hu with hf | ht
    · exact hx'.2 hf
    · obtain ⟨y, hyt, hyf⟩ := mem_closure_iff.mp hx'.1 _ (side_open E true) ht
      exact disjoint_left.mp (sides_disjoint E) hyf hyt
  · rcases hu with hf | ht
    · obtain ⟨y, hyf, hyt⟩ := mem_closure_iff.mp hx'.1 _ (side_open E false) hf
      exact disjoint_left.mp (sides_disjoint E) hyf hyt
    · exact hx'.2 ht

private theorem half_in_one_side {c : Fin 3 → Geodesics.SimpleGeodesic (surface bolzaWitness)}
    (A : Collars c) (ha : clearAt A 0 = uncutPreimage) (E : Trivialization) (q : Fin 3 × Bool) :
    ∃ b, range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) q) ⊆ side E b := by
  letI intervalConnected : ConnectedSpace (Ioo (0 : ℝ) 2) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo (by norm_num : (0 : ℝ) < 2))
  have hc := isPreconnected_range (halfMap_openEmbedding A (le_rfl : (0 : ℝ) ≤ 0) q).continuous
  have hs : range (halfMap A (le_rfl : (0 : ℝ) ≤ 0) q) ⊆ side E false ∪ side E true := by
    rintro _ ⟨v, rfl⟩
    have hv := (halfMap_mem_clearAt A (le_rfl : (0 : ℝ) ≤ 0) q v).mpr v.1.property.1
    exact (ha.trans (sides_union E).symm) ▸ hv
  rcases hc.subset_or_subset (side_open E false) (side_open E true) (sides_disjoint E) hs with hf | ht
  · exact ⟨false, hf⟩
  · exact ⟨true, ht⟩

private theorem cuff_in_closure_of_anchor {c : Fin 3 → Geodesics.SimpleGeodesic (surface bolzaWitness)}
    (A : Collars c) (ha : clearAt A 0 = uncutPreimage) (E : Trivialization)
    (i : Fin 3) (b : Bool) {p : Space} (hp : p ∈ range (c i).path) (hp' : p ∈ closure (side E b)) :
    range (c i).path ⊆ closure (side E b) := by
  obtain ⟨θ, hθ⟩ := (congrArg (fun s : Set Space => p ∈ s) (A.centerTrace i)).mpr hp
  have hpt : p ∈ A.tube i := hθ ▸
    (A.chart i (BersDraft.CutTopologyCuffCylinder.center, θ)).property
  obtain ⟨y, hyt, hy⟩ := mem_closure_iff.mp hp' (A.tube i) (A.openTube i) hpt
  obtain ⟨u, hu⟩ := (A.chart i).surjective ⟨y, hyt⟩
  have he : ambientChart A i u = y := congrArg Subtype.val hu
  have hyOver := ((mem_side_iff E b).mp hy).1
  have hyClear : y ∈ clearAt A 0 :=
    (congrArg (fun s : Set Space => y ∈ s) ha).mpr hyOver
  have hclear : ambientChart A i u ∈ clearAt A 0 := he.symm ▸ hyClear
  obtain ⟨d, v, hv⟩ := halfMap_exists A le_rfl i u ((chart_mem_clearAt_iff A 0 i u).mp hclear)
  obtain ⟨k, hk⟩ := half_in_one_side A ha E (i, d)
  have hky : y ∈ side E k := (hv.trans he) ▸ hk (mem_range_self v)
  have heb : k = b := side_label_unique E hky hy
  intro x hx
  obtain ⟨φ, rfl⟩ := (congrArg (fun s : Set Space => x ∈ s) (A.centerTrace i)).mpr hx
  exact closure_mono (heb ▸ hk) (center_mem_half_closure A (i, d) φ)

/-- A branch point in each cuff anchors both sides. Each signed half of
its embedded collar lies entirely on one open sheet, and its closure
contains the whole cuff. -/
theorem side_frontier (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val) (b : Bool) :
    frontier (side E b) = ⋃ i, quotientMap ⁻¹' Matching.edge i := by
  obtain ⟨c, _, hc⟩ := MatchingCuffs.exists_matching_cuffs
  have hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path)) := by
    intro i j hij
    exact (congrArg₂ (fun s t : Set Space => Disjoint s t) (hc i) (hc j)).mpr
      (Matching.lifted_edges_disjoint hij)
  obtain ⟨A₀⟩ := exists_cuffCollars c hd
  let A : Collars c := ⟨A₀.tube, A₀.chart, A₀.openTube, A₀.disjointTube, A₀.coreTrace⟩
  have hu : (⋃ i, range (c i).path) = ⋃ i, quotientMap ⁻¹' Matching.edge i := iUnion_congr hc
  have ho : uncutPreimage = (⋃ i, quotientMap ⁻¹' Matching.edge i)ᶜ := by
    let Q : Space → SphereMarking.Sphere := quotientMap
    change Q ⁻¹' (⋃ i, Matching.edge i)ᶜ = (⋃ i, Q ⁻¹' Matching.edge i)ᶜ
    rw [preimage_compl, preimage_iUnion]
  have ha : clearAt A 0 = uncutPreimage :=
    (clearAt_zero A).trans ((congrArg (fun s : Set Space => sᶜ) hu).trans ho.symm)
  refine Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
  · have hn := side_frontier_subset E b hx
    exact not_not.mp ((congrArg (fun s : Set Space => x ∈ sᶜ) ho).mp hn)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨p, hp, hfix⟩ := exists_fixed_point_on_edge i
    have hp' : p ∈ range (c i).path := (congrArg (fun s : Set Space => p ∈ s) (hc i)).mpr hp
    have hcl := cuff_in_closure_of_anchor A ha E i b hp'
      (frontier_subset_closure (fixed_mem_frontier E hE hfix b))
    have hxi : x ∈ range (c i).path := (congrArg (fun s : Set Space => x ∈ s) (hc i)).mpr hi
    rw [(side_open E b).frontier_eq]
    refine ⟨hcl hxi, fun hs => ?_⟩
    have hin := ((mem_side_iff E b).mp hs).1
    exact ((congrArg (fun s : Set Space => x ∈ s) ho).mp hin) hx

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitFrontiers
