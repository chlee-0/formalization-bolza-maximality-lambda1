/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSideSets
import Bolza.PaperSkeleton.BersDraft.NullTrace
import Bolza.TorusTwoHoledCutOpenTraceMeasure

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitFrontierAnchors

open Set MeasureTheory
open GluedCurve (Space)
open GlobalReciprocal (hyperelliptic)
open BranchMarks (quotientMap fixed_iff_marked)
open SlitSideSets (uncutPreimage Trivialization side side_open mem_side_iff sides_union move_side)
open SlitComplement (uncut branchValues_subset_slits)
open Reference (surface)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)

theorem over_dense : Dense uncutPreimage := by
  obtain ⟨c, _, _, hc⟩ := FixedCuffFamily.exists_reference_cuffs
  let X := surface bolzaWitness
  let μ := Model.volume X
  have hnull : μ (⋃ i, range (c i).path) = 0 :=
    measure_iUnion_null (fun i => BersDraft.NullTrace.simpleGeodesic_trace_null (c i))
  apply dense_iff_inter_open.mpr
  intro U hU hne
  by_contra h
  have hsub : U ⊆ ⋃ i, range (c i).path := by
    intro p hp
    by_contra hn
    have hmem : p ∈ uncutPreimage :=
      (congrArg (fun s : Set Space => p ∈ s) hc).mp hn
    exact h ⟨p, hp, hmem⟩
  have hpos : 0 < μ U := TorusTwoHoledCutOpenTraceMeasure.volume_open_pos X hU hne
  exact (ne_of_gt hpos) (measure_mono_null hsub hnull)

theorem exists_fixed_point_on_edge (i : Fin 3) :
    ∃ p : Space, quotientMap p ∈ Matching.edge i ∧ hyperelliptic p = p := by
  let j : Fin 6 := ![0, 2, 4] i
  obtain ⟨p, hp⟩ := SphereMarking.surface_surjective (BranchMarks.label j)
  have he : quotientMap p = BranchMarks.label j := hp
  have hm : BranchMarks.label j ∈ NativeEulerBranchCover.branchValues :=
    BranchMarks.range_label ▸ mem_range_self j
  exact ⟨p, he.symm ▸ (Matching.edge_endpoints i).1, (fixed_iff_marked p).mpr (he.symm ▸ hm)⟩

/-- At a ramification point every open neighborhood meets each sheet.
Restrict the neighborhood so that both points of an unbranched fiber
remain in it. -/
theorem fixed_mem_frontier (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val)
    {p : Space} (hp : hyperelliptic p = p) (b : Bool) :
    p ∈ frontier (side E b) := by
  rw [(side_open E b).frontier_eq]
  refine ⟨?_, ?_⟩
  · apply mem_closure_iff.mpr
    intro W hW hpW
    have hWo : IsOpen (W ∩ hyperelliptic ⁻¹' W) :=
      hW.inter (hW.preimage hyperelliptic.continuous)
    have hWp : hyperelliptic p ∈ W := (congrArg (fun x : Space => x ∈ W) hp).mpr hpW
    have hp' : p ∈ W ∩ hyperelliptic ⁻¹' W := ⟨hpW, hWp⟩
    obtain ⟨q, hqW, hq⟩ := mem_closure_iff.mp (over_dense p) _ hWo hp'
    have hu : q ∈ side E false ∪ side E true :=
      (congrArg (fun s : Set Space => q ∈ s) (sides_union E)).mpr hq
    rcases hu with hf | ht
    · cases b
      · exact ⟨q, hqW.1, hf⟩
      · refine ⟨hyperelliptic q, hqW.2, ?_⟩
        simpa only [Bool.not_false] using move_side E hE (b := false) hf
    · cases b
      · refine ⟨hyperelliptic q, hqW.2, ?_⟩
        simpa only [Bool.not_true] using move_side E hE (b := true) ht
      · exact ⟨q, hqW.1, ht⟩
  · intro hs
    obtain ⟨hs', _⟩ := (mem_side_iff E b).mp hs
    exact hs' (branchValues_subset_slits ((fixed_iff_marked p).mp hp))

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitFrontierAnchors
