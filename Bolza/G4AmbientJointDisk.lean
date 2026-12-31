/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesJordanBanks
public import Bolza.G4TorusSidesCrosscutRim
import Bolza.G4AmbientJointDiskClip
import all Bolza.G4AnnulusSeamArcCharts

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDisk

open Set Metric Topology TauCeti
open G4TorusSidesReturnSpan G4TorusSidesCrosscutRim
open G4TorusSidesJordanBanks (filledHull_marked_banks)
open G4AnnulusSeamArcCharts (ChartCut exists_chart_cut)
open PeakTriple.SectorDisk (MarkedDisk)
open G4AmbientJointDiskClip (exists_full_span_of_two_rim_hits)

private theorem chart_cut_of_two_rim_hits {A J : Set ℂ} (E : MarkedDisk A J)
    (hA : IsClosed A) (hJ : frontier A = J)
    (F : C(ℝ, ℂ)) (hi : Function.Injective F) (hpre : IsCompact (F ⁻¹' A))
    (hvisit : (range F ∩ interior A).Nonempty)
    (hbound : ∃ p q : ℂ, range F ∩ J ⊆ {p, q}) : Nonempty (ChartCut E (range F)) := by
  obtain ⟨l, r, hlr, hspan, hl, hr, hin⟩ :=
    exists_full_span_of_two_rim_hits F hi hA hpre hvisit (hJ.symm ▸ hbound)
  let u := spanPath F l r
  have hiu : Function.Injective u := injective_spanPath F hi hlr.ne
  have hRange : range u = F '' Icc l r := by
    rw [show range u = F '' uIcc l r from range_spanPath F l r, uIcc_of_le hlr.le]
  have htrace : range F ∩ A = range u := by
    rw [hRange, ← hspan, image_preimage_eq_inter_range, inter_comm]
  refine exists_chart_cut E u hiu htrace (hJ ▸ hl) (hJ ▸ hr) ?_
  intro t ht hj
  have hp : u t ∈ range u \ {F l, F r} := by
    rw [← Path.image_Ioo_eq_range_sdiff_endpoints hiu]
    exact mem_image_of_mem _ ht
  obtain ⟨v, hv, he⟩ := hRange.subset hp.1
  have hvl : l ≠ v := fun h => hp.2 (Or.inl (he.symm.trans (congrArg F h.symm)))
  have hvr : v ≠ r := fun h => hp.2 (Or.inr (he.symm.trans (congrArg F h)))
  have huv : u t ∈ interior A := he ▸ hin (show v ∈ Ioo l r from
    ⟨lt_of_le_of_ne hv.1 hvl, lt_of_le_of_ne hv.2 hvr⟩)
  exact (hJ.symm.subset hj).2 huv

/-- One enclosing rim with at most two hits per proper lift gives a
single disk chart for both full traces. The trace equalities retain
every point of each mark, including the rim endpoints. -/
theorem exists_joint_chart_of_rim {J : Set ℂ} (hJ : IsJordanCurve J)
    (F G : C(ℝ, ℂ)) (hiF : Function.Injective F) (hiG : Function.Injective G)
    (hpreF : ∀ {K : Set ℂ}, IsCompact K → IsCompact (F ⁻¹' K))
    (hpreG : ∀ {K : Set ℂ}, IsCompact K → IsCompact (G ⁻¹' K))
    (hF : (range F ∩ interior (filledHull J)).Nonempty)
    (hG : (range G ∩ interior (filledHull J)).Nonempty)
    (hboundF : ∃ p q : ℂ, range F ∩ J ⊆ {p, q})
    (hboundG : ∃ p q : ℂ, range G ∩ J ⊆ {p, q}) :
    ∃ (D : Disk ≃ₜ filledHull J) (a b c d : ℂ) (u : Path a b) (v : Path c d)
      (hu : u.IsCrosscut (ball (0 : ℂ) 1)) (hv : v.IsCrosscut (ball (0 : ℂ) 1)),
      (range F ∩ filledHull J = range (fun t : unitInterval =>
        (D ⟨u t, cut_subset_disk hu (mem_range_self t)⟩).val)) ∧
      (range G ∩ filledHull J = range (fun t : unitInterval =>
        (D ⟨v t, cut_subset_disk hv (mem_range_self t)⟩).val)) := by
  obtain ⟨hK, hfront, ⟨E⟩⟩ := filledHull_marked_banks hJ
  obtain ⟨P⟩ := chart_cut_of_two_rim_hits E hK.isClosed hfront F hiF (hpreF hK) hF hboundF
  obtain ⟨Q⟩ := chart_cut_of_two_rim_hits E hK.isClosed hfront G hiG (hpreG hK) hG hboundG
  exact ⟨E.chart.symm, P.start, P.finish, Q.start, Q.finish, P.arc, Q.arc,
    P.cut, Q.cut, P.range_eq, Q.range_eq⟩

end Bolza.G4AmbientJointDisk
