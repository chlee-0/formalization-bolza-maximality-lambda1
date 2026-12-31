/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusMarkedDiskPosition
import Bolza.G4TorusSidesDiskPositionBound
import Bolza.G4TorusSidesDiskInteriorChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesNativePositionBound

open Set Metric Topology TauCeti PaperSkeleton.Model PaperSkeleton.ClosedGeodesicsHomotopy
open G4AnnulusMarkedDiskPosition (MarkedDisk)
open G4AnnulusCrosscutCoordinates (exists_pullback_crosscut)
open G4TorusSidesCrosscutRim G4TorusSidesCrosscutGlue G4TorusSidesDiskChord
open G4TorusSidesNativeCrosscut G4TorusSidesSupportedHomotopy G4TorusSidesSupport
open G4TorusSidesDiskInteriorChart G4TorusSidesDiskPositionBound

private theorem contact_coordinates {X : Surface} {A K : Set X.carrier} {x : X.carrier}
    (p : Path x x) (D : MarkedDisk (X := X) (range p) K A)
    (J : Disk ≃ₜ Disk) (hJrim : ∀ z : Disk, z.val ∈ Rim → J z = z)
    (r w : Path D.start D.finish) (hr : r.IsCrosscut (ball (0 : ℂ) 1))
    (hrJ : ∀ t : unitInterval, (J ⟨r t, cut_subset_disk hr (mem_range_self t)⟩).val = w t)
    (hfJ : ∀ t : unitInterval,
      (J ⟨D.fixed t, cut_subset_disk D.fixed_cut (mem_range_self t)⟩).val =
        (Path.segment D.fixedStart D.fixedFinish) t)
    (H : X.carrier ≃ₜ X.carrier) (hfix : ∀ z ∉ A, H z = z)
    (hrep : ∀ t : unitInterval,
      H (D.chart ⟨D.moving t, cut_subset_disk D.moving_cut (mem_range_self t)⟩).val =
        (D.chart ⟨r t, cut_subset_disk hr (mem_range_self t)⟩).val)
    (z : interior A) (hz : z.val ∈ range (p.map H.continuous) ∩ K) :
    interiorCoordinate D.chart (Subset.rfl : interior A ⊆ interior A) J z ∈
      (range w ∩ range (Path.segment D.fixedStart D.fixedFinish)) ∩ ball (0 : ℂ) 1 := by
  obtain ⟨⟨t, ht⟩, hzK⟩ := hz
  change H (p t) = z.val at ht
  let zA : A := ⟨z.val, interior_subset z.property⟩
  have htA : p t ∈ A := by
    by_contra hn
    have h := (hfix (p t) hn).symm.trans ht
    exact hn (h.symm ▸ zA.property)
  have hmem : p t ∈ range p ∩ A := ⟨mem_range_self t, htA⟩
  rw [D.moving_full] at hmem
  obtain ⟨i, hi⟩ := hmem
  obtain ⟨j, hj⟩ := D.fixed_inside ⟨hzK, zA.property⟩
  let rD : Disk := ⟨r i, cut_subset_disk hr (mem_range_self i)⟩
  let vD : Disk := ⟨D.fixed j, cut_subset_disk D.fixed_cut (mem_range_self j)⟩
  have hDr : D.chart rD = zA :=
    Subtype.ext ((hrep i).symm.trans ((congrArg H hi).trans ht))
  have hDv : D.chart vD = zA := Subtype.ext hj
  refine ⟨⟨⟨i, ?_⟩, ⟨j, ?_⟩⟩,
    interiorCoordinate_ball D.chart (Subset.rfl : interior A ⊆ interior A) J hJrim z⟩
  · change w i = (J (D.chart.symm zA)).val
    rw [← hDr, D.chart.symm_apply_apply]
    exact (hrJ i).symm
  · change (Path.segment D.fixedStart D.fixedFinish) j = (J (D.chart.symm zA)).val
    rw [← hDv, D.chart.symm_apply_apply]
    exact (hfJ j).symm

/-- A supported move keeps the free class and leaves at most one
contact in the interior of any jointly marked disk. -/
theorem exists_supported_single_contact_position {X : Surface} {A K : Set X.carrier}
    {x : X.carrier} (p : Path x x) (D : MarkedDisk (X := X) (range p) K A) :
    ∃ H : X.carrier ≃ₜ X.carrier, (∀ z ∉ interior A, H z = z) ∧
      FreeHomotopic X p (p.map H.continuous) ∧
      ((range (p.map H.continuous) ∩ K) ∩ interior A).Subsingleton := by
  obtain ⟨hmi, ha, hb, _⟩ := Path.isCrosscut_def.mp D.moving_cut
  obtain ⟨hfi, hc, hd, _⟩ := Path.isCrosscut_def.mp D.fixed_cut
  rw [frontier_ball (0 : ℂ) one_ne_zero] at ha hb hc hd
  have hab : D.start ≠ D.finish :=
    fun h => zero_ne_one (hmi (D.moving.source.trans (h.trans D.moving.target.symm)))
  have hcd : D.fixedStart ≠ D.fixedFinish :=
    fun h => zero_ne_one (hfi (D.fixed.source.trans (h.trans D.fixed.target.symm)))
  obtain ⟨w, hw, hsmall⟩ := exists_crosscut_with_single_interior_contact ha hb hc hd hab hcd
  obtain ⟨J, hJ, hJrim⟩ :=
    exists_disk_crosscut_replacement D.fixed (Path.segment D.fixedStart D.fixedFinish)
      D.fixed_cut (segment_is_crosscut hc hd hcd)
  obtain ⟨r, hr, hrJ⟩ := exists_pullback_crosscut J hJrim w hw
  obtain ⟨H, hrep, hfix⟩ := exists_supported_crosscut_replacement D.chart D.moving r D.moving_cut hr
  refine ⟨H, ?_, freeHomotopic_of_disk_support D.chart H hfix p, ?_⟩
  · intro z hz
    apply fixes_exterior_closure H hfix
    rw [closure_compl]
    exact hz
  · have hcoord := contact_coordinates p D J hJrim r w hr hrJ hJ H hfix hrep
    have hi := (interiorCoordinate_openEmbedding D.chart
      (Subset.rfl : interior A ⊆ interior A) isOpen_interior J hJrim).injective
    intro y hy z hz
    exact congrArg (fun u : interior A => u.val)
      (hi (hsmall (hcoord ⟨y, hy.2⟩ hy.1) (hcoord ⟨z, hz.2⟩ hz.1)))

end Bolza.G4TorusSidesNativePositionBound
