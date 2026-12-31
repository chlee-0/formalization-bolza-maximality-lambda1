/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesSurfaceTraceDisk
public import Bolza.G4TorusSidesDiskInteriorChart
public import Bolza.G4TorusSidesCrosscutGlue
public import Bolza.G4TorusSidesDiskChord

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesLocalStraightening

open Set Metric Topology TauCeti PaperSkeleton.Model
open G4TorusSidesCrosscutRim G4TorusSidesCrosscutGlue G4TorusSidesDiskChord
open G4TorusSidesSurfaceTraceDisk G4TorusSidesDiskInteriorChart
open PeakMarkedChart.PeriodCircle

/-- In open coordinates the marked trace is exactly the chord within
the coordinate range. Both marks lie on the unit circle. -/
theorem exists_chord_chart {X : Surface} {T : Set X.carrier} {z : X.carrier}
    (D : TraceDisk T z) :
    ∃ f : D.near → ℂ, IsOpenEmbedding f ∧
      range f ⊆ ball (0 : ℂ) 1 ∧ D.start ∈ Rim ∧ D.finish ∈ Rim ∧ D.start ≠ D.finish ∧
      ∀ w : D.near, w.val ∈ T ↔ f w ∈ range (Path.segment D.start D.finish) := by
  obtain ⟨hi, hx, hy, _⟩ := Path.isCrosscut_def.mp D.cut
  rw [frontier_ball (0 : ℂ) one_ne_zero] at hx hy
  have hne : D.start ≠ D.finish := by
    intro he
    exact zero_ne_one (hi (D.arc.source.trans (he.trans D.arc.target.symm)))
  let q := Path.segment D.start D.finish
  have hq : q.IsCrosscut (ball (0 : ℂ) 1) := segment_is_crosscut hx hy hne
  obtain ⟨J, hJ, hfix⟩ := exists_disk_crosscut_replacement D.arc q D.cut hq
  let f := interiorCoordinate D.chart D.near_inside J
  refine ⟨f, interiorCoordinate_openEmbedding D.chart D.near_inside D.open_near J hfix,
    ?_, hx, hy, hne, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact interiorCoordinate_ball D.chart D.near_inside J hfix w
  intro w
  let u : D.region := ⟨w.val, interior_subset (D.near_inside w.property)⟩
  rw [D.trace_iff w.val w.property]
  constructor
  · rintro ⟨t, ht⟩
    let v : Disk := ⟨D.arc t, cut_subset_disk D.cut (mem_range_self t)⟩
    have he : D.chart v = u := Subtype.ext ht
    refine ⟨t, ?_⟩
    change q t = (J (D.chart.symm u)).val
    rw [← he, D.chart.symm_apply_apply]
    exact (hJ t).symm
  · rintro ⟨t, ht⟩
    let v : Disk := ⟨D.arc t, cut_subset_disk D.cut (mem_range_self t)⟩
    have he : (J v).val = (J (D.chart.symm u)).val := (hJ t).trans ht
    have hpre : v = D.chart.symm u := J.injective (Subtype.ext he)
    exact ⟨t, (congrArg (fun b : Disk => (D.chart b).val) hpre).trans
      (congrArg Subtype.val (D.chart.apply_symm_apply u))⟩

/-- Every point of a half-open injective loop has a surface chart in
which the trace is a straight chord. -/
theorem exists_local_straight_chart {X : Surface} {x : X.carrier} (p : Path x x)
    (hp : InjOn p {t | (t : ℝ) < 1}) {z : X.carrier} (hz : z ∈ range p) :
    ∃ (W : Set X.carrier) (f : W → ℂ) (a b : ℂ),
      IsOpen W ∧ z ∈ W ∧ IsOpenEmbedding f ∧ range f ⊆ ball (0 : ℂ) 1 ∧
      a ∈ Rim ∧ b ∈ Rim ∧ a ≠ b ∧
      ∀ w : W, w.val ∈ range p ↔ f w ∈ range (Path.segment a b) := by
  have hz' : z ∈ range (period p) := (period_range p).symm.subset hz
  obtain ⟨θ, rfl⟩ := hz'
  obtain ⟨D⟩ := exists_trace_disk (period p) (period_injective p hp) θ
  obtain ⟨f, hf, hb, ha, hb', hne, htrace⟩ := exists_chord_chart D
  refine ⟨D.near, f, D.start, D.finish, D.open_near, D.mem_near, hf, hb, ha, hb', hne, ?_⟩
  intro w
  rw [← period_range p]
  exact htrace w

end Bolza.G4TorusSidesLocalStraightening
