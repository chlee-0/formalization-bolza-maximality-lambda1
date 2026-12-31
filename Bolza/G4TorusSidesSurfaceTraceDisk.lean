/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesRoundChart
public import Bolza.G4TorusSidesCrosscutTrim
public import Bolza.G4TorusSidesLocalCircleArc
public import Bolza.G4TorusSidesTrimGerm
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesSurfaceTraceDisk

open Set Metric Topology TauCeti PaperSkeleton.Model
open G4TorusSidesCrosscutRim G4TorusSidesDiskScale G4TorusSidesRoundChart
open G4TorusSidesCrosscutTrim G4TorusSidesTrimGerm G4TorusSidesLocalCircleArc

/-- A closed disk chart and one crosscut that accounts for the given
trace throughout an ambient open neighborhood of the marked point. -/
structure TraceDisk {X : Surface} (T : Set X.carrier) (z : X.carrier) where
  region : Set X.carrier
  chart : Disk ≃ₜ region
  start : ℂ
  finish : ℂ
  arc : Path start finish
  cut : arc.IsCrosscut (ball (0 : ℂ) 1)
  near : Set X.carrier
  open_near : IsOpen near
  mem_near : z ∈ near
  near_inside : near ⊆ interior region
  trace_iff : ∀ w ∈ near, w ∈ T ↔
    w ∈ range (fun t : unitInterval => (chart ⟨arc t, cut_subset_disk cut (mem_range_self t)⟩).val)

private def restrictPath {Y : Type*} [TopologicalSpace Y] {a b : Y} {U : Set Y}
    (p : Path a b) (hp : range p ⊆ U) :
    Path (⟨a, hp p.source_mem_range⟩ : U) ⟨b, hp p.target_mem_range⟩ where
  toFun t := ⟨p t, hp (mem_range_self t)⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private theorem exists_cut_radius {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ}
    (hf : IsOpenEmbedding f) {a b : ℂ} (q : Path a b) (hq : range q ⊆ range f)
    (hi : Function.Injective q) (u : unitInterval) (hu : u ∈ Ioo (0 : unitInterval) 1) :
    ∃ r : ℝ, 0 < r ∧ closedBall (q u) r ⊆ range f ∧
      r ≤ dist (q 0) (q u) ∧ r ≤ dist (q 1) (q u) := by
  have hOpen : IsOpen (range f) := hf.isOpen_range
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds (hq (mem_range_self u)))
  have h₀ : 0 < dist (q 0) (q u) := dist_pos.mpr (fun h => hu.1.ne (hi h))
  have h₁ : 0 < dist (q 1) (q u) := dist_pos.mpr (fun h => hu.2.ne (hi h).symm)
  let r := min (ε / 2) (min (dist (q 0) (q u)) (dist (q 1) (q u)))
  have hr : 0 < r := lt_min (half_pos hε) (lt_min h₀ h₁)
  refine ⟨r, hr, ?_, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
  intro w hw
  exact hball (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hε))))

private theorem near_chart_in_disk {X : Surface} {U : Set X.carrier}
    {f : U → ℂ} (hf : IsOpenEmbedding f)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hD : closedBall z r ⊆ range f) :
    Subtype.val '' (f ⁻¹' ball z r) ⊆ range (fun w : Disk => (pullDisk hf hr hD w).val.val) := by
  rintro _ ⟨v, hv, rfl⟩
  let S := diskScale z hr
  have hw : S.symm (f v) ∈ ball (0 : ℂ) 1 := by
    apply (diskScale_mem_open hr).mp
    change S (S.symm (f v)) ∈ ball z r
    rw [S.apply_symm_apply]
    exact hv
  let w : Disk := ⟨S.symm (f v), ball_subset_closedBall hw⟩
  have he : (pullDisk hf hr hD w).val = v := by
    apply hf.injective
    exact (pullDisk_coordinates hf hr hD w).trans (S.apply_symm_apply (f v))
  exact ⟨w, congrArg (fun v : U => v.val) he⟩

/-- Find a genuine trace-isolating crosscut disk at every point of an
embedded circle on the surface. The trace may return to the disk away
from the marked neighborhood. -/
theorem exists_trace_disk {X : Surface} (g : C(UnitAddCircle, X.carrier))
    (hg : Function.Injective g) (θ : UnitAddCircle) : Nonempty (TraceDisk (range g) (g θ)) := by
  obtain ⟨U, f, hU, hθ, hf⟩ := exists_complex_chart (g θ)
  obtain ⟨a, b, p, u, V, hu, hpu, hpi, hpU, hpG, hV, hθV, hVtrace⟩ :=
    exists_local_trace_path g hg θ hU hθ
  let P := restrictPath p hpU
  let q := P.map hf.continuous
  have hqi : Function.Injective q := by
    intro s t he
    exact hpi (congrArg (fun w : U => w.val) (hf.injective he))
  have hqr : range q ⊆ range f := by
    rintro _ ⟨t, rfl⟩
    exact mem_range_self (P t)
  obtain ⟨r, hr, hD, hr₀, hr₁⟩ := exists_cut_radius hf q hqr hqi u hu
  obtain ⟨s, t, hsu, hut, hcut⟩ := exists_subpath_crosscut q hqi u hr hr₀ hr₁
  let S := diskScale (q u) hr
  let arc := (q.subpath s t).map S.symm.continuous
  have harc : arc.IsCrosscut (ball (0 : ℂ) 1) := normalized_crosscut hr _ hcut
  let ψ (w : Disk) : X.carrier := (pullDisk hf hr hD w).val.val
  have hψ : IsEmbedding ψ := IsEmbedding.subtypeVal.comp
    (IsEmbedding.subtypeVal.comp (pullDisk hf hr hD).isEmbedding)
  let E := hψ.toHomeomorph
  have hparam (v : unitInterval) :
      (E ⟨arc v, cut_subset_disk harc (mem_range_self v)⟩).val = (p.subpath s t) v := by
    let i := Set.Icc.convexComb s t v
    let w : Disk := ⟨arc v, cut_subset_disk harc (mem_range_self v)⟩
    have he : (pullDisk hf hr hD w).val = P i := by
      apply hf.injective
      exact (pullDisk_coordinates hf hr hD w).trans (S.apply_symm_apply (f (P i)))
    exact congrArg (fun z : U => z.val) he
  obtain ⟨W, hW, hpuW, hWtrace⟩ := exists_subpath_germ p hpi hsu hut
  let N := Subtype.val '' (f ⁻¹' ball (q u) r)
  have hN : IsOpen N := hU.isOpenEmbedding_subtypeVal.isOpenMap _
    (isOpen_ball.preimage hf.continuous)
  have hpuN : p u ∈ N := ⟨P u, mem_ball_self hr, rfl⟩
  let O := N ∩ V ∩ W
  have hO : IsOpen O := (hN.inter hV).inter hW
  have hfull : O ⊆ range ψ :=
    fun _ hw => near_chart_in_disk hf hr hD hw.1.1
  refine ⟨⟨range ψ, E, _, _, arc, harc, O, hO, ⟨⟨hpu ▸ hpuN, hθV⟩, hpu ▸ hpuW⟩,
    interior_maximal hfull hO, ?_⟩⟩
  intro w hw
  constructor
  · intro htG
    obtain ⟨v, hv⟩ := hWtrace ⟨hw.2, hVtrace ⟨hw.1.2, htG⟩⟩
    exact ⟨v, (hparam v).trans hv⟩
  · rintro ⟨v, rfl⟩
    change (E ⟨arc v, cut_subset_disk harc (mem_range_self v)⟩).val ∈ range g
    rw [hparam v]
    apply hpG
    have hv : (p.subpath s t) v ∈ range (p.subpath s t) := mem_range_self v
    rw [Path.range_subpath_of_le p s t (hsu.trans hut).le] at hv
    exact image_subset_range _ _ hv

end Bolza.G4TorusSidesSurfaceTraceDisk
