/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsDeletedBasis
public import Bolza.ThinPartFermi
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Analysis.Normed.Module.Connected
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsHalfBox

open Set Topology Metric
open ThinPartFermi (Plane)
open CutMeshEqualityPantsDeletedBasis

abbrev HalfPlane := ↥({p : Plane | 0 ≤ p.1} : Set Plane)

theorem plane_deleted_basis (p : Plane) : DeletedBasisAt p := by
  intro N hN hp
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hN.mem_nhds hp)
  have hdim : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank]
    norm_num [Module.finrank_prod]
  exact ⟨ball p r, isOpen_ball, mem_ball_self hr, hsub,
    (TauCeti.isPathConnected_ball_sdiff_singleton hdim p hr).isConnected.isPreconnected⟩

private theorem half_box_preconnected (y : ℝ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected ((Ico (0 : ℝ) r ×ˢ Ioo (y - r) (y + r)) \ {(0, y)}) := by
  let U : Set Plane := Ioo (0 : ℝ) r ×ˢ Ioo (y - r) (y + r)
  have hU : IsPreconnected U := (convex_Ioo _ _).isPreconnected.prod (convex_Ioo _ _).isPreconnected
  apply hU.subset_closure
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    refine ⟨⟨⟨ha.1.le, ha.2⟩, hb⟩, ?_⟩
    intro h
    exact ha.1.ne' (congrArg Prod.fst (mem_singleton_iff.mp h))
  · intro p hp
    change p ∈ closure (Ioo (0 : ℝ) r ×ˢ Ioo (y - r) (y + r))
    rw [closure_prod_eq, closure_Ioo hr.ne,
      closure_Ioo (by linarith only [hr] : y - r ≠ y + r)]
    exact ⟨⟨hp.1.1.1, hp.1.1.2.le⟩, ⟨hp.1.2.1.le, hp.1.2.2.le⟩⟩

/-- At a point of the straight boundary, a relative open box stays
preconnected when its centre is removed. -/
theorem halfPlane_boundary_deleted_basis (p : HalfPlane) (hp : p.val.1 = 0) :
    DeletedBasisAt p := by
  intro N hN hpN
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hN.mem_nhds hpN)
  let W := ball p r
  refine ⟨W, isOpen_ball, mem_ball_self hr, hsub, ?_⟩
  have hval : IsInducing (Subtype.val : HalfPlane → Plane) := IsInducing.subtypeVal
  apply hval.isPreconnected_image.mp
  have hp' : p.val = (0, p.val.2) := Prod.ext hp rfl
  have he : (Subtype.val : HalfPlane → Plane) '' (W \ {p}) =
      (Ico (0 : ℝ) r ×ˢ Ioo (p.val.2 - r) (p.val.2 + r)) \ {(0, p.val.2)} := by
    have hrange : (Subtype.val : HalfPlane → Plane) '' W =
        Ico (0 : ℝ) r ×ˢ Ioo (p.val.2 - r) (p.val.2 + r) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hb : w.val ∈ ball p.val r := hw
        rw [hp', ← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo] at hb
        exact ⟨⟨w.property, by linarith only [hb.1.2]⟩, hb.2⟩
      · intro hz
        refine ⟨⟨z, hz.1.1⟩, ?_, rfl⟩
        change z ∈ ball p.val r
        rw [hp', ← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
        exact ⟨⟨by linarith only [hz.1.1, hr], by linarith only [hz.1.2]⟩, hz.2⟩
    have hi : Function.Injective (Subtype.val : HalfPlane → Plane) := Subtype.val_injective
    rw [Set.image_sdiff hi, hrange, image_singleton, hp']
  rw [he]
  exact half_box_preconnected p.val.2 hr

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsHalfBox
