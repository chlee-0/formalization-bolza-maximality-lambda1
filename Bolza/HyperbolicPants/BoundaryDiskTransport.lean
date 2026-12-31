/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.DiskExtension
public import Bolza.HyperbolicPants.PlanarHalfDisk
import Mathlib.Analysis.Convex.GaugeRescale

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.BoundaryDiskTransport
open Set Metric HyperbolicPants.PlanarHalfDisk
open ThinPartFermi (Plane)

theorem rectangle_closed : IsClosed rectangle :=
  isClosed_Icc.prod isClosed_Icc

theorem rectangle_disk :
    ∃ e : Plane ≃ₜ Plane, e '' rectangle = closedBall 0 1 ∧
      e '' frontier rectangle = sphere 0 1 := by
  have hconv : Convex ℝ rectangle := (convex_Icc _ _).prod (convex_Icc _ _)
  have hne : (interior rectangle).Nonempty := by
    rw [rectangle, interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨(0, 1), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hc : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  obtain ⟨e, _, h, hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hc.isBounded
  rw [rectangle_closed.closure_eq] at h
  exact ⟨e, h, hf⟩

private def restrictImage (e : Plane ≃ₜ Plane) {s t : Set Plane} (h : e '' s = t) : s ≃ₜ t :=
  (e.image s).trans (Homeomorph.setCongr h)

private theorem restrictImage_val (e : Plane ≃ₜ Plane) {s t : Set Plane}
    (h : e '' s = t) (p : s) : (restrictImage e h p).val = e p.val := rfl

/-- Conjugate the boundary correspondence to the unit sphere, extend it
radially, and conjugate back to the closed planar disks. -/
theorem extend_chart {s t : Set Plane} (a b : Plane ≃ₜ Plane)
    (has : a '' s = closedBall 0 1) (hat : b '' t = closedBall 0 1)
    (haf : a '' frontier s = sphere 0 1) (hbf : b '' frontier t = sphere 0 1)
    (f : frontier s ≃ₜ frontier t) :
    ∃ e : s ≃ₜ t, ∀ (p : s) (hp : p.val ∈ frontier s), (e p).val = (f ⟨p.val, hp⟩).val := by
  let aS := restrictImage a has
  let aF := restrictImage a haf
  let bS := restrictImage b hat
  let bF := restrictImage b hbf
  let c := aF.symm.trans (f.trans bF)
  let E := DiskExtension.extend c
  let e := aS.trans (E.trans bS.symm)
  refine ⟨e, fun p hp => b.injective ?_⟩
  let q : frontier s := ⟨p.val, hp⟩
  have hq : (aF q).val = (aS p).val :=
    (restrictImage_val a haf q).trans (restrictImage_val a has p).symm
  have ha : (aS p) = ⟨(aF q).val, mem_closedBall_zero_iff.mpr
      (mem_sphere_zero_iff_norm.mp (aF q).property).le⟩ := Subtype.ext hq.symm
  have hv := DiskExtension.extend_boundary c (aF q)
  rw [← ha] at hv
  have he : bS (e p) = E (aS p) := bS.apply_symm_apply _
  calc
    b (e p).val = (bS (e p)).val := (restrictImage_val b hat (e p)).symm
    _ = (c (aF q)).val := (congrArg (fun z : closedBall (0 : Plane) 1 => z.val) he).trans hv
    _ = b (f q).val := by
      change (bF (f (aF.symm (aF q)))).val = _
      rw [aF.symm_apply_apply]
      exact restrictImage_val b hbf (f q)

end Bolza.HyperbolicPants.BoundaryDiskTransport
