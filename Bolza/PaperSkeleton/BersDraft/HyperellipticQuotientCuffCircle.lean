/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffAxis
public import Mathlib.Topology.Covering.AddCircle
import Bolza.ThinPartFermiQuotient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffCircle

open Model Geodesics HyperellipticQuotientCuffAxis
open Bolza.ThinBalancedCut.CuffGeometry ThinPartFermiQuotient
open Set Topology
open scoped UpperHalfPlane

variable {X : GenusTwo}

/-- A continuous periodic parametrization descends to the unit circle,
with its original values at all real representatives. -/
theorem periodic_unitCircle {Y : Type*} [TopologicalSpace Y] (f : ℝ → Y)
    (hf : Continuous f) (hp : Function.Periodic f 1) :
    ∃ e : C(UnitAddCircle, Y), ∀ t : ℝ, e (t : UnitAddCircle) = f t := by
  have hclose : f 0 = f 1 := by
    simpa only [zero_add] using (hp 0).symm
  let e : C(UnitAddCircle, Y) := ⟨AddCircle.liftIco 1 0 f,
    AddCircle.liftIco_zero_continuous hclose hf.continuousOn⟩
  let g (t : ℝ) : UnitAddCircle × Y := ((t : UnitAddCircle), f t)
  have hg : Function.Periodic g 1 := fun t => Prod.ext
    (AddCircle.coe_add_period (1 : ℝ) t) (hp t)
  refine ⟨e, fun t => ?_⟩
  obtain ⟨s, hs, he⟩ := hg.exists_mem_Ico₀ (zero_lt_one : (0 : ℝ) < 1) t
  have hcoe : (t : UnitAddCircle) = (s : UnitAddCircle) := congrArg Prod.fst he
  have hval : f t = f s := congrArg Prod.snd he
  rw [hcoe, hval]
  exact AddCircle.liftIco_zero_coe_apply hs

theorem cuff_periodic_continuous (c : SimpleGeodesic X.val) : Continuous c.periodicExtension := by
  obtain ⟨G, hG, hproj⟩ := exists_centered_cuff_axis c 0
  have he : (fun t : ℝ => X.val.projection (G (c.length * t))) = c.periodicExtension :=
    funext fun t => by simpa only [zero_add] using hproj t
  rw [← he]
  exact (ClosedGeodesicsLoops.projection_continuous X.val).comp
    (hG.continuous.comp (continuous_const.mul continuous_id))

/-- The actual cuff is parametrized by an embedded arclength circle. -/
theorem exists_cuff_circle (c : SimpleGeodesic X.val) :
    ∃ e : C(UnitAddCircle, X.val.carrier), Function.Injective e ∧
      (∀ t : ℝ, e (t : UnitAddCircle) = c.periodicExtension t) ∧ range e = range c.path := by
  obtain ⟨e, he⟩ := periodic_unitCircle c.periodicExtension (cuff_periodic_continuous c) c.periodic
  refine ⟨e, ?_, he, ?_⟩
  · intro u v huv
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective v
    exact (circle_eq_iff s t).2 ((cuff_eq_iff_integer c s t).1
      ((he s).symm.trans (huv.trans (he t))))
  · rw [← range_periodic_cuff c]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨t, (he t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(t : UnitAddCircle), he t⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffCircle
