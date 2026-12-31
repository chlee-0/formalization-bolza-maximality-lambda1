/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalRim
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalRimPuncture

open Set Topology Metric
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
open PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
open CutMeshPlanarNormalRim

private theorem circle_puncture_preconnected (z : UnitAddCircle) :
    IsPreconnected (({z} : Set UnitAddCircle)ᶜ) := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective z
  change circlePoint a = z at ha
  have he : circlePoint '' Ioo a (a + 1) = ({z} : Set UnitAddCircle)ᶜ := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩ h
      have ht' : t ∈ Ico a (a + 1) := ⟨ht.1.le, ht.2⟩
      have ha' : a ∈ Ico a (a + 1) := ⟨le_rfl, lt_add_of_pos_right _ zero_lt_one⟩
      exact ht.1.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a) ht' ha').mp
        ((mem_singleton_iff.mp h).trans ha.symm)).symm
    · intro hx
      let t := AddCircle.equivIco (1 : ℝ) a x
      have hv : circlePoint t.val = x := AddCircle.coe_equivIco
      refine ⟨t.val, ⟨lt_of_le_of_ne t.property.1 ?_, t.property.2⟩, hv⟩
      intro ht
      exact hx (mem_singleton_iff.mpr (hv.symm.trans ((congrArg circlePoint ht.symm).trans ha)))
  rw [← he]
  exact isPreconnected_Ioo.image _ (AddCircle.continuous_mk' (1 : ℝ)).continuousOn

theorem rim_puncture_preconnected (z : Rim) : IsPreconnected (({z} : Set Rim)ᶜ) := by
  have h := (circle_puncture_preconnected (rimCircle z)).image rimCircle.symm
    rimCircle.symm.continuous.continuousOn
  rw [image_compl_eq rimCircle.symm.bijective, image_singleton, rimCircle.symm_apply_apply] at h
  exact h

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

theorem cut_rim_puncture_preconnected_of_upstream (R : CellRealization K M) (removed : Finset (Fin e))
    (hd : MarkedDisk R removed) (x : TreeCut R removed) (hx : x ∈ retainedRim R removed) :
    IsPreconnected (retainedRim R removed \ {x}) := by
  obtain ⟨E, hE⟩ := hd
  let z : Rim := ⟨(E x).val, (hE x).mpr hx⟩
  let f : Rim → TreeCut R removed := fun w => E.symm (rimPoint w)
  have hfx : f z = x :=
    E.symm_apply_apply x
  have hi : Function.Injective f := by
    intro p q h
    have he : rimPoint p = rimPoint q := E.symm.injective h
    apply Subtype.ext
    exact congrArg (fun w : Disk => w.val) he
  have hc : Continuous f :=
    E.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)
  have he : f '' ({z} : Set Rim)ᶜ = retainedRim R removed \ {x} := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : (E (f w)).val ∈ sphere (0 : Plane) 1 := by
        change (E (E.symm (rimPoint w))).val ∈ _
        rw [E.apply_symm_apply]
        exact w.property
      refine ⟨(hE _).mp hw', ?_⟩
      intro he
      exact hw (mem_singleton_iff.mpr (hi ((mem_singleton_iff.mp he).trans hfx.symm)))
    · rintro ⟨hy, hne⟩
      let w : Rim := ⟨(E y).val, (hE y).mpr hy⟩
      have hfy : f w = y := E.symm_apply_apply y
      exact ⟨w, fun hw => hne (mem_singleton_iff.mpr
        (hfy.symm.trans ((congrArg f (mem_singleton_iff.mp hw)).trans hfx))), hfy⟩
  rw [← he]
  exact (rim_puncture_preconnected z).image f hc.continuousOn

end Bolza.CutMeshPlanarNormalRimPuncture
