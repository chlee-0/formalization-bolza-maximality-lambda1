/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCollarSide
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Covering.AddCircle

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesSlitCuffChart

open Set Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial center)
open G4TorusSidesCollarSide (collarCore)

private def plane := Complex.equivRealProdCLM.toHomeomorph

/-- A cylinder cut open at one angular parameter, developed in the
plane with the core on the real axis. -/
def slitDomain (a : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo a (a + 1) ∧ z.im ∈ Radial}

theorem slitDomain_open (a : ℝ) : IsOpen (slitDomain a) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

private theorem phase_openEmbedding (a : ℝ) :
    IsOpenEmbedding (fun t : Ioo a (a + 1) => (t.val : UnitAddCircle)) := by
  letI periodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((AddCircle.continuous_mk' 1).comp continuous_subtypeVal) ?_ ?_
  · intro t s hs
    exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (p := (1 : ℝ)) (Ioo_subset_Ico_self t.property) (Ioo_subset_Ico_self s.property)).mp hs)
  · exact (AddCircle.isCoveringMap_coe (1 : ℝ)).isOpenMap.domRestrict isOpen_Ioo

/-- Read planar slit coordinates in the native cuff collar. -/
def slitChart {X : Surface} (G : Radial × UnitAddCircle → X.carrier)
    (a : ℝ) (z : slitDomain a) : X.carrier :=
  G (⟨z.val.im, z.property.2⟩, (z.val.re : UnitAddCircle))

theorem slitChart_openEmbedding {X : Surface} {G : Radial × UnitAddCircle → X.carrier}
    (hG : IsOpenEmbedding G) (a : ℝ) : IsOpenEmbedding (slitChart G a) := by
  let P : Set (ℝ × ℝ) := Ioo a (a + 1) ×ˢ Radial
  let E : slitDomain a ≃ₜ (Ioo a (a + 1) × Radial) :=
    (plane.isEmbedding.homeomorphOfSubsetRange (s := P) (by
      rw [plane.surjective.range_eq]
      exact subset_univ P)).trans (Homeomorph.Set.prod _ _)
  let J := Homeomorph.prodComm (Ioo a (a + 1)) Radial
  exact hG.comp ((IsOpenEmbedding.id.prodMap (phase_openEmbedding a)).comp
    (E.trans J).isOpenEmbedding)

theorem slitChart_mem_core_iff {X : Surface} {G : Radial × UnitAddCircle → X.carrier}
    (hG : IsOpenEmbedding G) {a : ℝ} (z : slitDomain a) :
    slitChart G a z ∈ collarCore G ↔ z.val.im = 0 := by
  constructor
  · rintro ⟨θ, hθ⟩
    have he := congrArg (fun p : Radial × UnitAddCircle => p.1.val) (hG.injective hθ)
    exact he.symm
  · intro hz
    refine ⟨(z.val.re : UnitAddCircle), ?_⟩
    exact congrArg G (Prod.ext (Subtype.ext hz.symm) rfl)

theorem core_sdiff_subset_range_slitChart {X : Surface} (G : Radial × UnitAddCircle → X.carrier)
    (a : ℝ) : collarCore G \ {G (center, (a : UnitAddCircle))} ⊆ range (slitChart G a) := by
  rintro w ⟨⟨θ, rfl⟩, hw⟩
  letI periodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let t := AddCircle.equivIco (1 : ℝ) a θ
  have ht : (t.val : UnitAddCircle) = θ := AddCircle.coe_equivIco
  have hat : a < t.val := lt_of_le_of_ne t.property.1 (fun he =>
    hw (mem_singleton_iff.mpr (congrArg (fun u : UnitAddCircle => G (center, u))
      (ht.symm.trans (congrArg (fun v : ℝ => (v : UnitAddCircle)) he.symm)))))
  let z : slitDomain a := ⟨(t.val : ℂ), by
    change ((t.val : ℂ).re ∈ Ioo a (a + 1)) ∧ (t.val : ℂ).im ∈ Radial
    rw [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨⟨hat, t.property.2⟩, center.property⟩⟩
  refine ⟨z, ?_⟩
  change slitChart G a z = G (center, θ)
  unfold slitChart
  apply congrArg G
  apply Prod.ext
  · apply Subtype.ext
    change (t.val : ℂ).im = 0
    exact Complex.ofReal_im t.val
  · change ((t.val : ℂ).re : UnitAddCircle) = θ
    rw [Complex.ofReal_re]
    exact ht

end Bolza.G4TorusSidesSlitCuffChart
