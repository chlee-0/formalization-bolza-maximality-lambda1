/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaRimRetraction
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaModelRim
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaNullInCut
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionReadout
import Bolza.PeakMarkedChart.PeriodCircle
import all Bolza.PaperSkeleton.BolzaFN.Essential
import Mathlib.Topology.Covering.AddCircle

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaEssentialRim

open Set Model Geodesics
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open PeakMarkedChart.PeriodCircle
open BolzaFN (closes_of_null)
open HighSystoleGeometryBetaPartitionModel HighSystoleGeometryBetaModelRim
open HighSystoleGeometryBetaRimRetraction HighSystoleGeometryBetaNullInCut
open HighSystoleGeometryBetaPartitionReadout

/-- The parameterized rim is essential in the open four-holed model.
Its image under radial retraction has the original circle parameter. -/
theorem model_rim_essential (b : Bool) {x : ↥(interior fourHoledRegion)} (p : Path x x)
    (hp : ∀ t, (p t).val = partitionLoop b t) :
    ¬ p.Homotopic (Path.refl x) := by
  obtain ⟨F, hF⟩ := exists_rim_retraction b
  let E := periodHomeomorph (partitionLoop b) (partitionLoop_half_open b)
  let e := E.trans (Homeomorph.setCongr (partitionLoop_range b))
  let G : C(↥(interior fourHoledRegion), UnitAddCircle) :=
    ⟨fun z => e.symm (F z), e.symm.continuous.comp F.continuous⟩
  have hG (t : unitInterval) : G (p t) = PeakMarkedChart.AnnularSlit.angle t := by
    have hm : (p t).val ∈ frontier (partitionBox b) := by
      rw [hp t, ← partitionLoop_range b]
      exact mem_range_self t
    have he : (e (PeakMarkedChart.AnnularSlit.angle t)).val = partitionLoop b t :=
      periodHomeomorph_angle _ (partitionLoop_half_open b) t
    have hpt : F (p t) = e (PeakMarkedChart.AnnularSlit.angle t) :=
      Subtype.ext ((hF (p t) hm).trans ((hp t).trans he.symm))
    change e.symm (F (p t)) = _
    rw [hpt, e.symm_apply_apply]
  intro hn
  let g : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hlift : ((↑) : ℝ → UnitAddCircle) ∘ g = p.map G.continuous := by
    funext t
    exact (hG t).symm
  have hclose := closes_of_null (AddCircle.isCoveringMap_coe (1 : ℝ))
    (p.map G.continuous) g hlift (hn.map G)
  exact one_ne_zero (show (1 : ℝ) = 0 from hclose)

/-- The selected model rim stays essential after the two original
cuffs are reglued. -/
theorem ambient_rim_essential {X : Surface} {c₀ α : SimpleGeodesic X}
    (R : MarkedFourBankReadout c₀ α) (b : Bool)
    {x : ↥((range c₀.path ∪ range α.path)ᶜ)} (p : Path x x)
    (hp : ∀ t, (R.interiorEquiv.symm (p t)).val = partitionLoop b t) :
    ¬ (p.map continuous_subtypeVal).Homotopic (Path.refl x.val) := by
  intro hn
  have h := null_in_cut_of_ambient_null c₀ α p hn
  let F : C(↥((range c₀.path ∪ range α.path)ᶜ), ↥(interior fourHoledRegion)) :=
    ⟨R.interiorEquiv.symm, R.interiorEquiv.symm.continuous⟩
  exact model_rim_essential b (p.map F.continuous) hp (h.map F)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaEssentialRim
