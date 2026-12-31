/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWallContraction
import all Bolza.PaperSkeleton.BolzaFN.Essential
import all Bolza.PaperSkeleton.MetricPants.RelativeSeamHomotopy
import Bolza.PaperSkeleton.Straightening.CrosscutLift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaNullInCut

open Set Model Geodesics ClosedGeodesicsLoops
open ThinPartNativeHalfspaces
open BolzaFN (closes_of_null)
open MetricPants.RelativeSeamHomotopy (continuous_interpolated_paths)
open HighSystoleGeometryBetaWallContraction
open scoped UpperHalfPlane

private theorem pathPoint_same (z : ℍ) (t : unitInterval) : pathPoint z z t = z := by
  apply coordinates_injective
  rw [coordinates_pathPoint, ← add_smul, sub_add_cancel, one_smul]

/-- Null-homotopy in the ambient surface of a loop in the double cut
implies null-homotopy in the open double cut. -/
theorem null_in_cut_of_ambient_null {X : Surface} (c₀ α : SimpleGeodesic X)
    {x : ↥((range c₀.path ∪ range α.path)ᶜ)} (p : Path x x)
    (hn : (p.map continuous_subtypeVal).Homotopic (Path.refl x.val)) :
    p.Homotopic (Path.refl x) := by
  let P : Path x.val x.val := p.map continuous_subtypeVal
  obtain ⟨z, hz⟩ := projection_surjective X x.val
  let cov := projection_covering X
  let g := cov.liftPath P.toContinuousMap z (P.source.trans hz.symm)
  have hg : X.projection ∘ g = P :=
    ((cov.eq_liftPath_iff' (P.source.trans hz.symm)).mp (show g = _ from rfl)).1
  have hproj (t : unitInterval) : X.projection (g t) = (p t).val := congrFun hg t
  have hclose : g 1 = g 0 := closes_of_null cov P g hg hn
  have hoff (s t : unitInterval) :
      X.projection (pathPoint (g t) (g 0) s) ∈ (range c₀.path ∪ range α.path)ᶜ := by
    rintro (hc | hc)
    · exact projected_contraction_avoids_cuff c₀ g
        (fun u hu => by
          rw [hproj u] at hu
          exact (p u).property (Or.inl hu)) s t hc
    · exact projected_contraction_avoids_cuff α g
        (fun u hu => by
          rw [hproj u] at hu
          exact (p u).property (Or.inr hu)) s t hc
  let H (w : unitInterval × unitInterval) : ↥((range c₀.path ∪ range α.path)ᶜ) :=
    ⟨X.projection (pathPoint (g w.2) (g 0) w.1), hoff w.1 w.2⟩
  have hH : Continuous H :=
    ((projection_continuous X).comp
      (continuous_interpolated_paths g (ContinuousMap.const unitInterval (g 0)))).subtype_mk _
  refine ⟨{ toFun := H, continuous_toFun := hH
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · apply Subtype.ext
    change X.projection (pathPoint (g t) (g 0) 0) = (p t).val
    have he : pathPoint (g t) (g 0) (0 : unitInterval) = g t := pathPoint_start _ _
    rw [he]
    exact hproj t
  · apply Subtype.ext
    change X.projection (pathPoint (g t) (g 0) 1) = x.val
    have he : pathPoint (g t) (g 0) (1 : unitInterval) = g 0 := pathPoint_end _ _
    rw [he, hproj 0, p.source]
  · have ht' : t = 0 ∨ t = 1 := ht
    rcases ht' with rfl | rfl
    · apply Subtype.ext
      change X.projection (pathPoint (g 0) (g 0) s) = (p 0).val
      rw [pathPoint_same, hproj]
    · apply Subtype.ext
      change X.projection (pathPoint (g 1) (g 0) s) = (p 1).val
      rw [hclose, pathPoint_same, ← hclose, hproj]

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaNullInCut
