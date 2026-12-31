/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesForeignReturnAtMinimum
public import Bolza.G4TorusSidesMinimumCoreContact
import Bolza.G4TorusSidesCoreReturn
public import Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
import Bolza.G4AmbientBridgeBoundary
import Bolza.G4AmbientBridgeNativeTrace
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesPositiveMinimum

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesics PaperSkeleton.ClosedGeodesicsAxis
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open PaperSkeleton.ClosedGeodesicsHomotopy
open PaperSkeleton.Straightening.SimpleGeodesics (simpleGeodesic_class)
open G4AmbientBridgeCylinder G4AmbientBridgeLift
open G4TorusSidesContactMinimum G4TorusSidesForeignReturnAtMinimum
open G4TorusSidesMinimumCoreContact
open G4TorusSidesCoreReturn (exists_adjacent_core_contacts)
open scoped UpperHalfPlane

private theorem foreign_axis_projects_to_cuff {X : Surface} {g : X.group}
    (a : AxisData X g) (ξ : SimpleGeodesic X)
    (hξ : Represents X g ξ.path) (hlen : ξ.length = translationLength X g)
    (k : X.group) (t : ℝ) :
    cylinderProjection a (cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a t))) ∈ range ξ.path := by
  rw [cylinderProjection_point, projection_invariant, ← cylinderProjection_point a (axisLift a t),
    cylinderPoint_axis]
  exact (projected_core ξ a hξ hlen).subset ⟨(0, (t : UnitAddCircle)), ⟨rfl, mem_univ _⟩, rfl⟩

/-- A positive finite minimum has a marked cyclic return, either
along the core or along a foreign translate of the cuff. -/
theorem exists_cyclic_return_at_positive_minimum {X : Surface} {g : X.group}
    (a : AxisData X g) (hg : PaperSkeleton.Straightening.AxisTranslations.Primitive g)
    (ξ : SimpleGeodesic X) (hξ : Represents X g ξ.path) (hlen : ξ.length = translationLength X g)
    {x : X.carrier} (p : Path x x) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hfin : (range p ∩ range ξ.path).Finite) (hmin : IsContactMinimum p (range ξ.path))
    (hne : (range p ∩ range ξ.path).Nonempty)
    (G : C(ℝ, ℍ)) (hpr : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    {z : Cylinder} (Q : Path z z) (hproj : cylinderProjection a ∘ Q = p)
    (hQi : InjOn Q {t : unitInterval | (t : ℝ) < 1}) (hQe : ¬ Q.Homotopic (Path.refl z))
    (hQr : range (cylinderPoint a ∘ G) = range Q) :
    ∃ (k : X.group) (s t : ℝ),
      let H (r : ℝ) := cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a r))
      s < t ∧ H s ∈ range Q ∧ H t ∈ range Q ∧
        cylinderProjection a (H s) ≠ cylinderProjection a (H t) ∧
        ∀ w ∈ Ioo s t, H w ∉ range Q := by
  let T : Set Cylinder := {0} ×ˢ (univ : Set UnitAddCircle)
  by_cases hd : Disjoint (range Q) T
  · obtain ⟨A, _, k, s, t, _, _, _, hfront, _, hst, hs, ht, hmarks, hgap⟩ :=
      exists_foreign_return_at_minimum a hg ξ hξ hlen p hp hfin hmin hne
        G hpr hG Q hproj hQi hQe hQr hd
    refine ⟨k, s, t, hst, hs, ht, hmarks, ?_⟩
    intro w hw hwQ
    exact (hfront.symm.subset (Or.inl hwQ)).2 (hgap w hw)
  · obtain ⟨w, hw, hwT⟩ := not_disjoint_iff_nonempty_inter.mp hd
    have hw₀ : w.1 = 0 := hwT.1
    obtain ⟨v, hv, hv₀, hne'⟩ :=
      exists_second_core_contact a ξ hξ hlen p hp hfin hmin G hpr hG Q hQi hQr hw hw₀
    have hpQ : cylinderProjection a '' range Q = range p := by rw [← range_comp, hproj]
    have hfinQ : (cylinderProjection a '' range Q ∩ range ξ.path).Finite := by rwa [hpQ]
    obtain ⟨s, t, _, _, hst, hs, ht, hmarks, hgap⟩ :=
      exists_adjacent_core_contacts a ξ hξ hlen hfinQ hv hv₀ hw hw₀ hne'
    refine ⟨1, s, t, ?_⟩
    have hone (r : ℝ) :
        cylinderPoint a (((1 : X.group) : ℍ ≃ᵢ ℍ) (axisLift a r)) =
          (0, (r : UnitAddCircle)) := by
      simpa using cylinderPoint_axis a r
    dsimp only
    simp only [hone]
    exact ⟨hst, hs, ht, hmarks, hgap⟩

/-- A positive finite contact minimum has at least two native marks. -/
theorem not_subsingleton_at_positive_minimum {X : Surface} {x : X.carrier} (p : Path x x)
    (ξ : SimpleGeodesic X) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hh : FreeHomotopic X p ξ.path) (hfin : (range p ∩ range ξ.path).Finite)
    (hmin : IsContactMinimum p (range ξ.path)) (hne : (range p ∩ range ξ.path).Nonempty) :
    ¬ (range p ∩ range ξ.path).Subsingleton := by
  obtain ⟨g, hg, _, hξ, hlen⟩ := simpleGeodesic_class X ξ
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  obtain ⟨G, z, Q, hpr, hG, hproj, hQi, hQe, hQr⟩ :=
    G4AmbientBridgeNativeTrace.exists_native_loop a p
      (represents_of_freeHomotopic X g ξ.path p hξ hh.symm) hp
  obtain ⟨k, s, t, _, hs, ht, hmarks, _⟩ := exists_cyclic_return_at_positive_minimum a hg
    ξ hξ hlen p hp hfin hmin hne G hpr hG Q hproj hQi hQe hQr
  have hpQ : cylinderProjection a '' range Q = range p := by rw [← range_comp, hproj]
  intro hsingle
  exact hmarks (hsingle
    ⟨hpQ.subset (mem_image_of_mem _ hs), foreign_axis_projects_to_cuff a ξ hξ hlen k s⟩
    ⟨hpQ.subset (mem_image_of_mem _ ht), foreign_axis_projects_to_cuff a ξ hξ hlen k t⟩)

end Bolza.G4TorusSidesPositiveMinimum
