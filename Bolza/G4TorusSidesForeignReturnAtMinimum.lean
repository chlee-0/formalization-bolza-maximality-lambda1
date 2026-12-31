/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesMinimumAnnulusEntry
public import Bolza.G4TorusSidesForeignCuffEntry
import Bolza.G4TorusSidesForeignFixedVisit
import Bolza.G4TorusSidesInteriorCollarHalf
import Bolza.G4TorusSidesLiftedBicollar
public import Bolza.G4TorusSidesAnnulusBank
import Bolza.G4TorusSidesAnnularInterior
import Bolza.G4AmbientBridgeBoundary
import Bolza.G4AmbientBridgeCylinderAnnulus

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesForeignReturnAtMinimum

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesics PaperSkeleton.ClosedGeodesicsAxis
open PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.Straightening.AxisTranslations (Primitive)
open G4AmbientBridgeCylinder
open G4TorusSidesAnnulusBank (level)
open G4TorusSidesContactMinimum (IsContactMinimum)
open G4TorusSidesAnnularInterior (preconnected_interior_and_closure)
open G4TorusSidesInteriorCollarHalf (exists_collar_with_positive_half_inside)
open G4TorusSidesLiftedBicollar (exists_lifted_bicollar)
open G4TorusSidesMinimumAnnulusEntry (exists_interior_fixed_contact)
open G4TorusSidesForeignFixedVisit (exists_foreign_fixed_lift)
open G4TorusSidesForeignCuffEntry (exists_return_of_foreign_cuff_entry)
open scoped UpperHalfPlane

/-- A positive finite minimum gives a foreign cuff return if the
selected moving lift misses the core of the cyclic cylinder. -/
theorem exists_foreign_return_at_minimum {X : Surface} {g : X.group}
    (a : AxisData X g) (hg : Primitive g) (ξ : SimpleGeodesic X)
    (hξ : Represents X g ξ.path) (hlen : ξ.length = translationLength X g)
    {x : X.carrier} (p : Path x x) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hfinite : (range p ∩ range ξ.path).Finite)
    (hmin : IsContactMinimum p (range ξ.path)) (hne : (range p ∩ range ξ.path).Nonempty)
    (G : C(ℝ, ℍ)) (hpr : ∀ t : unitInterval, X.projection (G (t : ℝ)) = p t)
    (hG : ∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    {z : Cylinder} (Q : Path z z) (hproj : cylinderProjection a ∘ Q = p)
    (hQi : InjOn Q {t : unitInterval | (t : ℝ) < 1}) (hQe : ¬ Q.Homotopic (Path.refl z))
    (hQr : range (cylinderPoint a ∘ G) = range Q)
    (hdis : Disjoint (range Q) ({0} ×ˢ (univ : Set UnitAddCircle))) :
    ∃ (A : Set Cylinder) (E : unitInterval × UnitAddCircle ≃ₜ A)
        (k : X.group) (s t : ℝ), IsCompact A ∧
      level E 0 = range Q ∧ level E 1 = ({0} ×ˢ (univ : Set UnitAddCircle)) ∧
      frontier A = range Q ∪ ({0} ×ˢ (univ : Set UnitAddCircle)) ∧
      (¬ ∃ n : ℤ, k = g ^ n) ∧ s < t ∧
      cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a s)) ∈ range Q ∧
      cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a t)) ∈ range Q ∧
      cylinderProjection a (cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a s))) ≠
        cylinderProjection a (cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a t))) ∧
      ∀ v ∈ Ioo s t, cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a v)) ∈ interior A := by
  let T : Set Cylinder := {0} ×ˢ (univ : Set UnitAddCircle)
  have hT : IsClosed T := isClosed_singleton.prod isClosed_univ
  obtain ⟨A, E, hA, h₀, h₁, hfront⟩ :=
    G4AmbientBridgeCylinderAnnulus.exists_marked_cylinder_annulus Q hQi hQe hdis
  obtain ⟨C, hC, hCcore⟩ := exists_lifted_bicollar Q hQi hQe
  have hfront' : frontier A = level E 0 ∪ level E 1 := by
    rwa [h₀, h₁]
  have hclosure := (preconnected_interior_and_closure E hA.isClosed hfront').2
  have hPfront : range Q ⊆ frontier A := fun _ hv => hfront.symm.subset (Or.inl hv)
  have hPclosure : range Q ⊆ closure (interior A) := by
    rw [hclosure]
    exact hPfront.trans (frontier_subset_closure.trans hA.isClosed.closure_eq.subset)
  have hPU : range Q ⊆ Tᶜ := fun _ hv ht => disjoint_left.mp hdis hv ht
  have hfrontU : frontier A ∩ Tᶜ ⊆ range Q :=
    fun _ hv => (hfront.subset hv.1).resolve_right hv.2
  obtain ⟨F, hF, hFcore, hhalf⟩ := exists_collar_with_positive_half_inside hA.isClosed
    hT.isOpen_compl C hC hCcore hPU hfrontU hPfront hPclosure
  obtain ⟨w, hw, hwξ⟩ := exists_interior_fixed_contact a p hp hfinite hmin hne
    G hpr hG F hF (hFcore.trans hQr.symm) hhalf
  have hwT : w ∉ T := by
    intro ht
    have hfw : w ∈ frontier A := hfront.symm.subset (Or.inr ht)
    exact hfw.2 hw
  obtain ⟨k, u, hk, hku⟩ := exists_foreign_fixed_lift a ξ hξ hlen hwT hwξ
  have hvisit : cylinderPoint a ((k : ℍ ≃ᵢ ℍ) (axisLift a u)) ∈ interior A := by
    rwa [hku]
  have hQi' := G4AmbientBridgeBoundary.injective_on_lifted_trace Q p hproj hp
  obtain ⟨s, t, hsu, hut, hs, ht, hmarks, hspan⟩ :=
    exists_return_of_foreign_cuff_entry a hg ξ hξ hlen hk hA hfront hQi' hvisit
  exact ⟨A, E, k, s, t, hA, h₀, h₁, hfront, hk, hsu.trans hut, hs, ht, hmarks, hspan⟩

end Bolza.G4TorusSidesForeignReturnAtMinimum
