/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFanTriangles
import Bolza.PeakTraceLemmasLineChord
import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeTriangleTransport

open Set Topology
open ThinPartNativeHalfspaces ThinPartFanMeasure ThinPartFanTriangles
open PeakTraceLemmasLineChord (chord_eq_line_segment)
open CutMeshTriangleBoundary (spoke_symm)
open scoped UpperHalfPlane

theorem spoke_eq_range_pathPoint (p q : ℍ) : spoke p q = range (pathPoint p q) := by
  ext z
  constructor
  · rintro ⟨t, ht, ht', hz⟩
    let v : unitInterval := ⟨t, ht, ht'⟩
    exact ⟨v, coordinates_injective ((coordinates_pathPoint p q v).trans hz.symm)⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v.val, v.property.1, v.property.2, coordinates_pathPoint p q v⟩

private theorem spoke_isometry_ordered (g : ℍ ≃ᵢ ℍ) (G : ℝ → ℍ) (hG : Isometry G)
    {s t : ℝ} (hst : s ≤ t) :
    g '' spoke (G s) (G t) = spoke (g (G s)) (g (G t)) := by
  have h₁ : spoke (G s) (G t) = G '' Icc s t :=
    (spoke_eq_range_pathPoint _ _).trans (chord_eq_line_segment G hG hst)
  have h₂ : spoke (g (G s)) (g (G t)) = (g ∘ G) '' Icc s t :=
    (spoke_eq_range_pathPoint _ _).trans (chord_eq_line_segment (g ∘ G) (g.isometry.comp hG) hst)
  rw [h₁, Set.image_image, h₂] <;> rfl

/-- An actual hyperbolic isometry maps the entire closed affine-coordinate
spoke to the spoke between the transported endpoints. -/
theorem spoke_isometry_image (g : ℍ ≃ᵢ ℍ) (p q : ℍ) :
    g '' spoke p q = spoke (g p) (g q) := by
  obtain ⟨G, s, t, hG, _, rfl, rfl, _, _⟩ := pair_ordered_line p q
  rcases le_total s t with h | h
  · exact spoke_isometry_ordered g G hG h
  · rw [spoke_symm (G s) (G t), spoke_symm (g (G s)) (g (G t))]
    exact spoke_isometry_ordered g G hG h

/-- Development by a hyperbolic isometry agrees with transporting the
three vertices of the literal native triangle. -/
theorem triangle_isometry_image (g : ℍ ≃ᵢ ℍ) (x p q : ℍ) :
    g '' triangle x p q = triangle (g x) (g p) (g q) := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨w, hw, huw⟩ := (triangle_nested x p q u).mpr hu
    exact (triangle_nested (g x) (g p) (g q) (g u)).mp
      ⟨g w, (spoke_isometry_image g p q).le (mem_image_of_mem g hw),
        (spoke_isometry_image g x w).le (mem_image_of_mem g huw)⟩
  · intro hz
    obtain ⟨w, hw, hzw⟩ := (triangle_nested (g x) (g p) (g q) z).mpr hz
    obtain ⟨v, hv, rfl⟩ := (spoke_isometry_image g p q).symm.le hw
    obtain ⟨u, hu, rfl⟩ := (spoke_isometry_image g x v).symm.le hzw
    exact ⟨u, (triangle_nested x p q u).mp ⟨v, hv, hu⟩, rfl⟩

theorem triangleInterior_isometry_image (g : ℍ ≃ᵢ ℍ) (x p q : ℍ) :
    g '' interior (triangle x p q) = interior (triangle (g x) (g p) (g q)) := by
  change g.toHomeomorph '' interior (triangle x p q) = _
  rw [g.toHomeomorph.image_interior]
  exact congrArg interior (triangle_isometry_image g x p q)

end Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeTriangleTransport
