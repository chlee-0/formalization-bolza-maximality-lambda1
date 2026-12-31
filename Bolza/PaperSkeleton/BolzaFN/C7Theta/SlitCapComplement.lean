/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapChart
public import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitPlanarCaps
public import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitComplement

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapComplement

open Set Topology
open SphereMarking (Sphere)
open PaperSkeleton.Theta (pantsRegion)
open SlitSphericalCaps (cap edge_subset_interior_cap)
open CutMeshPlanarNormalPlaneInSphere (includePlane interior_includePlane_image)

def capComplement (d : ℝ) : Set Sphere := (⋃ i, interior (cap d i))ᶜ

theorem capComplement_subset_uncut {d : ℝ} (hd : d < 1) :
    capComplement d ⊆ SlitComplement.uncut := by
  intro q hq hcut
  obtain ⟨i, hi⟩ := mem_iUnion.mp hcut
  exact hq (mem_iUnion.mpr ⟨i, edge_subset_interior_cap hd i hi⟩)

/-- Removing the interiors of the three round caps gives the compact
pants region on the marked sphere. -/
theorem capComplement_pants {d : ℝ} (hd : 3 / 4 ≤ d) (hmax : d < 1) :
    Nonempty (capComplement d ≃ₜ pantsRegion) := by
  obtain ⟨G, C, hdis, hcap, hG⟩ := SlitCapChart.exists_common_cap_chart hd hmax
  obtain ⟨H⟩ := SlitPlanarCaps.complement_homeomorphic C hdis hcap
  have hi (i : Fin 3) : G '' interior (cap d i) = includePlane '' interior (C i) := by
    rw [G.image_interior, hG i, interior_includePlane_image]
  have him : G '' capComplement d = (⋃ i, includePlane '' interior (C i))ᶜ := by
    rw [capComplement, image_compl_eq G.bijective, image_iUnion]
    simp only [hi]
  exact ⟨(G.image _).trans ((Homeomorph.setCongr him).trans H)⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapComplement
