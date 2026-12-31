/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleDevelopedPatchChart
import Bolza.TorusSideHandleClosedAffineFibres
import Bolza.PaperSkeleton.BersDraft.CutMeshExistNativeSimplex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleDevelopedFaceLocal

open Set Filter Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshExistNativeSimplex
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartFanTriangles
open TorusSideHandleAffineCompression TorusSideHandleClosedAffineFibres
open scoped UpperHalfPlane

variable {X : Surface}

private theorem patchParam_injective (P : TrianglePatch X) : Function.Injective (patchParam P) := by
  intro t s h
  apply (nativeSimplexChart P.x P.p P.q P.nondegenerate).injective
  apply Subtype.ext
  simpa only [patchParam_eq_nativeSimplexChart] using h

/-- Near a developed point, the native points of its face come from
the prescribed open neighborhood in the closed cut. Compactness
excludes the image of the other face parameters. -/
theorem eventually_developed_face_parameter_near {Y : Type} [TopologicalSpace Y]
    (P : TrianglePatch X) (G : C(FaceDomain, Y)) (g : ℍ ≃ᵢ ℍ) (t : FaceDomain)
    {V : Set Y} (hV : IsOpen V) (ht : G t ∈ V) :
    ∀ᶠ u in 𝓝 (g (patchParam P t)),
      u ∈ g '' triangle P.x P.p P.q → ∃ s, G s ∈ V ∧ g (patchParam P s) = u := by
  let L (s : FaceDomain) := g (patchParam P s)
  let Z : Set FaceDomain := G ⁻¹' Vᶜ
  have hZ : IsCompact Z := (hV.isClosed_compl.preimage G.continuous).isCompact
  have hclosed : IsClosed (L '' Z) := (hZ.image (g.continuous.comp (patchParam P).continuous)).isClosed
  have hinj : Function.Injective L := g.injective.comp (patchParam_injective P)
  have hmark : L t ∉ L '' Z := by
    rintro ⟨s, hs, he⟩
    have h : s = t := hinj he
    subst s
    exact hs ht
  filter_upwards [hclosed.isOpen_compl.mem_nhds hmark] with u hu htri
  obtain ⟨v, hv, he⟩ := htri
  obtain ⟨s, hs⟩ := (nativeSimplexChart P.x P.p P.q P.nondegenerate).surjective ⟨v, hv⟩
  have hL : L s = u := by
    change g (patchParam P s) = u
    rw [patchParam_eq_nativeSimplexChart]
    exact (congrArg (fun z : triangle P.x P.p P.q => g z.val) hs).trans he
  exact ⟨s, Classical.byContradiction (fun h => hu ⟨s, h, hL⟩), hL⟩

end Bolza.TorusSideHandleDevelopedFaceLocal
