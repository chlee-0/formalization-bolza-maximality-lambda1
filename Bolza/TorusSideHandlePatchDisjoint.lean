/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleTriangleTransport
public import Bolza.PaperSkeleton.ClosedGeodesicsLoops
public import Bolza.PaperSkeleton.BersDraft.CutTopologyTriangleProjection
import Bolza.PaperSkeleton.Straightening.AxisTranslations
import Mathlib.MeasureTheory.Measure.AEDisjoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandlePatchDisjoint

open Set Topology MeasureTheory
open PaperSkeleton.Model PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartAmbientCharts (branch branch_symm)
open PaperSkeleton.Straightening.AxisTranslations (deck_eval_injective)
open ThinPartFanTriangles TorusSideHandleTriangleTransport
open scoped UpperHalfPlane

variable {X : Surface}

/-- The actual open triangle after applying a surface deck motion to all
three of its vertices. -/
def developedInterior (T : TrianglePatch X) (g : X.group) : Set ℍ :=
  interior (triangle ((g : ℍ ≃ᵢ ℍ) T.x) ((g : ℍ ≃ᵢ ℍ) T.p) ((g : ℍ ≃ᵢ ℍ) T.q))

theorem mem_developedInterior_iff (T : TrianglePatch X) (g : X.group) (z : ℍ) :
    z ∈ developedInterior T g ↔ (g : ℍ ≃ᵢ ℍ).symm z ∈ interior (triangle T.x T.p T.q) := by
  simpa only [developedInterior, IsometryEquiv.apply_symm_apply] using
    mem_interior_deck_triangle_iff X g (w := (g : ℍ ≃ᵢ ℍ).symm z) T.nondegenerate

theorem projection_developedInterior_subset (T : TrianglePatch X) (g : X.group) :
    X.projection '' developedInterior T g ⊆ T.face := by
  rintro _ ⟨z, hz, rfl⟩
  let w := (g : ℍ ≃ᵢ ℍ).symm z
  have hw : w ∈ interior (triangle T.x T.p T.q) := (mem_developedInterior_iff T g z).mp hz
  have he : (g : ℍ ≃ᵢ ℍ) w = z := (g : ℍ ≃ᵢ ℍ).apply_symm_apply z
  exact ⟨w, interior_subset hw, (projection_invariant X g w).symm.trans (congrArg X.projection he)⟩

private theorem native_volume_open_pos (X : Surface) {U : Set X.carrier}
    (ho : IsOpen U) (hne : U.Nonempty) : 0 < PaperSkeleton.Model.volume X U := by
  have hv : PaperSkeleton.Model.volume X =
      ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient :=
    ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback
  rw [hv]
  exact ThinPartSourceVolume.metricVolume_open_positive X.group X.disjoint X.projection
    X.quotient X.projection_eq X.localDiffeo X.pullback U ho hne

private theorem projection_injOn_triangle (P : TrianglePatch X) :
    InjOn X.projection (triangle P.x P.p P.q) := by
  have hbranch := (branch X.group X.disjoint P.center).symm.injOn
  change InjOn (branch X.group X.disjoint P.center).symm (branch X.group X.disjoint P.center).target at hbranch
  rw [branch_symm] at hbranch
  intro u hu v hv h
  apply hbranch (P.inBranch hu) (P.inBranch hv)
  apply X.quotient.injective
  simpa only [X.projection_eq] using h

/-- The actual mesh's almost-everywhere disjoint face patches give
disjoint interiors upstairs for every choice of deck developments. -/
theorem disjoint_developedInteriors_of_aedisjoint (P Q : TrianglePatch X) (g h : X.group)
    (hae : AEDisjoint (PaperSkeleton.Model.volume X) P.face Q.face) :
    Disjoint (developedInterior P g) (developedInterior Q h) := by
  apply Set.disjoint_left.mpr
  intro z hzP hzQ
  let U := X.projection '' developedInterior P g
  let V := X.projection '' developedInterior Q h
  have hoU : IsOpen U := (projection_covering X).isOpenMap _ isOpen_interior
  have hoV : IsOpen V := (projection_covering X).isOpenMap _ isOpen_interior
  have hpos := native_volume_open_pos X (hoU.inter hoV)
    ⟨X.projection z, ⟨z, hzP, rfl⟩, ⟨z, hzQ, rfl⟩⟩
  have hsub : U ∩ V ⊆ P.face ∩ Q.face :=
    inter_subset_inter (projection_developedInterior_subset P g) (projection_developedInterior_subset Q h)
  exact (not_le_of_gt hpos) ((measure_mono hsub).trans_eq hae.eq)

/-- For two occurrences of one face, distinct deck translates of its
injective native triangle have disjoint interiors. -/
theorem disjoint_developedInteriors_of_ne (P : TrianglePatch X) {g h : X.group} (hne : g ≠ h) :
    Disjoint (developedInterior P g) (developedInterior P h) := by
  apply Set.disjoint_left.mpr
  intro z hzG hzH
  let u := (g : ℍ ≃ᵢ ℍ).symm z
  let v := (h : ℍ ≃ᵢ ℍ).symm z
  have hu : u ∈ interior (triangle P.x P.p P.q) := (mem_developedInterior_iff P g z).mp hzG
  have hv : v ∈ interior (triangle P.x P.p P.q) := (mem_developedInterior_iff P h z).mp hzH
  have hg : (g : ℍ ≃ᵢ ℍ) u = z := (g : ℍ ≃ᵢ ℍ).apply_symm_apply z
  have hh : (h : ℍ ≃ᵢ ℍ) v = z := (h : ℍ ≃ᵢ ℍ).apply_symm_apply z
  have he : X.projection u = X.projection v :=
    (projection_invariant X g u).symm.trans
      ((congrArg X.projection (hg.trans hh.symm)).trans (projection_invariant X h v))
  have huv : u = v := projection_injOn_triangle P (interior_subset hu) (interior_subset hv) he
  have hh' : (h : ℍ ≃ᵢ ℍ) u = z := (congrArg (h : ℍ ≃ᵢ ℍ) huv).trans hh
  exact hne (deck_eval_injective X u (hg.trans hh'.symm))

end Bolza.TorusSideHandlePatchDisjoint
