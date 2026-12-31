/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCoherentFaces
import Bolza.TorusTwoHoledCutClippedCellCoverage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCoherentCoverage

open Set Topology MeasureTheory PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutCompatibleCore
open TorusTwoHoledCutClippedRefinement TorusTwoHoledCutLabelledFan
open TorusTwoHoledCutNativeFanCoverage TorusTwoHoledCutClippedCellCoverage
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A}

private theorem pull_cast_eq {i j : Fin C.core.count} (h : i = j)
    (G : C(FaceDomain, C.core.piece i)) :
    pullToSide C.core j ((cast (congrArg (fun a => C(FaceDomain, C.core.piece a)) h) G :
      C(FaceDomain, C.core.piece j)) '' positiveWeights) =
      pullToSide C.core i (G '' positiveWeights) := by
  subst j
  rfl

theorem sideMap_trace (F : ClosedFaces C P d) (k : Fin C.core.count) (q : SideFace F k) :
    (F.patch q.val).face =ᵐ[PaperSkeleton.Model.volume X]
      pullToSide C.core k (sideMap F k q '' positiveWeights) := by
  unfold sideMap
  rw [pull_cast_eq (C := C) q.property]
  exact F.trace q.val

theorem side_patch_cover (F : ClosedFaces C P d) (k : Fin C.core.count)
    {m : ℕ} (E : Fin m ≃ SideFace F k) :
    C.core.side k =ᵐ[PaperSkeleton.Model.volume X] ⋃ j, (F.patch (E j).val).face := by
  letI finiteLeaves : Finite (RefinedFace P d) := refinedFace_finite P d
  have ha : ∀ᵐ x ∂(PaperSkeleton.Model.volume X), ∀ q,
      x ∈ (F.patch q).face ↔ x ∈ pullToSide C.core (F.label q) (F.map q '' positiveWeights) :=
    ae_all_iff.mpr F.trace
  filter_upwards [ha] with x hx
  constructor
  · intro hk
    have hall : x ∈ ⋃ q, (F.patch q).face := by rw [F.cover]; exact mem_univ x
    obtain ⟨q, hq⟩ := mem_iUnion.mp hall
    have hs := ((hx q).mp hq).1
    have hl : F.label q = k := by
      by_contra hn
      exact disjoint_left.mp (C.core.sideDisjoint hn) hs hk
    obtain ⟨j, hj⟩ := E.surjective ⟨q, hl⟩
    have hp : (E j).val = q := congrArg Subtype.val hj
    refine mem_iUnion.mpr ⟨j, ?_⟩
    rw [hp]
    exact hq
  · intro hk
    obtain ⟨j, hj⟩ := mem_iUnion.mp hk
    have hs := ((hx (E j).val).mp hj).1
    rwa [(E j).property] at hs

/-- Every point in the actual compact piece lies on one of its numbered
closed simplices at the depth used to define the patches. -/
theorem closed_side_cover (F : ClosedFaces C P d) (k : Fin C.core.count)
    {m : ℕ} (E : Fin m ≃ SideFace F k) :
    (⋃ j, range (sideMap F k (E j))) = univ :=
  closed_cover_of_native_faces (D := C.core) (k := k)
    (fun j => sideMap F k (E j)) (fun j => F.patch (E j).val)
    (fun j => sideMap_trace F k (E j)) (by
      filter_upwards [side_patch_cover F k E] with x hx using hx.mp)

end Bolza.TorusTwoHoledCutCoherentCoverage
