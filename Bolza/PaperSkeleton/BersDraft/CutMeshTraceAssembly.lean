/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.CutMeshSideAdapter
import Bolza.PaperSkeleton.BersDraft.CutTopologyCappedEulerCounts
import Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCollars
import Bolza.PaperSkeleton.BersDraft.CutTopologySideGaussBonnet
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4Cut

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshTraceAssembly

open Set Topology Model Geodesics Theta
open CutMeshSideData CutMeshSideAdapter HyperellipticQuotientG4Cut
open CutTopologyCuffCylinder CutTopologyCuffCollars CutTopologyCutCore CutTopologyCutPieces
open CutTopologyCWInputs CutTopologyCoreEuler CutTopologySideGaussBonnet CutTopologyCappedEulerCounts

private theorem pantsDecomposition_of_cutCore_trace {X : GenusTwo}
    (c : Fin 3 → SimpleGeodesic X.val)
    (hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path)))
    {A : CuffCollars c} (C : CutCore A) (htwo : C.count = 2)
    (hcharts : ∀ k, Nonempty (C.interior k ≃ₜ interior pantsRegion)) :
    ∃ D : PantsDecomposition X ⟨fun i => (c i).length, fun i => (c i).positive⟩,
      D.curves = c := by
  let label : Bool ≃ Fin C.count := finTwoEquiv.symm.trans (finCongr htwo.symm)
  have hu : (⋃ b, side C (label b)) = cuffComplement c :=
    (label.surjective.iUnion_comp (side C)).trans (side_union C)
  refine ⟨{
    curves := c
    lengths := fun _ => rfl
    disjoint := hd
    side := fun b => side C (label b)
    sides_disjoint := side_disjoint C (label.injective.ne Bool.false_ne_true)
    openSide := fun b => side_open C (label b)
    connectedSide := fun b => side_connected C (label b)
    complement := ?_
    pants := ?_ }, rfl⟩
  · change side C (label false) ∪ side C (label true) = cuffComplement c
    rw [← hu]
    ext y
    constructor
    · rintro (hy | hy)
      · exact mem_iUnion.mpr ⟨false, hy⟩
      · exact mem_iUnion.mpr ⟨true, hy⟩
    · intro hy
      obtain ⟨b, hb⟩ := mem_iUnion.mp hy
      cases b
      · exact Or.inl hb
      · exact Or.inr hb
  · intro b
    obtain ⟨e⟩ := side_homeomorph C (label b)
    obtain ⟨f⟩ := hcharts (label b)
    exact ⟨e.trans f⟩

/-- Use the same two mesh inputs for G4, retaining the given labelled
geodesics in the resulting decomposition. -/
theorem pantsDecomposition_of_geodesics_of_mesh_trace
    (triangles : CoreMeshTriangulationData) (pants : CoreMeshPantsClassification) :
    TraceCutStatement := by
  classical
  intro X c hd
  obtain ⟨A⟩ := exists_cuffCollars c hd
  obtain ⟨C, hC⟩ := triangles (X := X) A
  choose K hK using hC
  let T (k : Fin C.count) : SideMeshData C k (K k) := (hK k).some
  let χ (k : Fin C.count) : ℤ := eulerCount (K k).complex
  obtain ⟨htwo, hcounts⟩ := two_pants_counts_of_cappedEuler_le χ C.boundaryCount
    (eulerSum_of_sideTriangles X C K (fun k => toSideTriangleData (T k))) C.boundaryCount_sum
    (fun k => sideCappedEuler_le_two (T k))
    (fun k => euler_negative_of_sideTriangles (toSideTriangleData (T k)))
  exact pantsDecomposition_of_cutCore_trace c hd C htwo fun k =>
    pants C k (K k) (T k) (hcounts k).1 (hcounts k).2

end Bolza.PaperSkeleton.BersDraft.CutMeshTraceAssembly
