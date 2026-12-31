/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualCapMap
import Bolza.CutMeshPlanarNormalCappedPantsTransport
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsAssembly
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCoreTriangulation
import Bolza.PaperSkeleton.BersDraft.CutMeshTraceAssembly

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualClassification

open Set Model Geodesics Theta
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs CutTopologyCoreEuler
open CutMeshSideData CutMeshDualTree CutMeshEqualityPantsDisk CutMeshEqualityPantsZip
open CutMeshEqualityPantsActualSource CutMeshEqualityPantsActualRimFamily
open CutMeshEqualityPantsActualRimComparison CutMeshEqualityPantsActualCapMap CutMeshEqualityPantsAssembly
open CutMeshEqualityPantsCoreTriangulation CutMeshTraceAssembly HyperellipticQuotientG4Cut
open CutMeshPlanarNormalCapTargetCoordinates CutMeshPlanarNormalCappedPantsTransport
open CutMeshPlanarNormalCuffTrace CutMeshPlanarNormalPlaneInSphere CutMeshPlanarNormalRim
open CutMeshPlanarNormalSphereCapInversion

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}

/-- The finite plane chart preserves the labelled cap complement and
its cuff traces. Apply the checked compact pants transport in this chart. -/
private theorem interior_pants_of_complex_map (T : SideMeshData C k K)
    {removed : Finset (Fin T.e)} (D : DualTree T.mesh Finset.univ removed)
    (hd : MarkedDisk T.cells removed) (hb : C.boundaryCount k = 3)
    (cap : Fin 3 → Set ℂ) (F : TreeCut T.cells removed → OnePoint ℂ)
    (hF : Continuous F) (hdis : Pairwise (fun i j => Disjoint (cap i) (cap j)))
    (hcap : ∀ i, IsCompact (cap i) ∧ Convex ℝ (cap i) ∧ (interior (cap i)).Nonempty)
    (hfib : ∀ x y, F x = F y ↔ Quot.mk (forestIdentification T.cells removed) x =
      Quot.mk (forestIdentification T.cells removed) y)
    (hr : range F = (⋃ i, includeComplex '' interior (cap i))ᶜ)
    (hcuff : ∀ i, F '' cutCuff T removed i = includeComplex '' frontier (cap (finCongr hb i))) :
    Nonempty (C.interior k ≃ₜ interior pantsRegion) := by
  let E := capPlaneChart.onePointCongr
  let L := fun i => capPlaneChart '' cap i
  have himage (S : Set ℂ) : E '' (includeComplex '' S) = includePlane '' (capPlaneChart '' S) := by
    rw [image_image, image_image] <;> rfl
  have hL (i : Fin 3) : IsCompact (L i) ∧ Convex ℝ (L i) ∧ (interior (L i)).Nonempty := by
    obtain ⟨hc, hv, hn⟩ := hcap i
    refine ⟨hc.image capPlaneChart.continuous,
      hv.linear_image Complex.equivRealProdCLM.toContinuousLinearMap.toLinearMap, ?_⟩
    change (interior (capPlaneChart '' cap i)).Nonempty
    rw [← capPlaneChart.image_interior]
    exact hn.image capPlaneChart
  have hdL : Pairwise fun i j => Disjoint (L i) (L j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact disjoint_left.mp (hdis hij) hx (capPlaneChart.injective he ▸ hy)
  have hf (x y : TreeCut T.cells removed) : (E ∘ F) x = (E ∘ F) y ↔
      Quot.mk (forestIdentification T.cells removed) x = Quot.mk (forestIdentification T.cells removed) y :=
    E.injective.eq_iff.trans (hfib x y)
  have he (i : Fin 3) :
      E '' (includeComplex '' interior (cap i)) = includePlane '' interior (L i) :=
    (himage _).trans (congrArg (fun S => includePlane '' S) (capPlaneChart.image_interior (cap i)))
  have hR : range (E ∘ F) = (⋃ i, includePlane '' interior (L i))ᶜ := by
    rw [range_comp, hr, image_compl_eq E.bijective, image_iUnion]
    simp only [he]
  have hc (i : Fin (C.boundaryCount k)) :
      (E ∘ F) '' cutCuffSlots T removed i = includePlane '' frontier (L (finCongr hb i)) := by
    change (E ∘ F) '' cutCuff T removed i = _
    rw [image_comp, hcuff, himage, capPlaneChart.image_frontier]
  exact (actual_pants_of_capped_tree_cut T D hd (finCongr hb) (E ∘ F) (E.continuous.comp hF)
    hf L hdL hL hR hc).2

/-- The realized equality mesh has pants interior once its original
retained endpoints have been read in the common normalized rim. -/
theorem coreMeshPantsClassification_of_endpoint (hEndpoint : ActualMeshEndpointReadout) :
    CoreMeshPantsClassification := by
  classical
  intro X c A C k K T hχ hb
  obtain ⟨removed, D, _⟩ := exists_pants_forest T hχ hb
  obtain ⟨B⟩ := exists_actual_band_charts T D hχ hb
  obtain ⟨label, orders, capped, hfront, hcap, ⟨S⟩⟩ := exists_actual_three_cuff_source T D hχ hb B
  have hc (i : Fin (C.boundaryCount k)) : capped (label i) = true := (hcap _).mpr (mem_range_self i)
  obtain ⟨g, hg, hm, N, hCuff, hForest⟩ := exists_actual_normalized_rim_arcs D S label hfront hc
  let W : ActualRimFamily N label :=
    ⟨fun i => Classical.choice (hCuff i), fun i bit => Classical.choice (hForest i bit)⟩
  obtain ⟨cap, F, hF, hdis, hK, hf, hr, htrace⟩ :=
    exists_actual_complex_cap_map D hb W hg hcap (hEndpoint T hχ hb D B label hg hcap W)
  exact interior_pants_of_complex_map T D ⟨B.disk, B.rim⟩ hb cap F hF hdis hK hf hr htrace

/-- Use the checked actual triangulation and the equality case on both
sides, preserving the original ordered geodesics of the trace cut. -/
theorem traceCutStatement_of_endpoint (hEndpoint : ActualMeshEndpointReadout) : TraceCutStatement :=
  pantsDecomposition_of_geodesics_of_mesh_trace coreMeshTriangulationData
    (coreMeshPantsClassification_of_endpoint hEndpoint)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualClassification
