/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitAffineSheets
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitAffineRoot

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSheets

open Set Topology
open BranchMarks (quotientMap)
open SphereMarking (Sphere lineHomeomorph)
open SlitComplement (uncut)
open SlitAffineDomain (domain infinity_on_edge)
open SlitAffineSheets (affineOver)
open GluedCurve (Affine Space inclusion inclusion_openEmbedding infinity point_cases)

private def spherical (z : ℂ) : Sphere := lineHomeomorph (z : OnePoint ℂ)

private theorem uncut_finite : uncut ⊆ range spherical := by
  intro x hx
  obtain ⟨q, rfl⟩ := lineHomeomorph.surjective x
  induction q using OnePoint.rec with
  | infty => exact (hx (mem_iUnion.mpr ⟨1, infinity_on_edge⟩)).elim
  | coe z => exact ⟨z, rfl⟩

private theorem spherical_embedding : IsEmbedding spherical :=
  lineHomeomorph.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding

private def baseChart : domain ≃ₜ uncut :=
  spherical_embedding.homeomorphOfSubsetRange uncut_finite

private theorem baseChart_val (z : domain) : (baseChart z).val = spherical z.val :=
  IsEmbedding.homeomorphOfSubsetRange_apply_coe spherical_embedding uncut_finite z

private theorem first_quotient (a : Affine) :
    quotientMap (inclusion false a) = spherical a.val.1 := by
  change lineHomeomorph (BranchProjection.branch (inclusion false a)) = _
  rw [BranchProjection.branch_first]
  rfl

private theorem over_finite :
    quotientMap ⁻¹' uncut ⊆ range (inclusion false) := by
  intro p hp
  rcases point_cases p with ha | rfl
  · exact ha
  · have hq : quotientMap infinity = lineHomeomorph OnePoint.infty := by
      change lineHomeomorph (BranchProjection.branch infinity) = _
      rw [BranchProjection.branch_infinity]
    have he : quotientMap infinity ∈ Matching.edge 1 := hq.symm ▸ infinity_on_edge
    exact (hp (mem_iUnion.mpr ⟨1, he⟩)).elim

private def curveChart : affineOver ≃ₜ (quotientMap ⁻¹' uncut : Set Space) := by
  have h : affineOver = inclusion false ⁻¹' (quotientMap ⁻¹' uncut) := by
    ext a
    change spherical a.val.1 ∈ uncut ↔ quotientMap (inclusion false a) ∈ uncut
    rw [first_quotient]
  exact (Homeomorph.setCongr h).trans
    ((inclusion_openEmbedding false).isEmbedding.homeomorphOfSubsetRange over_finite)

private theorem curveChart_val (a : affineOver) : (curveChart a).val = inclusion false a.val :=
  rfl

/-- The projection over the complement of the three closed slits is a
product with two sheets on the fixed curve. -/
theorem exists_sheet_trivialization :
    ∃ E : (quotientMap ⁻¹' uncut : Set Space) ≃ₜ (uncut × Bool),
      ∀ p, (E p).1.val = quotientMap p.val := by
  obtain ⟨r, hrc, hr⟩ := SlitAffineRoot.exists_square_root
  obtain ⟨F, hF⟩ := SlitAffineSheets.trivialization_of_square_root r hrc hr
  let E := curveChart.symm.trans (F.trans (baseChart.prodCongr (Homeomorph.refl Bool)))
  refine ⟨E, fun p => ?_⟩
  let a := curveChart.symm p
  have ha : inclusion false a.val = p.val :=
    (curveChart_val a).symm.trans (congrArg Subtype.val (curveChart.apply_symm_apply p))
  change (baseChart (F a).1).val = _
  exact (baseChart_val (F a).1).trans ((congrArg spherical (hF a)).trans
    ((first_quotient a.val).symm.trans (congrArg (fun p : Space => quotientMap p) ha)))

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSheets
