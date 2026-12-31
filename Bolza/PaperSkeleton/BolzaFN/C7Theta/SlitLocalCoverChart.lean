/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalDoubleChart
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalCoverChart

open Set Topology
open GluedCurve (Affine Space inclusion inclusion_openEmbedding infinity point_cases)
open SphereMarking (lineHomeomorph)
open BranchMarks (quotientMap)
open SlitSphericalCaps (cap caps_disjoint edge_subset_interior_cap)
open SlitLocalDoubleChart (affineCap quadraticDisk doubleChart doubleChart_val)
open SlitLocalRadicand (offset offset_pos localX)
open SlitLocalCapChart (disk)
open SlitQuadraticCover (punctured quadratic point)

def capPreimage (d : ℝ) : Set Space := quotientMap ⁻¹' cap d 0

private theorem quotient_first (p : Affine) :
    quotientMap (inclusion false p) = lineHomeomorph (p.val.1 : OnePoint ℂ) := by
  change lineHomeomorph (BranchProjection.branch (inclusion false p)) = _
  rw [BranchProjection.branch_first]
  rfl

private theorem capPreimage_finite {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) :
    capPreimage d ⊆ range (inclusion false) := by
  intro p hp
  rcases point_cases p with h | rfl
  · exact h
  · have he : quotientMap infinity = lineHomeomorph (OnePoint.infty : OnePoint ℂ) := by
      change lineHomeomorph (BranchProjection.branch infinity) = _
      rw [BranchProjection.branch_infinity]
    have hc : quotientMap infinity ∈ cap d 1 :=
      (congrArg (fun p : SphereMarking.Sphere => p ∈ cap d 1) he).mpr
        (interior_subset (edge_subset_interior_cap h₁ 1 SlitAffineDomain.infinity_on_edge))
    exact False.elim (disjoint_left.mp (caps_disjoint hd (by norm_num : (0 : Fin 3) ≠ 1)) hp hc)

private theorem affineCap_eq (d : ℝ) : affineCap d = inclusion false ⁻¹' capPreimage d := by
  ext p
  change lineHomeomorph (p.val.1 : OnePoint ℂ) ∈ cap d 0 ↔
    quotientMap (inclusion false p) ∈ cap d 0
  rw [quotient_first]

def overCapChart {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) :
    quadraticDisk d ≃ₜ capPreimage d :=
  (doubleChart hd h₁).trans
    ((Homeomorph.setCongr (affineCap_eq d)).trans
      ((inclusion_openEmbedding false).isEmbedding.homeomorphOfSubsetRange (capPreimage_finite hd h₁)))

theorem overCapChart_quotient {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (p : quadraticDisk d) :
    quotientMap (overCapChart hd h₁ p).val = lineHomeomorph (localX p.val.1 : OnePoint ℂ) := by
  let a : Affine := (doubleChart hd h₁ p).val
  have hx : a.val.1 = localX p.val.1 := congrArg Prod.fst (doubleChart_val hd h₁ p)
  change quotientMap (inclusion false a) = _
  exact (quotient_first a).trans (congrArg (fun z : ℂ => lineHomeomorph (z : OnePoint ℂ)) hx)

/-- Parameters over the cap before selection of the sheet. -/
def parameterDisk (d : ℝ) : Set punctured := {w | (point (offset : ℂ) w.val).1 ∈ disk d}

private def quadraticChart (d : ℝ) : parameterDisk d ≃ₜ quadraticDisk d := by
  let H := SlitQuadraticCover.homeomorph (offset : ℂ) (Complex.ofReal_ne_zero.mpr offset_pos.ne')
  let val : quadratic (offset : ℂ) → ℂ × ℂ := Subtype.val
  have hr : quadraticDisk d ⊆ range val := fun p hp => ⟨⟨p, hp.2⟩, rfl⟩
  have hset : H '' parameterDisk d = val ⁻¹' quadraticDisk d := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, (H w).property⟩
    · intro hp
      have he : H (H.symm p) = p := H.apply_symm_apply p
      have hq : p.val.1 ∈ disk d := (show p.val ∈ quadraticDisk d from hp).1
      exact ⟨H.symm p, (congrArg (fun z : quadratic (offset : ℂ) => z.val.1 ∈ disk d) he).mpr hq, he⟩
  have hval : IsEmbedding val := IsEmbedding.subtypeVal
  exact (H.image _).trans ((Homeomorph.setCongr hset).trans (hval.homeomorphOfSubsetRange hr))

private theorem quadraticChart_val (d : ℝ) (w : parameterDisk d) :
    (quadraticChart d w).val = point (offset : ℂ) w.val.val := rfl

/-- Joukowski parameters for the actual fixed cover over the first cap. -/
def parameterChart {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) : parameterDisk d ≃ₜ capPreimage d :=
  (quadraticChart d).trans (overCapChart hd h₁)

theorem parameterChart_quotient {d : ℝ} (hd : 3 / 4 ≤ d) (h₁ : d < 1) (w : parameterDisk d) :
    quotientMap (parameterChart hd h₁ w).val =
      lineHomeomorph (localX (point (offset : ℂ) w.val.val).1 : OnePoint ℂ) := by
  let p := quadraticChart d w
  have hx : p.val.1 = (point (offset : ℂ) w.val.val).1 :=
    congrArg Prod.fst (quadraticChart_val d w)
  change quotientMap (overCapChart hd h₁ p).val = _
  exact (overCapChart_quotient hd h₁ p).trans
    (congrArg (fun z : ℂ => lineHomeomorph (localX z : OnePoint ℂ)) hx)

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalCoverChart
