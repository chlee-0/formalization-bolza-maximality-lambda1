/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshMarkedLine
public import Bolza.PaperSkeleton.Model
public import Bolza.ThinPartCellSegments
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshOverlapBaseMatch

open Set Model CutMeshTriangleBoundary CutMeshMarkedLine
open ThinPartNativeHalfspaces ThinPartBisectorMeasure ThinPartCellSegments
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

/-- A nonidentity closed overlap has one nonconstant affine bisector
equation. Consequently two meeting marked intervals there have the same
endpoint pair. -/
theorem endpoints_eq_of_common_overlap (X : Surface) (x : ℍ) (g : X.group) (hg : g ≠ 1)
    {W : Set ℍ} {p q r s w : ℍ}
    (hp : p ∈ W ∩ cellOverlap X.group x g) (hq : q ∈ W ∩ cellOverlap X.group x g)
    (hr : r ∈ W ∩ cellOverlap X.group x g) (hs : s ∈ W ∩ cellOverlap X.group x g)
    (hpq : p ≠ q) (hrs : r ≠ s)
    (hd₁ : Disjoint W (openSpoke p q)) (hd₂ : Disjoint W (openSpoke r s))
    (hw₁ : w ∈ openSpoke p q) (hw₂ : w ∈ openSpoke r s) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  let y := (g : ℍ ≃ᵢ ℍ) x
  let a := 2 * (y.im * x.re - x.im * y.re)
  let b := x.im - y.im
  let d := x.im * (y.re^2 + y.im^2) - y.im * (x.re^2 + x.im^2)
  have he (t : Plane) : a * t.1 + b * t.2 + d = -cut x y t := by
    unfold a b d cut
    ring
  have hzero (z : ℍ) (hz : z ∈ cellOverlap X.group x g) :
      a * (coordinates z).1 + b * (coordinates z).2 + d = 0 := by
    rw [cellOverlap_eq] at hz
    rw [he, (distance_eq_iff_cut z x y).mp hz.2, neg_zero]
  have hx : a * (coordinates x).1 + b * (coordinates x).2 + d ≠ 0 := by
    rw [he]
    intro h
    have hdist := (distance_eq_iff_cut x x y).mpr (neg_eq_zero.mp h)
    rw [dist_self] at hdist
    exact orbit_anchor_ne X.group X.disjoint x g hg (dist_eq_zero.mp hdist.symm).symm
  have hn : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    have hp₀ := hzero p hp.2
    simp only [h.1, h.2, zero_mul, zero_add] at hp₀ hx
    exact hx hp₀
  exact endpoints_eq_of_common_affine_line hn hp.1 hq.1 hr.1 hs.1 hpq hrs
    (hzero p hp.2) (hzero q hq.2) (hzero r hr.2) (hzero s hs.2) hd₁ hd₂ hw₁ hw₂

end Bolza.PaperSkeleton.BersDraft.CutMeshOverlapBaseMatch
