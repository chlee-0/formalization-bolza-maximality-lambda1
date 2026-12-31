/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletLines
public import Bolza.PaperSkeleton.MetricPants.NativeSeamChambers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletChambers

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyDirichletCuffs CutTopologyDirichletLines
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open ThinPartNativeDirichlet ThinPartNativeHalfspaces
open MetricPants.NativeSeamChambers
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

abbrev CellWall (A : CuffAxes c) (x : ℍ) := meetingCuffs A (cell X.group x)

abbrev wall {A : CuffAxes c} {x : ℍ} (p : CellWall A x) : GeodesicLine := meetingLine p

def cellWithoutCuffs (c : Fin 3 → SimpleGeodesic X) (x : ℍ) : Set ℍ :=
  cell X.group x \ (X.projection ⁻¹' ⋃ i, range (c i).path)

theorem cellWithoutCuffs_eq (A : CuffAxes c) (x : ℍ) :
    cellWithoutCuffs c x = removedLines (cell X.group x) (wall (A := A) (x := x)) := by
  have he := intersect_cuff_preimage A (cell X.group x)
  have hs : cellWithoutCuffs c x = cell X.group x \ ⋃ p : CellWall A x, p.val.2 := by
    ext z
    constructor
    · rintro ⟨hz, hn⟩
      refine ⟨hz, fun hu => ?_⟩
      have h : z ∈ cell X.group x ∩ ⋃ p : CellWall A x, p.val.2 := ⟨hz, hu⟩
      exact hn (he.symm ▸ h).2
    · rintro ⟨hz, hn⟩
      refine ⟨hz, fun hu => ?_⟩
      have h : z ∈ cell X.group x ∩ (X.projection ⁻¹' ⋃ i, range (c i).path) := ⟨hz, hu⟩
      exact hn (he ▸ h).2
  rw [hs]
  apply removedSegments_eq_removedLines
  intro p
  rw [meetingLine_carrier]

/-- Components of the cut cell are the strict half-space intersections. -/
theorem cutCell_component_eq (A : CuffAxes c) (x : ℍ) {z : ℍ} (hz : z ∈ cellWithoutCuffs c x) :
    connectedComponentIn (cellWithoutCuffs c x) z =
      sameSides (cell X.group x) (wall (A := A) (x := x)) z := by
  have hside : cellWithoutCuffs c x = removedLines (cell X.group x)
      (wall (A := A) (x := x)) := cellWithoutCuffs_eq A x
  rw [hside] at hz ⊢
  apply component_eq_sameSides _ _ ?_ hz
  intro u v hu hv t
  exact cell_interpolation X.group x u v hu hv t.val t.property.1 t.property.2

private def signedScore (b : Bool) (L : GeodesicLine) (p : Plane) : ℝ :=
  if b then affineScore L p else -affineScore L p

private theorem signedScore_continuous (b : Bool) (L : GeodesicLine) :
    Continuous (signedScore b L) := by
  have h : Continuous (affineScore L) :=
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).sub continuous_const
  cases b
  · exact h.neg
  · exact h

private theorem signedScore_affine (b : Bool) (L : GeodesicLine) (p q : Plane) (t : ℝ) :
    signedScore b L ((1 - t) • p + t • q) =
      (1 - t) * signedScore b L p + t * signedScore b L q := by
  cases b
  · change -affineScore L ((1 - t) • p + t • q) =
      (1 - t) * (-affineScore L p) + t * (-affineScore L q)
    rw [score_affine_two]
    ring
  · exact score_affine_two L p q t

/-- The weak half-space cells used for the closed refinement. -/
@[no_expose] def closedCellPart (A : CuffAxes c) (x : ℍ) (b : CellWall A x → Bool) : Set Plane :=
  (coordinates '' cell X.group x) ∩ {p | ∀ i, 0 ≤ signedScore (b i) (wall i) p}

theorem closedCellPart_compact (A : CuffAxes c) (x : ℍ) (b : CellWall A x → Bool) :
    IsCompact (closedCellPart A x b) := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  have hc : IsClosed {p : Plane | ∀ i, 0 ≤ signedScore (b i) (wall i) p} := by
    rw [show {p : Plane | ∀ i, 0 ≤ signedScore (b i) (wall i) p} =
      ⋂ i : CellWall A x, {p | 0 ≤ signedScore (b i) (wall i) p} by ext p; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (signedScore_continuous _ _)
  exact ((cell_compact X.group x).image coordinates_continuous).inter_right hc

theorem closedCellPart_convex (A : CuffAxes c) (x : ℍ) (b : CellWall A x → Bool) :
    Convex ℝ (closedCellPart A x b) := by
  rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a t ha ht hat
  refine ⟨cell_image_convex X.group x hp hq ha ht hat, fun i => ?_⟩
  have he : a = 1 - t := by linarith
  rw [he, signedScore_affine, ← he]
  exact add_nonneg (mul_nonneg ha (hp' i)) (mul_nonneg ht (hq' i))

theorem closedCellPart_cover (A : CuffAxes c) (x : ℍ) :
    (⋃ b : CellWall A x → Bool, closedCellPart A x b) = coordinates '' cell X.group x := by
  classical
  apply Set.Subset.antisymm
  · exact iUnion_subset fun _ => inter_subset_left
  · intro p hp
    let b (i : CellWall A x) := if 0 ≤ affineScore (wall i) p then true else false
    refine mem_iUnion.mpr ⟨b, hp, fun i => ?_⟩
    by_cases h : 0 ≤ affineScore (wall i) p
    · simpa [b, signedScore, h] using h
    · simpa [b, signedScore, h] using neg_nonneg.mpr (le_of_not_ge h)

theorem closedCellPart_finite (A : CuffAxes c) (x : ℍ) :
    (range (closedCellPart A x)).Finite := by
  letI wallsFinite : Finite (CellWall A x) := (dirichlet_meetingCuffs_finite A x).to_subtype
  exact finite_range _

end Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletChambers
