/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.HexagonRelabel
public import Bolza.ThetaFamily.DoubleCuffCoverage
import all Bolza.HyperbolicPants.CuffGeodesic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.HalfTransport

open HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing HyperbolicPants.CuffPath HyperbolicPants.CuffGeodesic
open ThetaFamily.DoubleCuffCoverage (half_surj_side)
open ThetaFamily.Symmetry.HexagonRelabel

/-- Use the reversed arclength parameter when the old initial foot becomes
the target terminal foot. -/
def halfParameter (backwards : Bool) (u : unitInterval) : unitInterval :=
  if backwards then unitInterval.symm u else u

theorem initial_vertexIndex (a : Fin 3) (backwards : Bool) (i : Fin 6) :
    vertexIndex a backwards (if backwards then i + 1 else i) = sideIndex a backwards i := by
  cases backwards
  · rfl
  · change cuffIndex a + 1 - (i + 1) = cuffIndex a - i
    abel

/-- Side transport and the marked initial foot determine the
constant-speed parametrization throughout a half-cuff. -/
theorem map_half {H K : RightAngledHexagon} (i j : Fin 3) (backwards : Bool)
    (e : Piece H ≃ᵢ Piece K) (hl : H.length (cuffIndex i) = K.length (cuffIndex j))
    (hs : ∀ p : Piece H, p.val ∈ H.side (cuffIndex i) → (e p).val ∈ K.side (cuffIndex j))
    (h₀ : e (start H i) = if backwards then finish K j else start K j) (u : unitInterval) :
    e (half H i u) = half K j (halfParameter backwards u) := by
  obtain ⟨w, hw⟩ := half_surj_side K j (e (half H i u)) (hs _ (half_mem_side H i u))
  have hd := e.dist_eq (half H i u) (start H i)
  rw [← hw, h₀, half_dist_start, hl] at hd
  have hlen := (K.length_pos (cuffIndex j)).ne'
  suffices he : w = halfParameter backwards u by rw [← hw, he]
  apply Subtype.ext
  cases backwards
  · change dist (half K j w) (start K j) = _ at hd
    rw [half_dist_start] at hd
    exact mul_left_cancel₀ hlen hd
  · change dist (half K j w) (finish K j) = _ at hd
    rw [half_dist_finish] at hd
    have he := mul_left_cancel₀ hlen hd
    change (w : ℝ) = (unitInterval.symm u : ℝ)
    rw [unitInterval.coe_symm_eq]
    linarith only [he]

end Bolza.ThetaFamily.Symmetry.HalfTransport
