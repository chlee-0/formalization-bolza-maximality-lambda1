/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CutCollarLift
public import Bolza.ThinPartFermiQuotient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.CutCollarPeriod

open Set Topology Model Theta ClosedGeodesicsLoops
open MetricPants.ActualCollars MetricPants.CutArcLift MetricPants.CutPieceCover
open MetricPants.BoundaryOrbits MetricPants.LiftedSides MetricPants.FermiStrips MetricPants.CutCollarLift
open Straightening.Carriers Straightening.Simplicity ThinPartFermiQuotient
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}

theorem projected_fermi_period (i : Fin 3) {p p' : Plane}
    (hp : |p.1| < A.width) (hp' : |p'.1| < A.width)
    (he : X.val.projection (chart (A.axis i) p) = X.val.projection (chart (A.axis i) p')) :
    ∃ n : ℤ, p' = (p.1, p.2 + (n : ℝ)) := by
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X.val _ _).mp he
  let e : ℍ ≃ᵢ ℍ := k
  let x := e (chart (A.axis i) (0, p.2))
  let y := chart (A.axis i) (0, p'.2)
  have haxis : carrier (k * A.deck.element i * k⁻¹) = carrier (1 * A.deck.element i * 1⁻¹) := by
    by_contra hn
    have hx : x ∈ carrier (k * A.deck.element i * k⁻¹) := by
      rw [carrier_conj]
      exact mem_image_of_mem e ((chart_carrier _ _).mpr rfl)
    have hy : y ∈ carrier (1 * A.deck.element i * 1⁻¹) := by
      simpa only [one_mul, inv_one, mul_one] using (chart_carrier (A.axis i) (0, p'.2)).mpr rfl
    have hd₀ : dist x (chart (A.axis i) p') = |p.1| := by
      rw [← hk, dist_comm]
      change dist (e (chart (A.axis i) p)) (e (chart (A.axis i) (0, p.2))) = _
      rw [e.dist_eq]
      exact radial_distance _ _ _
    have hd₁ : dist (chart (A.axis i) p') y = |p'.1| := radial_distance _ _ _
    have hs := A.separated i i k 1 hn x hx y hy
    linarith only [hp, hp', hd₀, hd₁, hs, dist_triangle x (chart (A.axis i) p') y]
  rw [carrier_conj] at haxis
  simp only [one_mul, inv_one, mul_one] at haxis
  obtain ⟨n, rfl⟩ := (A.deck.primitive i).2 k haxis
  refine ⟨n, (chart (A.axis i)).injective ?_⟩
  rw [chart_add_int]
  exact hk.symm

theorem rawPoint_moved (T : InwardLift hz q) (n : ℤ) (r t : ℝ) :
    ((T.motion * A.deck.element q.val.1 ^ n * T.motion⁻¹ : X.val.group) : ℍ ≃ᵢ ℍ)
      (rawPoint T r t) = rawPoint T r (t + (n : ℝ)) := by
  let k := T.motion
  let a := A.deck.element q.val.1
  let v := chart (A.axis q.val.1) (signedRadius q.val.2 r, t)
  change (((k * a ^ n * k⁻¹) * k : X.val.group) : ℍ ≃ᵢ ℍ) v = _
  rw [mul_assoc (k * a ^ n), inv_mul_cancel, mul_one]
  change (k : ℍ ≃ᵢ ℍ) (((a ^ n : X.val.group) : ℍ ≃ᵢ ℍ) v) =
    (k : ℍ ≃ᵢ ℍ) (chart (A.axis q.val.1) (signedRadius q.val.2 r, t + (n : ℝ)))
  exact congrArg (k : ℍ ≃ᵢ ℍ) (chart_add_int _ _ _ n).symm

theorem cuff_period_stabilizes (T : InwardLift hz q) (n : ℤ) :
    T.motion * A.deck.element q.val.1 ^ n * T.motion⁻¹ ∈ stabilizer X.val (piece X.val (D.side b) z) := by
  have hpos : 0 < A.width / 2 := half_pos A.positive
  have hlt : A.width / 2 < A.width := half_lt_self A.positive
  exact fiber_motion_mem _ (rawPoint_mem_piece T hpos hlt 0)
    (rawPoint_mem_piece T hpos hlt (0 + (n : ℝ))) (rawPoint_moved T n _ _)

end Bolza.PaperSkeleton.MetricPants.CutCollarPeriod
