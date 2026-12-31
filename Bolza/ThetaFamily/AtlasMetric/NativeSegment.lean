/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartHyperbolicDistance
public import Mathlib.Topology.Path

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.AtlasMetric.NativeSegment

open scoped UpperHalfPlane unitInterval
open ThinPartFermi ThinPartHyperbolicDistance

private theorem affine_dist (a b s t : ℝ) :
    |(a + s * (b - a)) - (a + t * (b - a))| = |a - b| * |s - t| := by
  rw [show (a + s * (b - a)) - (a + t * (b - a)) = (b - a) * (s - t) by ring,
    abs_mul, abs_sub_comm b a]

private theorem fermi_dist (a : ℝ) (p q : Plane)
    (h : (p.1 = 0 ∧ q.1 = 0) ∨ p.2 = q.2) (s t : ℝ) :
    dist (fermiPath a p (q - p) s) (fermiPath a p (q - p) t) =
      dist (a +ᵥ lift 1 p) (a +ᵥ lift 1 q) * |s - t| := by
  rcases p with ⟨r, θ⟩
  rcases q with ⟨u, φ⟩
  simp only [fermiPath, (UpperHalfPlane.isometry_real_vadd a).dist_eq] at *
  rcases h with ⟨hr, hu⟩ | hθ
  · change r = 0 at hr
    change u = 0 at hu
    subst r
    subst u
    change dist (lift 1 (0 + s * (0 - 0), θ + s * (φ - θ)))
      (lift 1 (0 + t * (0 - 0), θ + t * (φ - θ))) = _
    simp only [sub_self, mul_zero, add_zero, vertical_dist, affine_dist]
  · change θ = φ at hθ
    subst φ
    change dist (lift 1 (r + s * (u - r), θ + s * (θ - θ)))
      (lift 1 (r + t * (u - r), θ + t * (θ - θ))) = _
    simp only [sub_self, mul_zero, add_zero, radial_dist, affine_dist]

/-- The Fermi segment with exact native distance on every subsegment. -/
theorem exists_segment (p q : ℍ) :
    ∃ g : Path p q, ∀ s t : unitInterval,
      dist (g s) (g t) = dist p q * |(s : ℝ) - t| := by
  obtain ⟨a, u, v, hu, hv, hl⟩ := exists_fermi_line p q
  have hcont : Continuous (fermiPath a u (v - u)) := (fermiPath_analytic _ _ _).continuous
  have h0 : fermiPath a u (v - u) 0 = p := by simpa only [fermiPath, zero_smul, add_zero] using hu
  have h1 : fermiPath a u (v - u) 1 = q := by simpa [fermiPath] using hv
  refine ⟨Path.ofLine hcont.continuousOn h0 h1, fun s t => ?_⟩
  change dist (fermiPath a u (v - u) s) (fermiPath a u (v - u) t) = _
  rw [fermi_dist a u v hl, hu, hv]

end Bolza.ThetaFamily.AtlasMetric.NativeSegment
