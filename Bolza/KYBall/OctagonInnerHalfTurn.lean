/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.R2EOctagonBelyiSide.SectorCell
import Bolza.R2EOctagonBelyiSide.BranchIsolation
import Bolza.R2EOctagonBelyiSide.ConeInvolution

/-! Freeness of the hyperelliptic lift on the inner part of the axial sector. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.OctagonInnerHalfTurn

open scoped UpperHalfPlane
open R2EOctagonBelyiSide.Action (r pOct octagonGroup triangleGroup octagon_le_triangle)
open R2EOctagonBelyiSide.Character (q)
open R2EOctagonBelyiSide.Points (center r_pow_center)
open R2EOctagonBelyiSide.CompactBisectors (modulusSq)
open R2EOctagonBelyiSide.TriangleSector (doubledSector)
open R2AOctagonGenerators.MatrixBase (u)

/-- A point strictly before the side radius in the doubled sector has
distinct octagon images under the central half-turn, away from its centre. -/
theorem central_translate_ne {z : ℍ} (hz : z ∈ doubledSector)
    (hcap : modulusSq z < u ^ 2) (hcenter : z ≠ center) :
    pOct (((r ^ 4 : triangleGroup) : ℍ ≃ᵢ ℍ) z) ≠ pOct z := by
  intro he
  obtain ⟨g, hg⟩ := (ThinPartEmbeddedCollar.ambientProjection_eq_iff octagonGroup _ _).mp he.symm
  let k : triangleGroup := ⟨((g⁻¹ : octagonGroup) : ℍ ≃ᵢ ℍ), octagon_le_triangle (g⁻¹).property⟩
  have hk : dist z center = dist z ((k : ℍ ≃ᵢ ℍ) center) := by
    calc
      dist z center = dist (((r ^ 4 : triangleGroup) : ℍ ≃ᵢ ℍ) z)
          (((r ^ 4 : triangleGroup) : ℍ ≃ᵢ ℍ) center) :=
        (((r ^ 4 : triangleGroup) : ℍ ≃ᵢ ℍ).dist_eq z center).symm
      _ = dist (((r ^ 4 : triangleGroup) : ℍ ≃ᵢ ℍ) z) center := by rw [r_pow_center 4]
      _ = dist z ((k : ℍ ≃ᵢ ℍ) center) := by
        rw [← hg]
        change dist ((g : ℍ ≃ᵢ ℍ) z) center = dist z ((g : ℍ ≃ᵢ ℍ).symm center)
        rw [← ((g : ℍ ≃ᵢ ℍ).dist_eq z ((g : ℍ ≃ᵢ ℍ).symm center)),
          IsometryEquiv.apply_symm_apply]
  have hfix := R2EOctagonBelyiSide.SectorCell.center_fixed_of_inner_tie hz hcap k hk
  have hg1 : (g⁻¹ : octagonGroup) = 1 :=
    R2EOctagonBelyiSide.OctagonTopology.octagon_free g⁻¹ center hfix
  have hg0 : g = 1 := inv_eq_one.mp hg1
  have hr4 : (r ^ 4 : triangleGroup) ≠ 1 := by
    intro h
    apply R2EOctagonBelyiSide.ConeInvolution.q_r_pow_ne_one (n := 4) (by norm_num) (by norm_num)
    rw [← map_pow, h, map_one]
  have hfixed : (((r ^ 4 : triangleGroup) : ℍ ≃ᵢ ℍ) z) = z := by
    simpa [hg0] using hg.symm
  exact hcenter (R2EOctagonBelyiSide.BranchIsolation.fixed_point_unique
    (r ^ 4) hr4 (r_pow_center 4) hfixed)

end Bolza.KYBall.OctagonInnerHalfTurn

#print axioms Bolza.KYBall.OctagonInnerHalfTurn.central_translate_ne
