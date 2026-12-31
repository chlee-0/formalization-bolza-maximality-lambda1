/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisSymmetry
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientPeriodicLine
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisCuff

open Set
open scoped UpperHalfPlane
open Reference (surface)
open Geodesics (SimpleGeodesic)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open R2EOctagonBelyiSide.Action (octagonGroup)
open ThinPartEmbeddedCollar (ambientProjection_eq_iff)
open SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open WPNativeBolzaEvaluation (systole systole_pos)
open BersDraft.HyperellipticQuotientPeriodicLine (simpleGeodesic_of_periodic_line)
open Octagon (project comparison align projection_align)
open AxisGeometry (axisLine axis_isometry)
open AxisSymmetry (axisPath axisPath_period)

private theorem project_line_inj (g : orientedGroup) :
    InjOn (fun t : unitInterval => project ((g : ℍ ≃ᵢ ℍ) (axisLine (systole * (t : ℝ)))))
      {t | (t : ℝ) < 1} := by
  intro s hs t ht he
  change (s : ℝ) < 1 at hs
  change (t : ℝ) < 1 at ht
  let z := (g : ℍ ≃ᵢ ℍ) (axisLine (systole * (s : ℝ)))
  let w := (g : ℍ ≃ᵢ ℍ) (axisLine (systole * (t : ℝ)))
  obtain ⟨k, hk⟩ := (ambientProjection_eq_iff octagonGroup z w).mp
    (comparison.homeomorph.injective he)
  have hdist : dist z w = systole * |(s : ℝ) - t| := by
    change dist ((g : ℍ ≃ᵢ ℍ) _) ((g : ℍ ≃ᵢ ℍ) _) = _
    rw [(g : ℍ ≃ᵢ ℍ).dist_eq, axis_isometry.dist_eq, Real.dist_eq, ← mul_sub,
      abs_mul, abs_of_pos systole_pos]
  have hshort : dist z w < systole := by
    rw [hdist]
    calc
      systole * |(s : ℝ) - t| < systole * 1 :=
        mul_lt_mul_of_pos_left (abs_lt.mpr
          ⟨by linarith [s.property.1], by linarith [t.property.1]⟩) systole_pos
      _ = systole := mul_one _
  have hk₁ : k = 1 := by
    by_contra hne
    have hgap : systole ≤ dist z ((k : ℍ ≃ᵢ ℍ) z) :=
      BolzaQuaternionOrder.bolza_displacement k hne z
    rw [hk] at hgap
    exact (not_lt_of_ge hgap) hshort
  have he₀ : z = w := by
    rw [hk₁] at hk
    exact hk
  apply Subtype.ext
  exact (mul_left_cancel₀ systole_pos.ne')
    (axis_isometry.injective ((g : ℍ ≃ᵢ ℍ).injective he₀))

theorem axisPath_injOn (g : orientedGroup) : InjOn (axisPath g) (Ico 0 systole) := by
  intro s hs t ht h
  let u : unitInterval :=
    ⟨s / systole, div_nonneg hs.1 systole_pos.le, (div_le_one systole_pos).mpr hs.2.le⟩
  let v : unitInterval :=
    ⟨t / systole, div_nonneg ht.1 systole_pos.le, (div_le_one systole_pos).mpr ht.2.le⟩
  have hu : (u : ℝ) < 1 := (div_lt_one systole_pos).mpr hs.2
  have hv : (v : ℝ) < 1 := (div_lt_one systole_pos).mpr ht.2
  have hs' : systole * (u : ℝ) = s := mul_div_cancel₀ s systole_pos.ne'
  have ht' : systole * (v : ℝ) = t := mul_div_cancel₀ t systole_pos.ne'
  have hproj : axisPath g (systole * (u : ℝ)) = axisPath g (systole * (v : ℝ)) :=
    (congrArg (axisPath g) hs').trans (h.trans (congrArg (axisPath g) ht'.symm))
  have huv : u = v := project_line_inj g hu hv hproj
  exact hs'.symm.trans ((congrArg (fun x : unitInterval => systole * (x : ℝ)) huv).trans ht')

/-- The diameter through a side midpoint and its triangle-group translates
give length-h geodesics on the supplied fixed witness. -/
theorem exists_axis_cuff (g : orientedGroup) :
    ∃ c : SimpleGeodesic (surface bolzaWitness), c.length = systole ∧
      range c.path =
        range (fun t : unitInterval => project ((g : ℍ ≃ᵢ ℍ) (axisLine (systole * (t : ℝ))))) := by
  let G (t : ℝ) := align ((g : ℍ ≃ᵢ ℍ) (axisLine t))
  have hG : Isometry G := align.isometry.comp ((g : ℍ ≃ᵢ ℍ).isometry.comp axis_isometry)
  have hproj (t : ℝ) :
      (surface bolzaWitness).projection (G t) = project ((g : ℍ ≃ᵢ ℍ) (axisLine t)) :=
    projection_align _
  have hper : Function.Periodic (fun t : ℝ => (surface bolzaWitness).projection (G (systole * t))) 1 := by
    intro t
    simpa only [hproj, mul_add, mul_one, axisPath] using axisPath_period g (systole * t)
  simpa only [hproj] using
    simpleGeodesic_of_periodic_line (surface bolzaWitness) G hG systole systole_pos hper
      (by simpa only [hproj] using project_line_inj g)

end Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisCuff
