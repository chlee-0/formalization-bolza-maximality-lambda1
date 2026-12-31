/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaEllipticUnfoldCentralizer
import Bolza.SpectralTrace.SigmaEllipticUnfoldTiles
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! Unfold a class mass by summing the centralizer cosets. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaEllipticUnfoldMass

open MeasureTheory
open scoped UpperHalfPlane BigOperators Pointwise
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open OrientedTriangleDomainAction (oriented_isFundamentalDomain)
open SigmaCapClasses (classMass)
open SigmaCapClassesElliptic (coneRotation coneOrder)
open SigmaCapClassesProfile (k₂)
open SigmaEllipticUnfoldCentralizer (centralizer_card)
open SigmaEllipticUnfoldFibers SigmaEllipticUnfoldTiles
open ThinPartAmbientCharts (action)

local instance orientedAction : MulAction orientedGroup ℍ := action orientedGroup
local notation "F" => orientedFundamentalPolygon

private theorem integral_eq_tile_sum (r : orientedGroup)
    [Fintype (Subgroup.centralizer ({r} : Set orientedGroup))] :
    (∫ z : ℍ, displacement r z) =
      ∑ p : shortClass r × Subgroup.centralizer ({r} : Set orientedGroup),
        ∫ z in F, displacement p.1.val z := by
  let T := shortClass r × Subgroup.centralizer ({r} : Set orientedGroup)
  let cell : T → Set ℍ := fun p => tileIndex r p • F
  have hd : Pairwise (fun p q : T => AEDisjoint volume (cell p) (cell q)) :=
    fun _ _ hpq => oriented_isFundamentalDomain.aedisjoint ((tileIndex r).injective.ne hpq)
  calc
    _ = ∫ z in ⋃ p : T, cell p, displacement r z :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero (ae_eq_zero_outside_tiles r)).symm
    _ = ∑' p : T, ∫ z in cell p, displacement r z :=
      integral_iUnion_ae (fun p => (measurableSet_translate (tileIndex r p)).nullMeasurableSet)
        hd (integrable_of_finite_centralizer r).integrableOn
    _ = _ := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro p _
      simp only [cell, integral_translate, tileIndex_conjugates]

private theorem classMass_eq_sum_shortClass (r : orientedGroup) :
    classMass (ConjClasses.mk r) = ∑ γ : shortClass r, ∫ z in F, displacement γ.val z := by
  unfold classMass displacement
  apply Finset.sum_subtype
  intro γ
  let d : DecidablePred (fun g : orientedGroup => ConjClasses.mk g = ConjClasses.mk r) :=
    fun g => SigmaCapClasses.conjClassDecidable (ConjClasses.mk g) (ConjClasses.mk r)
  exact (@Finset.mem_filter _ _ d _ γ).trans mem_shortClass.symm

private theorem integral_eq_card_mul_classMass (r : orientedGroup)
    [Fintype (Subgroup.centralizer ({r} : Set orientedGroup))] :
    (∫ z : ℍ, displacement r z) =
      (Fintype.card (Subgroup.centralizer ({r} : Set orientedGroup)) : ℂ) *
        classMass (ConjClasses.mk r) := by
  classical
  rw [integral_eq_tile_sum, Fintype.sum_prod_type, classMass_eq_sum_shortClass]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]

/-- The orbital profile of every nonidentity cone rotation power is integrable on the plane. -/
theorem orbital_integrable (i : Fin 3) (n : ℕ) (hn : 1 ≤ n) (hn' : n < coneOrder i) :
    letI := action orientedGroup
    Integrable (fun z : ℍ => k₂ (dist z ((coneRotation i ^ n) • z))) := by
  change Integrable (displacement (coneRotation i ^ n))
  letI : Finite (Subgroup.centralizer ({coneRotation i ^ n} : Set orientedGroup)) :=
    Nat.finite_of_card_ne_zero (by rw [centralizer_card i n hn hn']; omega)
  exact integrable_of_finite_centralizer (coneRotation i ^ n)

/-- The class contribution is the plane orbital integral divided by the full stabilizer order. -/
theorem classMass_rotation (i : Fin 3) (n : ℕ) (hn : 1 ≤ n) (hn' : n < coneOrder i) :
    letI := action orientedGroup
    classMass (ConjClasses.mk (coneRotation i ^ n)) =
      ((coneOrder i : ℂ))⁻¹ * ∫ z : ℍ, k₂ (dist z ((coneRotation i ^ n) • z)) := by
  let r := coneRotation i ^ n
  change classMass (ConjClasses.mk r) = (coneOrder i : ℂ)⁻¹ * ∫ z : ℍ, displacement r z
  have hc : Nat.card (Subgroup.centralizer ({r} : Set orientedGroup)) = coneOrder i :=
    centralizer_card i n hn hn'
  letI : Finite (Subgroup.centralizer ({r} : Set orientedGroup)) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; omega)
  letI := Fintype.ofFinite (Subgroup.centralizer ({r} : Set orientedGroup))
  have h := integral_eq_card_mul_classMass r
  rw [← Nat.card_eq_fintype_card, hc] at h
  have hpos : 0 < coneOrder i := by omega
  have hne : (coneOrder i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  exact (eq_inv_mul_iff_mul_eq₀ hne).mpr h.symm

end Bolza.SpectralTrace.SigmaEllipticUnfoldMass
