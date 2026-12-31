/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.NativeOctahedralRowsRepresentation
import Mathlib.LinearAlgebra.Determinant

/-! The descended octahedral representation preserves the scalar product
and orientation in the literal stereographic `(Z,X,Y)` frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonProperRotation

open Set GeneratorTransport TauCeti
open scoped BigOperators
open SpectralTrace.NativeOctahedralRowsRepresentation (rho rotationLinear_sphereCoords)
open SpectralTrace.NativeOctahedralRowsCoordinates
open SpectralTrace.NativeOctahedralRowsGeneration (himages)
open SpectralTrace.BolzaTriangleGeometryIndex (reduceDeck)
open SpectralTrace.BolzaTriangleGeometryQuotient (deckQuotient)
open SpectralTrace.BolzaTriangleGeometryDeckAction (curveDeckAction)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeTraceCovariance (axes trialSign trialSign_sq)
open NativeQuarterCovariance (framePerm frameSign frameSign_sq)

local notation "V" => Fin 3 → ℝ
local notation "e" => Pi.basisFun ℝ (Fin 3)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

private theorem rho_apply (a : TriangleGroup 2 3 4) (z : OnePoint ℂ) :
    rho B a (sphereCoords z) = sphereCoords
      (SpectralTrace.NativeOctahedralRowsSphere.reducedSphereAction B a z) :=
  rotationLinear_sphereCoords B a z

private theorem generator_column (g : Generator) (d : deckQuotient)
    (hd : curveDeckAction B d = g.homeomorph) (i j : Fin 3) :
    rho B (reduceDeck d) (e j) i = trialSign g i * e j (axes g i) := by
  rw [← sphereCoords_positiveMark j, rho_apply]
  exact reduced_generator_rows B g d hd (positiveMark j) i

private theorem quarter_column (q : deckQuotient)
    (hq : curveDeckAction B q = GlobalQuarter.homeomorph) (i j : Fin 3) :
    rho B (reduceDeck q) (e j) i = frameSign i * e j (framePerm i) := by
  rw [← sphereCoords_positiveMark j, rho_apply]
  exact reduced_quarter_rows B q hq (positiveMark j) i

private theorem preserves_of_rows (L : Module.End ℝ V)
    (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (hcol : ∀ i j, L (e j) i = s i * e j (p i)) (v w : V) :
    dotProduct (L v) (L w) = dotProduct v w := by
  let R := SpectralTrace.NativeOctahedralRowsLinear.rowEquiv p s hs
  have hL : L = R.toLinearMap := by
    apply (Pi.basisFun ℝ (Fin 3)).ext
    intro j
    funext i
    exact hcol i j
  rw [hL]
  change (∑ i, (s i * v (p i)) * (s i * w (p i))) = ∑ i, v i * w i
  calc
    _ = ∑ i, v (p i) * w (p i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show (s i * v (p i)) * (s i * w (p i)) = s i ^ 2 * (v (p i) * w (p i)) by ring,
        hs, one_mul]
    _ = _ := Equiv.sum_comp p (fun i => v i * w i)

private theorem rotation_laws (a : TriangleGroup 2 3 4) :
    LinearMap.det (rho B a) = 1 ∧ ∀ v w : V,
      dotProduct (rho B a v) (rho B a w) = dotProduct v w := by
  obtain ⟨lift, q, hlift, hq, _⟩ := SpectralTrace.NativeDeckLift.exists_native_lifts B
  let s := reduceDeck '' insert q (range lift)
  have ht : a ∈ Subgroup.closure s := by
    rw [himages B lift q hlift hq]
    exact Subgroup.mem_top _
  refine Subgroup.closure_induction
    (p := fun b _ => LinearMap.det (rho B b) = 1 ∧ ∀ v w : V,
      dotProduct (rho B b v) (rho B b w) = dotProduct v w) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨d, hd, rfl⟩
    rcases mem_insert_iff.mp hd with hdq | ⟨g, hdg⟩
    · subst d
      have hcol := quarter_column B q hq
      refine ⟨?_, preserves_of_rows _ framePerm frameSign frameSign_sq hcol⟩
      rw [← LinearMap.det_toMatrix e, Matrix.det_fin_three]
      simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, hcol]
      norm_num [frameSign, framePerm, Pi.single_apply]
    · subst d
      have hcol := generator_column B g (lift g) (hlift g)
      refine ⟨?_, preserves_of_rows _ (axes g) (trialSign g) (trialSign_sq g) hcol⟩
      rw [← LinearMap.det_toMatrix e, Matrix.det_fin_three]
      simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, hcol]
      cases g <;> norm_num [trialSign, axes, SphereGeneratorAction.matrix,
        Octahedral.turnX, Octahedral.turnZ, Octahedral.cycle, Pi.single_apply]
  · simp
  · rintro a b _ _ ⟨ha, hpa⟩ ⟨hb, hpb⟩
    refine ⟨by rw [map_mul, map_mul, ha, hb, one_mul], fun v w => ?_⟩
    rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, hpa, hpb]
  · rintro b _ ⟨hb, hp⟩
    have hf : rho B b * rho B b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    refine ⟨?_, fun v w => ?_⟩
    · have h := congrArg (LinearMap.det : Module.End ℝ V → ℝ) hf
      simpa only [map_mul, map_one, hb, one_mul] using h
    · have hu (x : V) : rho B b (rho B b⁻¹ x) = x :=
        DFunLike.congr_fun hf x
      exact (hp (rho B b⁻¹ v) (rho B b⁻¹ w)).symm.trans
        (congrArg₂ dotProduct (hu v) (hu w))

theorem det_rho (a : TriangleGroup 2 3 4) : LinearMap.det (rho B a) = 1 :=
  (rotation_laws B a).1

theorem dot_rho (a : TriangleGroup 2 3 4) (v w : V) :
    dotProduct (rho B a v) (rho B a w) = dotProduct v w :=
  (rotation_laws B a).2 v w

/-- A proper rotation exchanging the positive Z and X axes negates
the Y axis. -/
theorem exchange_rows (a : TriangleGroup 2 3 4)
    (hZ : rho B a (e 0) = e 1) (hX : rho B a (e 1) = e 0) (v : V) :
    rho B a v = ![v 1, v 0, -v 2] := by
  have h2zero : rho B a (e 2) 0 = 0 := by
    have h := dot_rho B a (e 2) (e 1)
    rw [hX] at h
    simpa [dotProduct, Fin.sum_univ_three, Pi.single_apply] using h
  have h2one : rho B a (e 2) 1 = 0 := by
    have h := dot_rho B a (e 2) (e 0)
    rw [hZ] at h
    simpa [dotProduct, Fin.sum_univ_three, Pi.single_apply] using h
  have h2two : rho B a (e 2) 2 = -1 := by
    have h := det_rho B a
    rw [← LinearMap.det_toMatrix e, Matrix.det_fin_three] at h
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, hZ, hX] at h
    norm_num [Pi.single_apply, h2zero, h2one] at h
    simp only [Pi.basisFun_apply]
    linarith only [h]
  let L : Module.End ℝ V :=
    (SpectralTrace.NativeOctahedralRowsLinear.rowEquiv
      (Equiv.swap (0 : Fin 3) 1) ![1, 1, -1] (by
        intro i
        fin_cases i <;> norm_num)).toLinearMap
  have hL : rho B a = L := by
    apply (Pi.basisFun ℝ (Fin 3)).ext
    intro i
    fin_cases i
    · change rho B a (e 0) = L (e 0)
      rw [hZ]
      funext j
      change e 1 j = (![1, 1, -1] : V) j * e 0 (Equiv.swap 0 1 j)
      fin_cases j <;> norm_num [Pi.basisFun_apply, Pi.single_apply, Equiv.swap_apply_def]
    · change rho B a (e 1) = L (e 1)
      rw [hX]
      funext j
      change e 0 j = (![1, 1, -1] : V) j * e 1 (Equiv.swap 0 1 j)
      fin_cases j <;> norm_num [Pi.basisFun_apply, Pi.single_apply, Equiv.swap_apply_def]
    · funext j
      change rho B a (e 2) j = (![1, 1, -1] : V) j * e 2 (Equiv.swap 0 1 j)
      fin_cases j
      · simpa [Pi.basisFun_apply, Pi.single_apply, Equiv.swap_apply_def] using h2zero
      · simpa [Pi.basisFun_apply, Pi.single_apply, Equiv.swap_apply_def] using h2one
      · simpa [Pi.basisFun_apply, Pi.single_apply, Equiv.swap_apply_def] using h2two
  rw [hL]
  funext i
  change (![1, 1, -1] : V) i * v (Equiv.swap 0 1 i) = _
  fin_cases i <;> norm_num [Equiv.swap_apply_def]

end Bolza.KYBall.OctagonProperRotation

#print axioms Bolza.KYBall.OctagonProperRotation.det_rho
#print axioms Bolza.KYBall.OctagonProperRotation.dot_rho
#print axioms Bolza.KYBall.OctagonProperRotation.exchange_rows
