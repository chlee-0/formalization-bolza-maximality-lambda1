/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeOctahedralRowsCoordinates
public import Bolza.SpectralTrace.NativeOctahedralRowsGeneration
public import Bolza.SpectralTrace.NativeOctahedralRowsLinear
public import Bolza.SpectralTrace.NativeDeckLift
public import Mathlib.RepresentationTheory.Basic

/-! The actual reduced action is linear in stereographic sphere coordinates.
Its linear extension from the three positive vertices gives the rotation
representation on the standard frame. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeOctahedralRowsRepresentation

open Topology TauCeti GeneratorTransport
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryQuotient (deckQuotient)
open BolzaTriangleGeometryIndex (reduceDeck)
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open NativeOctahedralRowsSphere NativeOctahedralRowsCoordinates NativeOctahedralRowsLinear
open NativeTraceCovariance (axes trialSign trialSign_sq)
open NativeQuarterCovariance (framePerm frameSign frameSign_sq)

local notation "V" => (Fin 3 → ℝ)
local notation "e" => Pi.basisFun ℝ (Fin 3)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

theorem sphereCoords_inv (a : TriangleGroup 2 3 4) (L : V ≃ₗ[ℝ] V)
    (h : ∀ z, L (sphereCoords z) = sphereCoords (reducedSphereAction B a z)) (z : OnePoint ℂ) :
    L.symm (sphereCoords z) = sphereCoords (reducedSphereAction B a⁻¹ z) := by
  have hz := h (reducedSphereAction B a⁻¹ z)
  rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one, Homeomorph.one_apply] at hz
  exact L.injective ((L.apply_symm_apply _).trans hz.symm)

set_option profiler true in
theorem exists_linear_action_on_generators (lift : Generator → deckQuotient) (q : deckQuotient)
    (hlift : ∀ g, curveDeckAction B (lift g) = g.homeomorph)
    (hq : curveDeckAction B q = GlobalQuarter.homeomorph)
    (a : TriangleGroup 2 3 4) (ha : a ∈ reduceDeck '' insert q (Set.range lift)) :
    ∃ L : V ≃ₗ[ℝ] V, ∀ z, L (sphereCoords z) = sphereCoords (reducedSphereAction B a z) := by
  obtain ⟨d, hd, rfl⟩ := ha
  rcases Set.mem_insert_iff.mp hd with hdq | ⟨g, hdg⟩
  · subst d
    refine ⟨rowEquiv framePerm frameSign frameSign_sq, fun z => funext fun i => ?_⟩
    exact (reduced_quarter_rows B q hq z i).symm
  · subst d
    refine ⟨rowEquiv (axes g) (trialSign g) (trialSign_sq g), fun z => funext fun i => ?_⟩
    exact (reduced_generator_rows B g (lift g) (hlift g) z i).symm

set_option profiler true in
theorem exists_linear_action (a : TriangleGroup 2 3 4) :
    ∃ L : V ≃ₗ[ℝ] V, ∀ z, L (sphereCoords z) = sphereCoords (reducedSphereAction B a z) := by
  obtain ⟨lift, q, hlift, hq, _⟩ := NativeDeckLift.exists_native_lifts B
  let s := reduceDeck '' insert q (Set.range lift)
  have hs : Subgroup.closure s = ⊤ := NativeOctahedralRowsGeneration.himages B lift q hlift hq
  have ha : a ∈ Subgroup.closure s := by rw [hs]; exact Subgroup.mem_top _
  refine Subgroup.closure_induction
    (p := fun b _ => ∃ L : V ≃ₗ[ℝ] V, ∀ z, L (sphereCoords z) =
      sphereCoords (reducedSphereAction B b z))
    (exists_linear_action_on_generators B lift q hlift hq) ?_ ?_ ?_ ha
  · refine ⟨LinearEquiv.refl ℝ V, fun z => ?_⟩
    simp only [LinearEquiv.refl_apply, map_one, Homeomorph.one_apply]
  · rintro a b _ _ ⟨La, ha⟩ ⟨Lb, hb⟩
    refine ⟨Lb.trans La, fun z => ?_⟩
    rw [LinearEquiv.trans_apply, hb, ha, map_mul, Homeomorph.mul_apply]
  · rintro a _ ⟨L, h⟩
    exact ⟨L.symm, sphereCoords_inv B a L h⟩

def rotationLinear (a : TriangleGroup 2 3 4) : Module.End ℝ V :=
  (e).constr ℝ (fun i => sphereCoords (reducedSphereAction B a (positiveMark i)))

theorem rotationLinear_basis (a : TriangleGroup 2 3 4) (i : Fin 3) :
    rotationLinear B a (e i) = sphereCoords (reducedSphereAction B a (positiveMark i)) :=
  Module.Basis.constr_basis _ _ _ _

set_option profiler true in
theorem rotationLinear_sphereCoords (a : TriangleGroup 2 3 4) (z : OnePoint ℂ) :
    rotationLinear B a (sphereCoords z) = sphereCoords (reducedSphereAction B a z) := by
  obtain ⟨L, hL⟩ := exists_linear_action B a
  have h : rotationLinear B a = L.toLinearMap := by
    apply (e).ext
    intro i
    rw [rotationLinear_basis, ← sphereCoords_positiveMark i]
    exact (hL (positiveMark i)).symm
  rw [h]
  exact hL z

set_option profiler true in
/-- The real rotation representation of the geometric octahedral quotient. -/
def rho : Representation ℝ (TriangleGroup 2 3 4) V where
  toFun := rotationLinear B
  map_one' := by
    apply (e).ext
    intro i
    rw [rotationLinear_basis, map_one, Homeomorph.one_apply]
    exact sphereCoords_positiveMark i
  map_mul' a b := by
    apply (e).ext
    intro i
    rw [Module.End.mul_apply, rotationLinear_basis, rotationLinear_basis, rotationLinear_sphereCoords,
      map_mul, Homeomorph.mul_apply]

theorem rho_inv_basis_of_rows (a : TriangleGroup 2 3 4)
    (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (h : ∀ z i, sphereCoords (reducedSphereAction B a z) i = s i * sphereCoords z (p i))
    (i : Fin 3) :
    rho B a⁻¹ (e i) = s i • e (p i) := by
  have hL : ∀ z, rowEquiv p s hs (sphereCoords z) = sphereCoords (reducedSphereAction B a z) :=
    fun z => funext fun j => (h z j).symm
  change rotationLinear B a⁻¹ (e i) = _
  rw [rotationLinear_basis, ← sphereCoords_inv B a (rowEquiv p s hs) hL, sphereCoords_positiveMark]
  exact rowEquiv_symm_basis p s hs i

theorem hgen (g : Generator) (d : deckQuotient) (hd : curveDeckAction B d = g.homeomorph)
    (i : Fin 3) :
    rho B (reduceDeck d⁻¹) (e i) = trialSign g i • e (axes g i) := by
  rw [map_inv]
  exact rho_inv_basis_of_rows B (reduceDeck d) (axes g) (trialSign g) (trialSign_sq g)
    (reduced_generator_rows B g d hd) i

theorem hqrow (q : deckQuotient) (hq : curveDeckAction B q = GlobalQuarter.homeomorph) (i : Fin 3) :
    rho B (reduceDeck q⁻¹) (e i) = frameSign i • e (framePerm i) := by
  rw [map_inv]
  exact rho_inv_basis_of_rows B (reduceDeck q) framePerm frameSign frameSign_sq
    (reduced_quarter_rows B q hq) i

end Bolza.SpectralTrace.NativeOctahedralRowsRepresentation
