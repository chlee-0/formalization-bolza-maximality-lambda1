/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeDirectionCapTransferGenerators
public import Bolza.NativeDirectionCapTransferQuarter
public import Bolza.NativeDirectionCapTransferReflection
public import Bolza.NativeDirectionCapTransferSheets
public import Bolza.NativeChamberWalls
public import Bolza.NativeChamberLabels

/-! Coordinate-chamber symmetries permute the three squared direction norms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeDirectionCapTransfer

open GluedCurve
open GeneratorTransport (Generator)
open NativeChamberLabels (LX LZ LR LC LQ)
open NativeDirectionCapTransferBase (directionSq)
open NativeDirectionCapTransferGenerators (generator_sq)
open NativeDirectionCapTransferQuarter (quarter_sq)
open NativeDirectionCapTransferReflection (reflection_sq)
open ThinPartCoordinateChambers (Label motion)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "crd" => SphereGeneratorAction.coordinates

variable (G : WPNativeBolzaEvaluation.Geometry)

/-- Every coordinate-chamber label has a lift and a permutation of the squared norms. -/
theorem realized_direction_sq (g : Label) :
    ∃ (D : Space ≃ₜ Space) (σ : Equiv.Perm (Fin 3)),
      (∀ p, crd (D p) = motion g (crd p)) ∧
      ∀ k p, directionSq G k (D p) = directionSq G (σ k) p := by
  refine NativeChamberLabels.generate
    {g | ∃ (D : Space ≃ₜ Space) (σ : Equiv.Perm (Fin 3)),
      (∀ p, crd (D p) = motion g (crd p)) ∧
      ∀ k p, directionSq G k (D p) = directionSq G (σ k) p} ?_ ?_ ?_ ?_ ?_ ?_ g
  · rintro a ⟨D, σ, hD, hσ⟩ b ⟨E, τ, hE, hτ⟩
    refine ⟨E.trans D, σ.trans τ, ?_, ?_⟩
    · intro p
      rw [NativeChamberLabels.motion_mul, Homeomorph.trans_apply, hD, hE]
    · exact fun k p => (hσ k (E p)).trans (hτ (σ k) p)
  · exact ⟨Generator.reciprocal.homeomorph, NativeTraceCovariance.axes .reciprocal,
      fun p => (SphereGeneratorAction.coordinate_matrix .reciprocal p).trans
        (NativeChamberLabels.motion_LX _).symm, generator_sq G .reciprocal⟩
  · exact ⟨Generator.negation.homeomorph, NativeTraceCovariance.axes .negation,
      fun p => (SphereGeneratorAction.coordinate_matrix .negation p).trans
        (NativeChamberLabels.motion_LZ _).symm, generator_sq G .negation⟩
  · exact ⟨GlobalReflection.homeomorph, Equiv.refl _, NativeChamberLabels.reflection_coordinates,
      reflection_sq G⟩
  · exact ⟨Generator.cycle.homeomorph, NativeTraceCovariance.axes .cycle,
      fun p => (SphereGeneratorAction.coordinate_matrix .cycle p).trans
        (NativeChamberLabels.motion_LC _).symm, generator_sq G .cycle⟩
  · exact ⟨GlobalQuarter.homeomorph, NativeQuarterCovariance.dirPerm,
      fun p => (GlobalQuarter.coordinate_law p).trans (NativeChamberLabels.motion_LQ _).symm,
      quarter_sq G⟩

end Bolza.NativeDirectionCapTransfer
