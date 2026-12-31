/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartIntrinsicSpectrum
public import Mathlib.Topology.CWComplex.Classical.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Model
open Topology Bundle MeasureTheory
open scoped UpperHalfPlane ContDiff Manifold ENNReal MatrixGroups
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts

local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, Plane)

/-- A closed surface with its supplied curvature -1 metric, presented by an
oriented analytic-isometric half-plane quotient. The auxiliary metric supplies
the atlas topology. Physical distances are built from the tangent metric. -/
structure Surface where
  carrier : Type
  [baseMetric : MetricSpace carrier]
  [charts : ChartedSpace Plane carrier]
  [analytic : IsManifold P ω carrier]
  [compact : CompactSpace carrier]
  [measurable : MeasurableSpace carrier]
  [borelSpace : BorelSpace carrier]
  [metric : RiemannianBundle (fun p : carrier => TangentSpace P p)]
  group : Subgroup (ℍ ≃ᵢ ℍ)
  disjoint : LocalDisjoint group
  projection : ℍ → carrier
  quotient : Ambient group ≃ₜ carrier
  projection_eq : ∀ z, quotient (ambientProjection group z) = projection z
  localDiffeo : IsLocalDiffeomorph C P ω projection
  pullback : ∀ (z : ℍ) (v w : TangentSpace C z),
    @inner ℝ (TangentSpace P (projection z)) _
        (mfderiv C P projection z v) (mfderiv C P projection z w) =
      upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w)
  orientation : ∀ g : group, ∃ a : SL(2, ℝ),
    ThinPartUniformizingAction.nativeSL2 a = (g : ℍ ≃ᵢ ℍ)

attribute [instance] Surface.baseMetric Surface.charts Surface.analytic Surface.compact
  Surface.measurable Surface.borelSpace Surface.metric

theorem projection_surjective (X : Surface) : Function.Surjective X.projection := by
  intro x
  obtain ⟨z, hz⟩ := Quotient.mk_surjective (X.quotient.symm x)
  change ambientProjection X.group z = X.quotient.symm x at hz
  refine ⟨z, ?_⟩
  rw [← X.projection_eq, hz, X.quotient.apply_symm_apply]

theorem regularMetric (X : Surface) :
    IsContMDiffRiemannianBundle P 1 Plane (fun p : X.carrier => TangentSpace P p) := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle
    X.projection X.localDiffeo X.pullback (projection_surjective X)
  exact IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

theorem continuousMetric (X : Surface) :
    IsContinuousRiemannianBundle Plane (fun p : X.carrier => TangentSpace P p) := by
  obtain ⟨g, hg, hinner⟩ := (regularMetric X).exists_contMDiff
  exact ⟨g, hg.continuous, hinner⟩

@[instance_reducible]
def intrinsicMetric (X : Surface) : EMetricSpace X.carrier := by
  letI := continuousMetric X
  exact EMetricSpace.ofRiemannianMetric P X.carrier

def lambda1 (X : Surface) : ℝ := by
  letI := regularMetric X
  exact ThinPartIntrinsicSpectrum.lambda1 (M := X.carrier)

def volume (X : Surface) : Measure X.carrier :=
  ThinPartSourceAtlasVolume.atlasVolume

def area (X : Surface) : ℝ := (volume X).real Set.univ

/-- Use the Riemannian distance explicitly so instance search cannot choose
the auxiliary metric through the topology. -/
@[instance_reducible]
def intrinsicPseudoMetric (X : Surface) : PseudoEMetricSpace X.carrier :=
  (intrinsicMetric X).toPseudoEMetricSpace

def systole (X : Surface) : ℝ≥0∞ :=
  @ThinPartSourceThin.rectifiableSystole X.carrier (intrinsicPseudoMetric X)

def Isometric (X Y : Surface) : Prop :=
  Nonempty (@IsometryEquiv X.carrier Y.carrier
    (intrinsicMetric X).toPseudoEMetricSpace (intrinsicMetric Y).toPseudoEMetricSpace)

theorem Isometric.symm {X Y : Surface} (h : Isometric X Y) : Isometric Y X :=
  h.elim fun f => ⟨@IsometryEquiv.symm _ _
    (intrinsicMetric X).toPseudoEMetricSpace (intrinsicMetric Y).toPseudoEMetricSpace f⟩

theorem Isometric.trans {X Y Z : Surface} (h : Isometric X Y) (k : Isometric Y Z) :
    Isometric X Z :=
  h.elim fun f => k.elim fun g => ⟨@IsometryEquiv.trans _ _ _
    (intrinsicMetric X).toPseudoEMetricSpace (intrinsicMetric Y).toPseudoEMetricSpace
    (intrinsicMetric Z).toPseudoEMetricSpace f g⟩

/-- Euler characterization on closed oriented surfaces, in terms of actual CW cells. -/
def HasGenus (X : Surface) (g : ℕ) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y], Y ≃ₜ X.carrier →
    ∀ K : CWComplex (Set.univ : Set Y),
    (∀ n, Finite (K.cell n)) → (∀ n, IsEmpty (K.cell (n + 3))) →
    (Nat.card (K.cell 0) : ℤ) - Nat.card (K.cell 1) + Nat.card (K.cell 2) =
      2 - 2 * (g : ℤ)

abbrev GenusTwo := {X : Surface // HasGenus X 2}

/-- An oriented isometry has a positive Möbius lift between the chosen covers. -/
def OrientedIsometric (X Y : Surface) : Prop :=
  ∃ f : @IsometryEquiv X.carrier Y.carrier
      (intrinsicMetric X).toPseudoEMetricSpace (intrinsicMetric Y).toPseudoEMetricSpace,
    ∃ a : SL(2, ℝ), ∀ z,
    (@IsometryEquiv.toEquiv X.carrier Y.carrier (intrinsicMetric X).toPseudoEMetricSpace
      (intrinsicMetric Y).toPseudoEMetricSpace f) (X.projection z) =
        Y.projection (ThinPartUniformizingAction.nativeSL2 a z)

def orientedOrbit (X : GenusTwo) : Set GenusTwo := {Y | OrientedIsometric X.val Y.val}

def ModuliPoint := {s : Set GenusTwo // ∃ X, s = orientedOrbit X}

def moduliPoint (X : GenusTwo) : ModuliPoint := ⟨orientedOrbit X, X, rfl⟩

/-- The transport of the entire scalar spectrum between arbitrary packed surfaces. -/
def IsometricSpectrum : Prop := ∀ X Y : Surface, Isometric X Y → lambda1 X = lambda1 Y

end Bolza.PaperSkeleton.Model
