/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.TauCetiBolzaWitness
public import Bolza.SpectralTrace.BolzaTriangleGeometryCurve
public import Bolza.SpectralTrace.BolzaTriangleGeometryDeckAction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.Octagon

open scoped UpperHalfPlane
open Reference (surface)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open R2EOctagonBelyiSide.Action (pOct pTriangle)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open SpectralTrace.BolzaTriangleGeometryCurve (exists_marked_biholomorphicComparison)
open SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open SpectralTrace.BolzaTriangleGeometryQuotient (deckProjection)
open SpectralTrace.BolzaTriangleGeometryDeckAction (curveDeckAction curveDeckAction_projection)
open SpectralTrace.BolzaTriangleGeometryHyperelliptic (fourth_rotation_projects)

/-- Keep the marking used in the arithmetic octagon comparison. -/
def normalization : Normalization := Classical.choose exists_marked_biholomorphicComparison

def comparison : BiholomorphicComparison (octagonQuotient normalization) :=
  Classical.choice (Classical.choose_spec exists_marked_biholomorphicComparison)

/-- Develop in the arithmetic octagon coordinates of the marked comparison. -/
def project (z : ℍ) : (surface bolzaWitness).carrier := comparison.homeomorph (pOct z)

/-- Align this development with the covering map selected by the fixed witness. -/
def align : ℍ ≃ᵢ ℍ :=
  BolzaCoverUniqueness.witnessIsometry bolzaWitness.geometry
    (R2FMetricTransport.geometry comparison)

theorem projection_align (z : ℍ) : (surface bolzaWitness).projection (align z) = project z :=
  BolzaCoverUniqueness.witnessIsometry_project bolzaWitness.geometry
    (R2FMetricTransport.geometry comparison) z

theorem beta_project (z : ℍ) :
    R2CCyclicCoverIdentification.betaC (project z) = normalization.map (pTriangle z) :=
  congrFun comparison.beta_comp (pOct z)

theorem project_rotation_four (z : ℍ) :
    project ((R2EOctagonBelyiSide.Action.rotation ^ 4) z) = GlobalReciprocal.hyperelliptic (project z) :=
  fourth_rotation_projects normalization comparison.homeomorph comparison.beta_comp z

theorem project_move (g : orientedGroup) (z : ℍ) :
    project ((g : ℍ ≃ᵢ ℍ) z) = curveDeckAction comparison (deckProjection g) (project z) :=
  (curveDeckAction_projection comparison g z).symm

end Bolza.PaperSkeleton.BolzaFN.C7Theta.Octagon
