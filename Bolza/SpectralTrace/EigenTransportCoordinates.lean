/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.EigenRegularityCoordinates

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenTransportCoordinates

open MeasureTheory Set Topology
open scoped ENNReal UpperHalfPlane
open EigenRegularityCoordinates

/-- The Euclidean coordinates of a point of the covering half-plane. -/
def planePoint (z : ℍ) : Plane := coordinates (z : ℂ)

theorem planePoint_openEmbedding : IsOpenEmbedding planePoint :=
  coordinates.toHomeomorph.isOpenEmbedding.comp UpperHalfPlane.isOpenEmbedding_coe

theorem planePoint_leftInverse (z : ℍ) :
    UpperHalfPlane.ofComplex (coordinates.symm (planePoint z)) = z := by
  simp [planePoint]

theorem planePoint_mem_upper (z : ℍ) : planePoint z ∈ upper := by
  simpa [planePoint, upper, height] using z.im_pos

end Bolza.SpectralTrace.EigenTransportCoordinates
