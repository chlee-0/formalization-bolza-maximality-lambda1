/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.RootCover
import Bolza.PaperSkeleton.KYGlobal.ShortestMatching

namespace Bolza.KYFiniteReplay.RootCover

open Bolza.PaperSkeleton.Theta (Point)
open Bolza.PaperSkeleton.ThetaCoordinates (coordinates)
open Bolza.PaperSkeleton.KYGlobal.ShortestMatching (Admissible)

/-- The forty roots cover the physical shortest-matching comparison domain. -/
theorem rootCover (p : Point) (hp : Admissible p) :
    ∃ Q ∈ roots, Q.active (coordinates p) :=
  covers p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1

end Bolza.KYFiniteReplay.RootCover

#print axioms Bolza.KYFiniteReplay.RootCover.rootCover
