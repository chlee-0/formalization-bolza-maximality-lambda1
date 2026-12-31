/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Theta

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4Cut

open Set Model Theta Geodesics

/-- The cut data for G4 retain the three original labelled curves.
This is the trace information used by equivariance of the cut. -/
def TraceCutStatement : Prop :=
  ∀ (X : GenusTwo) (c : Fin 3 → SimpleGeodesic X.val),
    Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path)) →
    ∃ D : PantsDecomposition X ⟨fun i => (c i).length, fun i => (c i).positive⟩, D.curves = c

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4Cut
