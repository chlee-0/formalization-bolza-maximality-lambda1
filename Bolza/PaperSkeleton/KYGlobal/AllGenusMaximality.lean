/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.PencilComparison
import Bolza.PaperSkeleton.KYGlobal.GenusTwoMaximality

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.AllGenusMaximality

open Model Reference
open MarkedWitness (witness)

/-- The genus-two equality characterization extends to all supplied surfaces. -/
theorem maximality (X : Surface) :
    lambda1 X ≤ lambda1 (surface witness) ∧
      (lambda1 X = lambda1 (surface witness) ↔ Isometric X (surface witness)) :=
  PencilComparison.maximality_of_theta GenusTwoMaximality.maximality X

#print axioms GenusTwoMaximality.maximality
#print axioms maximality

end Bolza.PaperSkeleton.KYGlobal.AllGenusMaximality
