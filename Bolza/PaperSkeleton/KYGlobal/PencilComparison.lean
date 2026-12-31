/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.AllGenera
import Bolza.PaperSkeleton.YangYau.PencilGenusBound

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.PencilComparison

open Model Reference
open MarkedWitness (witness)

/-- The native pencil has degree at most the genus. In genus at least
three this suffices for the uniform comparison with the Bolza value. -/
theorem higher_genus_le_three (X : Surface) (g : ℕ)
    (hg : HasGenus X g) (hthree : 3 ≤ g) : lambda1 X ≤ 3 :=
  AllGenera.higher_genus_bound_of_degree_le_genus X g g hg hthree le_rfl
    (YangYau.PencilGenusBound.lambda_area_le_genus X g hg (by omega))

/-- Only the genus-two comparison remains as an input to this join. -/
theorem maximality_of_theta
    (hTheta : ∀ Y : GenusTwo, lambda1 Y.val ≤ lambda1 (surface witness) ∧
      (lambda1 Y.val = lambda1 (surface witness) ↔ Isometric Y.val (surface witness))) :
    ∀ X : Surface, lambda1 X ≤ lambda1 (surface witness) ∧
      (lambda1 X = lambda1 (surface witness) ↔ Isometric X (surface witness)) :=
  AllGenera.maximality_of_higher_genus_bound hTheta higher_genus_le_three

#print axioms higher_genus_le_three
#print axioms maximality_of_theta

end Bolza.PaperSkeleton.KYGlobal.PencilComparison
