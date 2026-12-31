/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.Hyperelliptic
import Bolza.PaperSkeleton.BersDraft.Incidence

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMinimalPants

open Model Theta Hyperelliptic
open MetricPants.ActualCollars Incidence Set

/-- The theta cuff export needed in Section 4. The fixed points and
invariance are on the actual cuffs of the supplied theta partition. -/
def ThetaCuffExport : Prop :=
  ∀ (X : GenusTwo) (l : Lengths) (P : PantsDecomposition X l) (A : Collars P),
    (∀ i, Mixed A i) → ∃ h : Hyperelliptic X,
      (∀ i, h.ι '' range (P.curves i).path = range (P.curves i).path) ∧
      (∀ i, {p ∈ range (P.curves i).path | h.ι p = p}.ncard = 2)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMinimalPants
