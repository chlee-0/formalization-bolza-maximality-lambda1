/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticModel
import Bolza.PaperSkeleton.BersDraft.HyperellipticRelabel
import Bolza.PaperSkeleton.BersDraft.PantsExistence
import Bolza.ThetaFamily.Dumbbell.RealizeRest

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticHigh

open PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.MetricPants.ActualCollars
open Incidence Hyperelliptic HyperellipticModel HyperellipticRelabel
open Minimum (b)
open Maximum (L)
open PantsExistence (hasPants_of_L_le_b)
open ThetaFamily.Dumbbell.RealizeRest (dumbbell_realize)

/-- An actual one-mixed-cuff decomposition realizes the sewn dumbbell
after moving the mixed index to zero. -/
theorem hyperelliptic_of_one_mixed {X : GenusTwo} {l : Lengths}
    (D : PantsDecomposition X l) (A : Collars D) (j : Fin 3)
    (hj : ∀ i, Mixed A i ↔ i = j) : Nonempty (Hyperelliptic X) := by
  obtain ⟨l', D', A', hm⟩ := relabel_one_mixed D A j hj
  obtain ⟨t, ht⟩ := dumbbell_realize D' A' hm
  obtain ⟨h⟩ := dumbbell_hyperelliptic l' t
  exact ⟨Hyperelliptic.ofIsometric ht h⟩

/-- The involution input for decompositions whose three cuffs are mixed. -/
def ThetaInvolution : Prop := ∀ (X : GenusTwo) (l : Lengths) (D : PantsDecomposition X l)
  (A : Collars D), (∀ i, Mixed A i) → Nonempty (Hyperelliptic X)

theorem hyperelliptic_of_high (hθ : ThetaInvolution) (X : GenusTwo) (hX : L ≤ b X) :
    Nonempty (Hyperelliptic X) := by
  obtain ⟨l, ⟨D⟩⟩ := hasPants_of_L_le_b hX
  obtain ⟨A⟩ := collars_exist D
  rcases mixed_cases A with htheta | ⟨j, hj⟩
  · exact hθ X l D A htheta
  · exact hyperelliptic_of_one_mixed D A j hj

end Bolza.PaperSkeleton.BersDraft.HyperellipticHigh
