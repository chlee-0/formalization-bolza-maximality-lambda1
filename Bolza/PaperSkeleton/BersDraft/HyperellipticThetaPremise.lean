/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticHigh
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMinimalPants

noncomputable section
set_option autoImplicit false

/-! `ThetaCuffExport` implies
`ThetaInvolution`. Endpoints that would need both keep only
`ThetaCuffExport`, so that the theta premise is counted once. -/

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticThetaPremise

open PaperSkeleton.Model PaperSkeleton.Theta
open Hyperelliptic HyperellipticHigh HyperellipticQuotientMinimalPants
open Minimum (b)
open Maximum (L)

/-- The cuff export forgets its invariance and fixed-point counts. -/
theorem thetaInvolution_of_cuffExport (hθ : ThetaCuffExport) : ThetaInvolution :=
  fun X l D A hA => (hθ X l D A hA).elim fun h _ => ⟨h⟩

/-- `hyperelliptic_of_high` with the single theta premise `ThetaCuffExport`. -/
theorem hyperelliptic_of_high_of_cuffExport (hθ : ThetaCuffExport) (X : GenusTwo)
    (hX : L ≤ b X) : Nonempty (Hyperelliptic X) :=
  hyperelliptic_of_high (thetaInvolution_of_cuffExport hθ) X hX

end Bolza.PaperSkeleton.BersDraft.HyperellipticThetaPremise
