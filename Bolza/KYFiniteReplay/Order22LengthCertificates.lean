/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Length222
import Bolza.KYFiniteReplay.Order22Length122
import Bolza.KYFiniteReplay.Order22Length112
import Bolza.KYFiniteReplay.Order22Length111
import Bolza.KYFiniteReplay.Order22Length012
import Bolza.KYFiniteReplay.Order22Length113
import Bolza.KYFiniteReplay.Order22Length011
import Bolza.KYFiniteReplay.Order22Length002
import Bolza.KYFiniteReplay.Order22Length013
import Bolza.KYFiniteReplay.Order22Length114
import Bolza.KYFiniteReplay.Order22Length001
import Bolza.KYFiniteReplay.Order22Length003
import Bolza.KYFiniteReplay.Order22Length014
import Bolza.KYFiniteReplay.Order22Length000
import Bolza.KYFiniteReplay.Order22Length004
import Bolza.KYFiniteReplay.Order22Length005

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22LengthCertificates

open Analytic (Block)
open KYBall.KYNativeZQuadrature (Rule)
open KYBall.KYNativeZLegendre (gauss)
open PaperSkeleton.IntegratedChart.LengthBlockEnclosure (LengthBound)
open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
open Order22LengthInputs

/-- Every block in the order-22 replay has an evaluated length polynomial. -/
theorem taylor_bounds (i : Slot) : TaylorBound i := by
  change Fin 16 at i
  fin_cases i
  · exact Order22Length222.taylor
  · exact Order22Length122.taylor
  · exact Order22Length112.taylor
  · exact Order22Length111.taylor
  · exact Order22Length012.taylor
  · exact Order22Length113.taylor
  · exact Order22Length011.taylor
  · exact Order22Length002.taylor
  · exact Order22Length013.taylor
  · exact Order22Length114.taylor
  · exact Order22Length001.taylor
  · exact Order22Length003.taylor
  · exact Order22Length014.taylor
  · exact Order22Length000.taylor
  · exact Order22Length004.taylor
  · exact Order22Length005.taylor

/-- One common fitted order-23 Gauss rule supplies all replay length bounds. -/
theorem gauss_length_bounds : ∃ σ : Equiv.Perm (Fin 23),
    ∀ {i : Nat} {B : Block}, Order22Data.data.blocks[i]? = some B →
      LengthBound B (LiteralRows.reorder (gauss 23 (by decide)) (Fin.revPerm.trans σ)) := by
  obtain ⟨σ, hFit⟩ := exists_fitted_rule
  refine ⟨σ, ?_⟩
  intro i B h
  exact lengthBounds _ hFit taylor_bounds h

end Bolza.KYFiniteReplay.Order22LengthCertificates

#print axioms Bolza.KYFiniteReplay.Order22LengthCertificates.taylor_bounds
#print axioms Bolza.KYFiniteReplay.Order22LengthCertificates.gauss_length_bounds
