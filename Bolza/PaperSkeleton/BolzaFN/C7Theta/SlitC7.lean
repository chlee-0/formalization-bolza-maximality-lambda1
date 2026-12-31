/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitTheta
import Bolza.PaperSkeleton.BolzaFN.BaseOfMarkedTheta
import Bolza.PaperSkeleton.BolzaFN.DevelopSegments

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitC7

open Model (Isometric intrinsicMetric)
open Reference (BolzaWitness surface)
open ReferenceGenus (fixedGenusTwo)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)

/-- Sew the checked three-cuff cut of the fixed Bolza surface. -/
theorem equalCuffs_fixed : EqualCuffs bolzaWitness := by
  have h : Isometric (surface bolzaWitness) fixedGenusTwo.val :=
    ⟨@IsometryEquiv.refl (surface bolzaWitness).carrier
      (intrinsicMetric (surface bolzaWitness)).toPseudoEMetricSpace⟩
  exact BaseOfMarkedTheta.equalCuffs_of_cut fixedGenusTwo h SlitTheta.exists_thetaDecomposition

/-- The developed-segment test fixes the twists of the sewn double. -/
theorem c7_fixed : C7 bolzaWitness :=
  DevelopSegments.c7_of_equal_cuffs equalCuffs_fixed

theorem c7_for_witness (B : BolzaWitness) : C7 B :=
  C7.change_witness c7_fixed B

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitC7
