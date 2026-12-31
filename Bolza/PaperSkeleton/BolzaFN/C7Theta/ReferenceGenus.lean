/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.Octagon
import Bolza.PaperSkeleton.BolzaFN.C7Theta.ReferenceArea
import Bolza.PaperSkeleton.GenusExhaustion

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.ReferenceGenus

open Reference (BolzaWitness surface)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open Model (Surface HasGenus GenusTwo)
open Octagon (comparison)

/-- Retain the arithmetic group in the reference witness used for area. -/
def arithmeticWitness : BolzaWitness :=
  ⟨R2FMetricTransport.geometry comparison, le_rfl⟩

theorem arithmetic_area : Model.area (surface arithmeticWitness) = 4 * Real.pi :=
  ReferenceArea.area_of_octagon_group (surface arithmeticWitness)
    (R2FMetricTransport.geometry_group_eq comparison)

private theorem genus_of_homeomorph (X Y : Surface) (e : X.carrier ≃ₜ Y.carrier)
    (h : HasGenus Y 2) : HasGenus X 2 := by
  intro Z _ F K hFinite hEmpty
  exact h Z (F.trans e) K hFinite hEmpty

private def shared_curve (B B' : BolzaWitness) : (surface B).carrier ≃ₜ (surface B').carrier :=
  Homeomorph.refl GluedCurve.Space

private theorem arithmetic_hasGenusTwo : HasGenus (surface arithmeticWitness) 2 :=
  GenusExhaustion.hasGenusTwo_of_area_eq_four_pi (surface arithmeticWitness) arithmetic_area

set_option profiler true in
/-- The two reference witnesses have the same underlying curve and topology.
The genus field depends only on these data. -/
theorem fixed_hasGenusTwo : HasGenus (surface bolzaWitness) 2 :=
  genus_of_homeomorph (surface bolzaWitness) (surface arithmeticWitness)
    (shared_curve bolzaWitness arithmeticWitness) arithmetic_hasGenusTwo

def fixedGenusTwo : GenusTwo :=
  ⟨surface bolzaWitness, fixed_hasGenusTwo⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.ReferenceGenus
