/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.Area
public import Bolza.ThetaFamily.DoubleTopology

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.DoubleVolumeData

open scoped ENNReal
open Set MeasureTheory
open HyperbolicPolygons.Hexagon
open HyperbolicPants.Area
open ThetaFamily.Double ThetaFamily.DoubleTopology

instance doubleMeasurableSpace (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    MeasurableSpace (Double H t) := borel _

instance doubleBorelSpace (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    BorelSpace (Double H t) := ⟨rfl⟩

/-- The sum of the two native pants measures on the sewn double. -/
def sewnVolume (H : RightAngledHexagon) (t : Fin 3 → ℝ) : Measure (Double H t) :=
  (pantsArea H).map (incl H t false) + (pantsArea H).map (incl H t true)

theorem sewnVolume_total (H : RightAngledHexagon) (t : Fin 3 → ℝ) :
    (sewnVolume H t univ).toReal = 4 * Real.pi := by
  have hP : pantsArea H univ ≠ ⊤ := by
    intro h
    have harea := pantsArea_eq_two_pi H
    rw [h, ENNReal.toReal_top] at harea
    nlinarith [Real.pi_pos]
  rw [sewnVolume, Measure.add_apply,
    Measure.map_apply (incl_continuous H t false).measurable MeasurableSet.univ,
    Measure.map_apply (incl_continuous H t true).measurable MeasurableSet.univ,
    preimage_univ, preimage_univ, ENNReal.toReal_add hP hP, pantsArea_eq_two_pi]
  ring

end Bolza.ThetaFamily.OrbitSurface.DoubleVolumeData
