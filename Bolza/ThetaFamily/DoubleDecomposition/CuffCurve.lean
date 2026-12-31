/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleDecomposition.CuffTrace
public import Bolza.ThetaFamily.DoubleDecomposition.CuffLift
public import Bolza.ThetaFamily.DoubleDecomposition.SewnSides
public import Bolza.ThetaFamily.OrbitSurface.DoubleIntrinsic
public import Bolza.ThetaFamily.CuffInjectivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.DoubleDecomposition.CuffCurve

open scoped unitInterval ENNReal
open Set Topology
open PaperSkeleton.Theta (Lengths Triple)
open PaperSkeleton.Model PaperSkeleton.Geodesics
open HyperbolicPants.CuffPath HyperbolicPants.CuffGeodesic
open ThetaFamily.CuffCircle ThetaFamily.CuffInjectivity
open ThetaFamily.Double ThetaFamily.DoubleTopology
open ThetaFamily.DoubleDecomposition.CuffTrace
open ThetaFamily.DoubleDecomposition.CuffLift
open ThetaFamily.DoubleDecomposition.SewnSides
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.OrbitSurface.DoubleIntrinsic

variable (l : Lengths) (t : Triple) (i : Fin 3)

def leftPantsInSurface :
    HyperbolicPants.Gluing.Pants (thetaHexagon l) → (closedDoubleSurface l t).carrier :=
  (closedDoubleHomeomorph l t).symm ∘ incl (thetaHexagon l) t false

theorem leftPantsInSurface_continuous : Continuous (leftPantsInSurface l t) :=
  (closedDoubleHomeomorph l t).symm.continuous.comp (incl_continuous _ _ _)

def cuffLoop :=
  (cuff (thetaHexagon l) i).map (leftPantsInSurface_continuous l t)

/-- The lift parameter in the closed surface traverses one cuff per unit
interval, with the given arclength period as its speed. -/
def cuffExtension : ℝ → (closedDoubleSurface l t).carrier := fun s =>
  (closedDoubleHomeomorph l t).symm (cuffTrace (thetaHexagon l) t i (s * period (thetaHexagon l) i))

theorem cuffExtension_continuous : Continuous (cuffExtension l t i) :=
  (closedDoubleHomeomorph l t).symm.continuous.comp
    ((cuffTrace_continuous i).comp (continuous_id.mul continuous_const))

theorem cuffExtension_eq (s : ℝ) :
    cuffExtension l t i s = leftPantsInSurface l t (periodicCuff (thetaHexagon l) i s) := by
  have hp := period_pos (thetaHexagon l) i
  have he : s * period (thetaHexagon l) i / period (thetaHexagon l) i = s := by
    field_simp [hp.ne']
  change leftPantsInSurface l t (cuffParam (thetaHexagon l) i _) = _
  rw [cuffParam_coe, he]

theorem cuffExtension_speed (s : ℝ) :
    ∃ r > 0, ∀ a b : ℝ, |a - s| < r → |b - s| < r →
      @edist (closedDoubleSurface l t).carrier (intrinsicPseudoMetric (closedDoubleSurface l t)).toEDist
        (cuffExtension l t i a) (cuffExtension l t i b) =
        ENNReal.ofReal (period (thetaHexagon l) i * |a - b|) := by
  let L := period (thetaHexagon l) i
  have hL : 0 < L := period_pos (thetaHexagon l) i
  obtain ⟨r, hr, hd⟩ := cuffTrace_chain_local (H := thetaHexagon l) (t := t) i (s * L)
  refine ⟨r / L, div_pos hr hL, fun a b ha hb => ?_⟩
  have hnear (u : ℝ) (hu : |u - s| < r / L) : |u * L - s * L| < r := by
    rw [← sub_mul, abs_mul, abs_of_pos hL]
    exact (lt_div_iff₀ hL).mp hu
  have hpoint (u : ℝ) :
      closedDoubleHomeomorph l t (cuffExtension l t i u) =
        cuffTrace (thetaHexagon l) t i (u * L) :=
    (closedDoubleHomeomorph l t).apply_symm_apply _
  rw [closedDouble_intrinsic_eq, hpoint a, hpoint b,
    hd _ _ (hnear a ha) (hnear b hb), ← sub_mul, abs_mul, abs_of_pos hL, mul_comm]

/-- The actual cuff parametrization, with intrinsic speed, essentiality, and
one-period variation on the packed surface. -/
def closedDoubleCuff : SimpleGeodesic (closedDoubleSurface l t) := by
  have hagree (s : unitInterval) : cuffExtension l t i s = cuffLoop l t i s :=
    (cuffExtension_eq l t i s.val).trans
      (congrArg (leftPantsInSurface l t) (periodicCuff_eq (thetaHexagon l) i s))
  have hperiod : Function.Periodic (cuffExtension l t i) 1 := by
    intro s
    exact (cuffExtension_eq l t i (s + 1)).trans
      ((congrArg (leftPantsInSurface l t) (periodicCuff_periodic (thetaHexagon l) i s)).trans
        (cuffExtension_eq l t i s).symm)
  have hLift := essential_and_variation (closedDoubleSurface l t) (cuffLoop l t i)
    ⟨cuffExtension l t i, cuffExtension_continuous l t i⟩ hagree
    (period (thetaHexagon l) i) (period_pos (thetaHexagon l) i) (cuffExtension_speed l t i)
  refine
    { base := _
      path := cuffLoop l t i
      length := period (thetaHexagon l) i
      positive := period_pos (thetaHexagon l) i
      essential := hLift.1
      simple := ?_
      periodicExtension := cuffExtension l t i
      periodic := hperiod
      agrees := hagree
      locallyGeodesic := cuffExtension_speed l t i
      variation := hLift.2 }
  intro a ha b hb h
  exact cuff_injOn (thetaHexagon l) i ha hb
    ((incl_closedEmbedding (thetaHexagon l) t false).injective ((closedDoubleHomeomorph l t).symm.injective h))

theorem closedDoubleCuff_length : (closedDoubleCuff l t i).length = l.val i :=
  period_eq l.val l.property i

theorem closedDoubleCuff_range :
    range (closedDoubleCuff l t i).path =
      closedDoubleHomeomorph l t ⁻¹' sewnCuff (thetaHexagon l) t i := by
  change range ((leftPantsInSurface l t) ∘ cuff (thetaHexagon l) i) = _
  rw [range_comp, ← cuffParam_range, sewnCuff, range_comp]
  rw [← (closedDoubleHomeomorph l t).image_symm, leftPantsInSurface, image_comp]

end Bolza.ThetaFamily.DoubleDecomposition.CuffCurve
