/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapModel
public import Bolza.ThetaFamily.DoubleDecomposition.CuffCurve
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapCuffs
import Bolza.PaperSkeleton.BersDraft.HyperellipticCuffsTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaModelCuffs

open Set Theta Hyperelliptic HyperellipticCuffsTransport
open ThetaFamily.DoubleSwap ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.ConcreteAtlas ThetaFamily.Symmetry.ClosedDoubleFamily
open ThetaFamily.DoubleDecomposition.CuffCurve ThetaFamily.DoubleDecomposition.SewnSides
open HyperellipticQuotientThetaSwapModel HyperellipticQuotientThetaSwapCuffs

private theorem image_native_cuff (l : Lengths) (t : Triple) (i : Fin 3) :
    closedDoubleHomeomorph l t '' range (closedDoubleCuff l t i).path =
      sewnCuff (thetaHexagon l) t i := by
  rw [closedDoubleCuff_range, image_preimage_eq _ (closedDoubleHomeomorph l t).surjective]

/-- The same theta-model involution preserves every marked cuff and
has exactly two fixed points on each. -/
theorem thetaHyperelliptic_cuffs (l : Lengths) (t : Triple) :
    (∀ i, (thetaHyperelliptic l t).ι '' range (closedDoubleCuff l t i).path =
      range (closedDoubleCuff l t i).path) ∧
    (∀ i, {p ∈ range (closedDoubleCuff l t i).path | (thetaHyperelliptic l t).ι p = p}.ncard = 2) := by
  let e := (closedDoubleHomeomorph l t).toEquiv
  have he (p : (closedDoubleSurface l t).carrier) :
      e ((thetaHyperelliptic l t).ι p) = swap (thetaHexagon l) t (e p) := by
    rw [thetaHyperelliptic_apply]
    exact thetaSwap_conj l t p
  exact ⟨fun i => image_eq_of_conj e (thetaHyperelliptic l t).ι (swap (thetaHexagon l) t) _ _
      (image_native_cuff l t i) he (swap_image_sewnCuff (thetaHexagon l) t i),
    fun i => (ncard_fixed_of_conj e (thetaHyperelliptic l t).ι (swap (thetaHexagon l) t) _ _
      (image_native_cuff l t i) he).trans (swap_sewnCuff_fixed_card (thetaHexagon l) t i)⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaModelCuffs
