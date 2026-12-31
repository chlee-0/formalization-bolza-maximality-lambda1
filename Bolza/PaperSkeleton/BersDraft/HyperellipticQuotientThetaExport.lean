/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMinimalPants
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaModelCuffs
import Bolza.PaperSkeleton.BersDraft.HyperellipticCuffsTransport

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaExport

open Set Model Theta Hyperelliptic HyperellipticCuffsTransport
open MetricPants.ActualCollars Incidence
open ThetaFamily.DoubleDecomposition.CuffCurve ThetaFamily.Symmetry.ClosedDoubleFamily
open HyperellipticQuotientMinimalPants HyperellipticQuotientThetaModelCuffs
open HyperellipticQuotientThetaSwapModel

/-- The intrinsic realization of an actual theta partition with its
labelled cuff traces. The marked isometry is used for both conjugations. -/
def MarkedThetaRealization : Prop :=
  ∀ (X : GenusTwo) (l : Lengths) (P : PantsDecomposition X l) (A : Collars P),
    (∀ i, Mixed A i) → ∃ (t : Triple) (f : @IsometryEquiv X.val.carrier (closedDoubleFamily l t).val.carrier
      (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric (closedDoubleFamily l t).val)),
      ∀ i, f '' range (P.curves i).path = range (closedDoubleCuff l t i).path

/-- Transport the checked model involution and all its cuff counts to
the supplied theta partition by the same marked isometry. -/
theorem thetaCuffExport_of_markedThetaRealization (hr : MarkedThetaRealization) :
    ThetaCuffExport := by
  intro X l P A hA
  obtain ⟨t, f, hf⟩ := hr X l P A hA
  let e := @IsometryEquiv.toEquiv _ _ (intrinsicPseudoMetric X.val)
    (intrinsicPseudoMetric (closedDoubleFamily l t).val) f
  let k := thetaHyperelliptic l t
  let h := ofIsometryEquiv f k
  have he (p : X.val.carrier) : e (h.ι p) = k.ι (e p) := ofIsometryEquiv_conj f k p
  obtain ⟨hi, htwo⟩ := thetaHyperelliptic_cuffs l t
  exact ⟨h, fun i => image_eq_of_conj e h.ι k.ι _ _ (hf i) he (hi i),
    fun i => (ncard_fixed_of_conj e h.ι k.ι _ _ (hf i) he).trans (htwo i)⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaExport
