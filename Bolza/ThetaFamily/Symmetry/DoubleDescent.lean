/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Double

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Symmetry.DoubleDescent

open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.CuffCircle ThetaFamily.Double

variable {H K : RightAngledHexagon} {t u : Fin 3 → ℝ}

/-- The two copies of a pants homeomorphism descend if they respect the
cuff identifications. -/
private def descendMap (e : Pants H ≃ₜ Pants K)
    (he : ∀ i x, incl K u false (e (cuffParam H i x)) = incl K u true (e (paired H t i x))) :
    Double H t → Double K u :=
  lift (fun p => incl K u p.1 (e p.2)) he

private theorem descendMap_continuous (e : Pants H ≃ₜ Pants K)
    (he : ∀ i x, incl K u false (e (cuffParam H i x)) = incl K u true (e (paired H t i x))) :
    Continuous (descendMap e he) :=
  lift_continuous ((proj_quotient K u).continuous.comp
    (continuous_fst.prodMk (e.continuous.comp continuous_snd))) he

private theorem descendMap_leftInverse (e : Pants H ≃ₜ Pants K)
    (he : ∀ i x, incl K u false (e (cuffParam H i x)) = incl K u true (e (paired H t i x)))
    (he' : ∀ j x, incl H t false (e.symm (cuffParam K j x)) =
      incl H t true (e.symm (paired K u j x))) :
    Function.LeftInverse (descendMap e.symm he') (descendMap e he) := by
  intro z
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient H t).surjective z
  change incl H t b (e.symm (e p)) = incl H t b p
  rw [e.symm_apply_apply]

/-- Compatible maps in both directions give a homeomorphism of the
sewn doubles, with the same map on each outer pants copy. -/
@[no_expose] def descend (e : Pants H ≃ₜ Pants K)
    (he : ∀ i x, incl K u false (e (cuffParam H i x)) = incl K u true (e (paired H t i x)))
    (he' : ∀ j x, incl H t false (e.symm (cuffParam K j x)) =
      incl H t true (e.symm (paired K u j x))) : Double H t ≃ₜ Double K u where
  toEquiv := ⟨descendMap e he, descendMap e.symm he',
    descendMap_leftInverse e he he', descendMap_leftInverse e.symm he' he⟩
  continuous_toFun := descendMap_continuous e he
  continuous_invFun := descendMap_continuous e.symm he'

theorem descend_incl (e : Pants H ≃ₜ Pants K)
    (he : ∀ i x, incl K u false (e (cuffParam H i x)) = incl K u true (e (paired H t i x)))
    (he' : ∀ j x, incl H t false (e.symm (cuffParam K j x)) =
      incl H t true (e.symm (paired K u j x)))
    (b : Bool) (p : Pants H) :
    descend e he he' (incl H t b p) = incl K u b (e p) := by
  unfold descend descendMap
  rfl

end Bolza.ThetaFamily.Symmetry.DoubleDescent
