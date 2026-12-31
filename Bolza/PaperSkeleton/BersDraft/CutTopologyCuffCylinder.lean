/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Geodesics
public import Bolza.ThinPartFermiQuotient
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder

open Set Topology Model Geodesics

abbrev Radial := Ioo (-2 : ℝ) 2

def center : Radial := ⟨0, by norm_num [Radial, mem_Ioo]⟩

/-- Disjoint open two-sided collars on the supplied geodesic traces. -/
structure CuffCollars {X : Surface} (c : Fin 3 → SimpleGeodesic X) where
  tube : Fin 3 → Set X.carrier
  chart : ∀ i, (Radial × UnitAddCircle) ≃ₜ tube i
  openTube : ∀ i, IsOpen (tube i)
  disjointTube : Pairwise (fun i j => Disjoint (tube i) (tube j))
  coreTrace : ∀ i, range (fun θ : UnitAddCircle => (chart i (center, θ)).val) = range (c i).path

def angularQuotient (u : Radial × ℝ) : Radial × UnitAddCircle := (u.1, u.2)

private theorem angularQuotient_openQuotient : IsOpenQuotientMap angularQuotient :=
  IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk

theorem angularQuotient_surjective : Function.Surjective angularQuotient :=
  angularQuotient_openQuotient.surjective

theorem angularQuotient_eq_iff (u v : Radial × ℝ) :
    angularQuotient u = angularQuotient v ↔ u.1 = v.1 ∧ ∃ n : ℤ, v.2 = u.2 + (n : ℝ) := by
  change (u.1, (u.2 : UnitAddCircle)) = (v.1, (v.2 : UnitAddCircle)) ↔ _
  rw [Prod.mk.injEq, ThinPartFermiQuotient.circle_eq_iff]

/-- Descend an open strip map through its integer angular identifications. -/
theorem exists_cylinder_embedding {Y : Type*} [TopologicalSpace Y] (f : Radial × ℝ → Y)
    (hc : Continuous f) (ho : IsOpenMap f)
    (hf : ∀ u v, f u = f v ↔ angularQuotient u = angularQuotient v) :
    ∃ F : Radial × UnitAddCircle → Y,
      IsOpenEmbedding F ∧ ∀ u, F (angularQuotient u) = f u := by
  let F := fun w => f (angularQuotient_surjective w).choose
  have hF (u : Radial × ℝ) : F (angularQuotient u) = f u :=
    (hf _ _).mpr (angularQuotient_surjective (angularQuotient u)).choose_spec
  have hcomp : F ∘ angularQuotient = f := funext hF
  have hinj : Function.Injective F := by
    intro x y he
    obtain ⟨u, rfl⟩ := angularQuotient_surjective x
    obtain ⟨v, rfl⟩ := angularQuotient_surjective y
    exact (hf u v).mp ((hF u).symm.trans (he.trans (hF v)))
  have hc' : Continuous (F ∘ angularQuotient) := hcomp.symm ▸ hc
  have ho' : IsOpenMap (F ∘ angularQuotient) := hcomp.symm ▸ ho
  have hcont := angularQuotient_openQuotient.continuous_comp_iff.mp hc'
  have hopen := angularQuotient_openQuotient.isOpenMap_iff.mpr ho'
  exact ⟨F, IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen, hF⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder
