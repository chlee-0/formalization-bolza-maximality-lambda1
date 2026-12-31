/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.TorusOneHoledCut
import Bolza.TorusSideHandlePlacement
import Bolza.TorusSideHandleWinding
import Bolza.HyperellipticQuotientEdgeCapComponents

noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleAssembly

open Set PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsHomotopy
open PaperSkeleton.BersDraft.HighSystoleSeparating
open scoped Topology

/-- The topological seed in the actual open side of each separator. -/
def SideLoopExistence : Prop :=
  ∀ (X : GenusTwo) (ξ : SimpleGeodesic X.val), Separating (X := X) ξ →
    ∀ x ∈ (range ξ.path)ᶜ, ∃ (y : X.val.carrier) (p : Path y y),
      range p ⊆ connectedComponentIn (range ξ.path)ᶜ x ∧
      InjOn p {t : unitInterval | (t : ℝ) < 1} ∧ ¬ p.Homotopic (Path.refl y) ∧
      ¬ (FreeHomotopic X.val p ξ.path ∨ FreeHomotopic X.val p ξ.path.symm)

/-- A relative circle map detecting the embedded loop gives its essential
and nonperipheral classes on the original surface. -/
theorem sideLoopExistence_of_windingWitness
    (hwinding : ∀ (X : GenusTwo) (ξ : SimpleGeodesic X.val), Separating (X := X) ξ →
      ∀ x ∈ (range ξ.path)ᶜ,
        let U := connectedComponentIn (range ξ.path)ᶜ x
        ∃ (y : X.val.carrier) (p : Path y y) (F : C(X.val.carrier, UnitAddCircle))
          (Q : C(unitInterval, ℝ)),
          range p ⊆ U ∧ InjOn p {t : unitInterval | (t : ℝ) < 1} ∧
          (∀ z ∉ U, F z = 0) ∧ (∀ t, (Q t : UnitAddCircle) = F (p t)) ∧ Q 1 = Q 0 + 1) :
    SideLoopExistence := by
  intro X ξ hsep x hx
  obtain ⟨y, p, F, Q, hp, hs, hF, hQ, hdegree⟩ := hwinding X ξ hsep x hx
  have hξ (t : unitInterval) : F (ξ.path t) = 0 :=
    hF _ fun ht => connectedComponentIn_subset _ _ ht (mem_range_self t)
  obtain ⟨he, hn⟩ :=
    TorusSideHandleWinding.essential_nonperipheral_of_unit_winding p ξ.path F Q hQ hdegree hξ
  exact ⟨y, p, hp, hs, he, hn⟩

private theorem geodesic_at_side (hloop : SideLoopExistence) (X : GenusTwo)
    (ξ : SimpleGeodesic X.val) (hsep : Separating (X := X) ξ) {x : X.val.carrier}
    (hx : x ∈ (range ξ.path)ᶜ) :
    ∃ α : SimpleGeodesic X.val,
      range α.path ⊆ connectedComponentIn (range ξ.path)ᶜ α.base ∧
      connectedComponentIn (range ξ.path)ᶜ x = connectedComponentIn (range ξ.path)ᶜ α.base := by
  obtain ⟨y, p, hp, hs, he, hne⟩ := hloop X ξ hsep x hx
  obtain ⟨α, _, hα⟩ := TorusSideHandlePlacement.straighten_in_side ξ p hp he hs hne
  have hbase := connectedComponentIn_eq (hα ⟨0, α.path.source⟩)
  exact ⟨α, hbase ▸ hα, hbase⟩

/-- Tighten the two seeds in their respective open components to supply the
original side-interior input. -/
theorem sideInteriorNonempty_of_upstream (hloop : SideLoopExistence) :
    TorusOneHoledCut.SideInteriorNonempty := by
  intro X ξ hsep
  obtain ⟨x, y, hx, hy, hxy, _⟩ :=
    HyperellipticQuotientEdgeCapComponents.exists_two_cuff_components ξ hsep
  obtain ⟨α, hα, hxα⟩ := geodesic_at_side hloop X ξ hsep hx
  obtain ⟨γ, hγ, hyγ⟩ := geodesic_at_side hloop X ξ hsep hy
  exact ⟨α, γ, hα, hγ, fun h => hxy (hxα.trans (h.symm.trans hyγ.symm))⟩

end Bolza.TorusSideHandleAssembly
