/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusOneHoledTrial
public import Bolza.TorusSideHandleWalls
public import Bolza.TorusSideHandleLifts
public import Bolza.TorusSideHandleIdealLimits

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandlePlacement

open Set Filter PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesics
open PaperSkeleton.ClosedGeodesicsLoops PaperSkeleton.ClosedGeodesicsHomotopy
open PaperSkeleton.Straightening.Carriers PaperSkeleton.Straightening.CrosscutLift
open PaperSkeleton.Straightening.SimpleGeodesics
open PaperSkeleton.BersDraft.FiniteTraces.Realization
open PaperSkeleton.MetricPants.NativeSeamChambers PaperSkeleton.MetricPants.LiftedSupports
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon ThinPartNativeHalfspaces
open ThinPartUniformizingAction TorusSideHandleLifts TorusSideHandleIdealLimits
open scoped UpperHalfPlane Topology

variable {X : Surface}

private theorem vertical_mem_lifted_component (ξ : SimpleGeodesic X) (E : ℍ ≃ᵢ ℍ)
    (W : C(ℝ, ℍ)) (hW : ∀ t, X.projection (E (W t)) ∉ range ξ.path)
    (hbot : Tendsto (fun t => (W t : ℂ)) atBot (𝓝 0))
    (htop : Tendsto (fun t => (W t : ℂ)⁻¹) atTop (𝓝 0))
    {w : ℍ} (hw : w.re = 0) (havoid : X.projection (E w) ∉ range ξ.path) :
    w ∈ connectedComponentIn ((X.projection ∘ E) ⁻¹' (range ξ.path)ᶜ) (W 0) := by
  obtain ⟨L, hL⟩ := TorusSideHandleWalls.exists_walls ξ E
  have hz : W 0 ∈ (X.projection ∘ E) ⁻¹' (range ξ.path)ᶜ := hW 0
  have he := TorusSideHandleWalls.component_eq_sameSides ξ E L hL hz
  have hWrange : range W ⊆ (X.projection ∘ E) ⁻¹' (range ξ.path)ᶜ := by
    rintro v ⟨u, hu⟩
    rw [← hu]
    exact hW u
  have hWs (t : ℝ) : W t ∈ sameSides univ L (W 0) := by
    rw [← he]
    exact (isPreconnected_range W.continuous).subset_connectedComponentIn (mem_range_self 0)
      hWrange (mem_range_self t)
  have nonzero {v : ℍ} (hv : X.projection (E v) ∉ range ξ.path) (k : X.group) :
      affineScore (L k) (coordinates v) ≠ 0 := by
    intro hv₀
    apply hv
    change v ∈ (X.projection ∘ E) ⁻¹' range ξ.path
    rw [hL]
    exact mem_iUnion.mpr ⟨k, (carrier_iff_equation (L k) v).mpr hv₀⟩
  rw [he]
  refine ⟨mem_univ w, fun k => ?_⟩
  have h₀ := vertical_score_nonneg (L k) (W 0) W hbot htop
    (fun t => ((hWs t).2 k).le) w hw
  exact lt_of_le_of_ne h₀ (mul_ne_zero (nonzero (hW 0) k) (nonzero havoid k)).symm

/-- An already straightened, cuff-disjoint representative stays on the
side of the original loop. -/
theorem range_subset_side_of_freeHomotopic (ξ c : SimpleGeodesic X) {x y : X.carrier}
    (p : Path y y) (hp : range p ⊆ connectedComponentIn (range ξ.path)ᶜ x)
    (hh : FreeHomotopic X p c.path) (hd : Disjoint (range c.path) (range ξ.path)) :
    range c.path ⊆ connectedComponentIn (range ξ.path)ᶜ x := by
  obtain ⟨g, hg, _, hc, hlen⟩ := simpleGeodesic_class X c
  obtain ⟨a⟩ := axisData_nonempty X g hg.1
  have hpRep := represents_of_freeHomotopic X g c.path p hc hh.symm
  obtain ⟨G, hGproj, hG⟩ := exists_equivariant_lift p hpRep
  let E := nativeSL2 a.matrix
  let W : C(ℝ, ℍ) := ⟨fun t => E.symm (G t), E.symm.continuous.comp G.continuous⟩
  have hWproj (t : ℝ) : X.projection (E (W t)) ∈ range p := by
    change X.projection (E (E.symm (G t))) ∈ range p
    rw [E.apply_symm_apply]
    exact lift_projects_to_period p G hGproj hG t
  have hW (t : ℝ) : X.projection (E (W t)) ∉ range ξ.path :=
    connectedComponentIn_subset _ _ (hp (hWproj t))
  obtain ⟨hbot, htop⟩ := normalized_lift_limits a G hG
  have htrace : range c.path = X.projection '' carrier g :=
    (path_range_eq_periodic_range c).trans (simpleGeodesic_range_eq_projected_carrier c a hc hlen)
  intro u hu
  have hu' : u ∈ X.projection '' carrier g := htrace ▸ hu
  obtain ⟨v, hv, rfl⟩ := hu'
  have hv₀ : (E.symm v).re = 0 :=
    (mem_axisCarrier_iff a v).mp ((axisCarrier_eq_carrier a).symm ▸ hv)
  have hoff : X.projection (E (E.symm v)) ∉ range ξ.path := by
    rw [E.apply_symm_apply]
    exact disjoint_left.mp hd hu
  have hch := vertical_mem_lifted_component ξ E W hW hbot htop hv₀ hoff
  have hmem := TorusSideHandleWalls.projected_component_subset ξ E (hW 0)
    (mem_image_of_mem (X.projection ∘ E) hch)
  change X.projection (E (E.symm v)) ∈ _ at hmem
  rw [E.apply_symm_apply] at hmem
  rw [connectedComponentIn_eq (hp (hWproj 0))]
  exact hmem

/-- Tighten an essential embedded loop in the same open side of the
cuff, retaining its oriented free homotopy class. -/
theorem straighten_in_side (ξ : SimpleGeodesic X) {x y : X.carrier} (p : Path y y)
    (hp : range p ⊆ connectedComponentIn (range ξ.path)ᶜ x)
    (he : ¬ p.Homotopic (Path.refl y)) (hs : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hne : ¬ (FreeHomotopic X p ξ.path ∨ FreeHomotopic X p ξ.path.symm)) :
    ∃ c : SimpleGeodesic X, FreeHomotopic X p c.path ∧
      range c.path ⊆ connectedComponentIn (range ξ.path)ᶜ x := by
  have hd : Disjoint (range p) (range ξ.path) :=
    disjoint_left.mpr fun _ hz => connectedComponentIn_subset _ _ (hp hz)
  obtain ⟨c, hh, hc, _⟩ := TorusOneHoledTrial.straighten_disjoint X ξ p he hs hd hne
  exact ⟨c, hh, range_subset_side_of_freeHomotopic ξ c p hp hh hc⟩

end Bolza.TorusSideHandlePlacement
