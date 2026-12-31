/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientBridgeLift
public import Bolza.PaperSkeleton.Straightening.CrosscutLift
import all Bolza.G4AmbientBridgeLift
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientBridgeNativeTrace

open Set Topology
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.ClosedGeodesics
open Bolza.PaperSkeleton.Straightening.CrosscutLift
open Bolza.PaperSkeleton.Straightening.Simplicity (periodic_range_eq_image_Ico)
open Bolza.G4AmbientBridgeCylinder
open Bolza.G4AmbientBridgeLift (essential_cylinder_path)
open scoped UpperHalfPlane

/-- Retain the whole native lift as well as one period in the cylinder.
This keeps the projected loop and the deck generator available for testing
all other lifts against the annulus. -/
theorem exists_native_loop {X : Surface} {g : X.group} (a : AxisData X g)
    {x : X.carrier} (q : Path x x) (hrep : Represents X g q)
    (hq : InjOn q {t : unitInterval | (t : ℝ) < 1}) :
    ∃ (G : C(ℝ, ℍ)) (z : Cylinder) (Q : Path z z),
      (∀ t : unitInterval, X.projection (G (t : ℝ)) = q t) ∧
      (∀ t : ℝ, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) ∧
      cylinderProjection a ∘ Q = q ∧
      InjOn Q {t : unitInterval | (t : ℝ) < 1} ∧
      ¬ Q.Homotopic (Path.refl z) ∧
      range (cylinderPoint a ∘ G) = range Q := by
  obtain ⟨G, hpr, hG⟩ := exists_equivariant_lift q hrep
  let P : C(unitInterval, ℍ) := ⟨fun t => G (t : ℝ), G.continuous.comp continuous_subtypeVal⟩
  have hend : P 1 = (g : ℍ ≃ᵢ ℍ) (P 0) := by
    change G 1 = (g : ℍ ≃ᵢ ℍ) (G 0)
    simpa only [zero_add] using hG 0
  let z := cylinderPoint a (P 0)
  let Q : Path z z := ⟨⟨fun t => cylinderPoint a (P t),
    (cylinderPoint_openQuotient a).continuous.comp P.continuous⟩, rfl,
    ((cylinderPoint_fibres a _ _).mpr ⟨1, by simpa only [zpow_one] using hend⟩).symm⟩
  have hp : cylinderProjection a ∘ Q = q :=
    funext fun t => (cylinderProjection_point a (P t)).trans (hpr t)
  refine ⟨G, z, Q, hpr, hG, hp, ?_, essential_cylinder_path a P hend Q (fun _ => rfl), ?_⟩
  · intro s hs t ht h
    exact hq hs ht ((congrFun hp s).symm.trans ((congrArg (cylinderProjection a) h).trans (congrFun hp t)))
  · have hper : Function.Periodic (cylinderPoint a ∘ G) 1 := by
      intro t
      change cylinderPoint a (G (t + 1)) = cylinderPoint a (G t)
      exact ((cylinderPoint_fibres a _ _).mpr ⟨1, by simpa only [zpow_one] using hG t⟩).symm
    apply Subset.antisymm
    · rw [periodic_range_eq_image_Ico _ hper 0]
      rintro _ ⟨t, ht, rfl⟩
      have ht' : t ≤ 1 := by simpa only [zero_add] using ht.2.le
      exact ⟨⟨t, ht.1, ht'⟩, rfl⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨(t : ℝ), rfl⟩

end Bolza.G4AmbientBridgeNativeTrace
