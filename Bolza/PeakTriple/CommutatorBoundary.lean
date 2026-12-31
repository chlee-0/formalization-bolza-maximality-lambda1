/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.BoundaryWalk
public import Bolza.HyperellipticQuotientG9SeparatorBasedAxis
public import Bolza.HyperellipticQuotientG9SeparatorExterior
public import Bolza.PaperSkeleton.BersDraft.FiniteTraces

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.CommutatorBoundary

open scoped UpperHalfPlane
open Set Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.PaperSkeleton.ClosedGeodesics Bolza.PaperSkeleton.ClosedGeodesicsHomotopy
open Bolza.PaperSkeleton.Straightening.Carriers
open Bolza.PaperSkeleton.BersDraft.FiniteTraces
open Bolza.PaperSkeleton.BersDraft.FiniteTraces.Conjugacy
open Bolza.PaperSkeleton.BersDraft.FiniteTraces.Orientation
open Bolza.HyperellipticQuotientG9SeparatorBasedAxis
open Bolza.HyperellipticQuotientG9SeparatorDeckCommutator
open Bolza.HyperellipticQuotientG9SeparatorExterior

private theorem reverse_rep {X : Surface} {g : X.group} {x : X.carrier} {p : Path x x}
    (hp : Represents X g p) : Represents X g⁻¹ p.symm := by
  obtain ⟨G, hG, hend⟩ := hp
  refine ⟨⟨fun t => G (unitInterval.symm t), G.continuous.comp unitInterval.continuous_symm⟩,
    funext (fun t => congrFun hG (unitInterval.symm t)), ?_⟩
  change G (unitInterval.symm 1) = (g : ℍ ≃ᵢ ℍ).symm (G (unitInterval.symm 0))
  rw [unitInterval.symm_one, unitInterval.symm_zero, hend, IsometryEquiv.symm_apply_apply]

/-- The selected commutator axis projects to the actual cuff, for either
orientation of the exterior annulus. The deck elements are based at the
same lift of the crossing point. -/
theorem projected_commutator_axis {X : Surface} {x : X.carrier} {z : ℍ}
    {g k : X.group} (a b : Path x x) (ha : BasedLift a z g) (hb : BasedLift b z k)
    (η : SimpleGeodesic X)
    (hη : FreeHomotopic X (BoundaryWalk.walk a b a.symm b.symm) η.path ∨
      FreeHomotopic X (BoundaryWalk.walk a b a.symm b.symm) η.path.symm) :
    X.projection '' carrier (g * k * g⁻¹ * k⁻¹) = range η.path := by
  let m := g * k * g⁻¹ * k⁻¹
  have hm : Represents X m (BoundaryWalk.walk a b a.symm b.symm) :=
    (((ha.trans hb).trans ha.symm).trans hb.symm).represents
  rcases hη with hη | hη
  · have hrep := represents_of_freeHomotopic X m _ η.path hm hη
    exact ((trace_eq_classTrace η hrep).trans (classTrace_mk X m)).symm
  · have hrep := reverse_rep (represents_of_freeHomotopic X m _ η.path.symm hm hη)
    rw [Path.symm_symm] at hrep
    exact ((trace_eq_classTrace η hrep).trans
      ((classTrace_mk X m⁻¹).trans (congrArg (fun J => X.projection '' J) (carrier_inv m)))).symm

/-- A marked four-edge neighborhood and its exterior annulus identify
the geodesic boundary's lift with the based commutator carrier. -/
theorem boundary_axis_of_spine_and_exterior {X : Surface} {x : X.carrier} {z : ℍ}
    {g k : X.group} (a b : Path x x) (ha : BasedLift a z g) (hb : BasedLift b z k)
    {N : Set X.carrier} {p₀ p₁ p₂ p₃ : N}
    (u : Path p₀ p₁) (v : Path p₁ p₂) (w : Path p₂ p₃) (q : Path p₃ p₀)
    (H : C(unitInterval × N, X.carrier)) (h₀ : ∀ s : N, H (0, s) = s.val)
    (hu : ∀ t, H (1, u t) = a t) (hv : ∀ t, H (1, v t) = b t)
    (hw : ∀ t, H (1, w t) = a.symm t) (hq : ∀ t, H (1, q t) = b.symm t)
    (η : SimpleGeodesic X) {A : Set X.carrier} (E : unitInterval × UnitAddCircle ≃ₜ A) :
    let p := (BoundaryWalk.walk u v w q).map continuous_subtypeVal
    ∀ (hp : range p ⊆ A) (hη : range η.path ⊆ A),
      (∀ t : unitInterval, (E.symm ⟨p t, hp (mem_range_self t)⟩).1 = 0) →
      (∀ t : unitInterval, (E.symm ⟨η.path t, hη (mem_range_self t)⟩).1 = 1) →
      InjOn p {t : unitInterval | (t : ℝ) < 1} → InjOn η.path {t : unitInterval | (t : ℝ) < 1} →
      X.projection '' carrier (g * k * g⁻¹ * k⁻¹) = range η.path := by
  dsimp only
  intro hp hη hbank₀ hbank₁ hpi hηi
  have hcore := BoundaryWalk.freeHomotopic_commutator u v w q a b H h₀ hu hv hw hq
  apply projected_commutator_axis a b ha hb η
  rcases annular_boundaries_unoriented E _ η.path hp hη hbank₀ hbank₁ hpi hηi with hf | hf
  · exact Or.inl (hcore.symm.trans hf)
  · exact Or.inr (hcore.symm.trans hf)

end Bolza.PeakTriple.CommutatorBoundary
