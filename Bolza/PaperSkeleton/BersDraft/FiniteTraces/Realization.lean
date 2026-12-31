/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.SimpleGeodesics

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization

open Set Model Geodesics ClosedGeodesics ClosedGeodesicsLoops
open Straightening.AxisTranslations Straightening.Simplicity
open scoped UpperHalfPlane Topology

/-- Two lifts of the same loop differ by a deck motion, so their endpoint
motions are conjugate. -/
theorem represents_isConj {X : Surface} {x : X.carrier} (q : Path x x)
    {g h : X.group} (hg : Represents X g q) (hh : Represents X h q) : IsConj g h := by
  obtain ⟨G, hG, hg₁⟩ := hg
  obtain ⟨H, hH, hh₁⟩ := hh
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X (G 0) (H 0)).mp
    ((congrFun hG 0).trans (congrFun hH 0).symm)
  let e : ℍ ≃ᵢ ℍ := k
  have he : (e ∘ G) = (H : unitInterval → ℍ) :=
    (projection_covering X).eq_of_comp_eq (e.continuous.comp G.continuous) H.continuous
      (funext fun t => (projection_invariant X k (G t)).trans
        ((congrFun hG t).trans (congrFun hH t).symm)) 0 hk
  have hkg : k * g = h * k := by
    apply deck_eval_injective X (G 0)
    change e ((g : ℍ ≃ᵢ ℍ) (G 0)) = (h : ℍ ≃ᵢ ℍ) (e (G 0))
    change e (G 0) = H 0 at hk
    rw [← hg₁, hk, ← hh₁]
    exact congrFun he 1
  refine isConj_iff.mpr ⟨k, ?_⟩
  rw [hkg]
  group

/-- The intrinsic trace is the range of one full period, independently of
the use of a real periodic extension or a based path. -/
theorem path_range_eq_periodic_range {X : Surface} (c : SimpleGeodesic X) :
    range c.path = range c.periodicExtension := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨(t : ℝ), c.agrees t⟩
  · rw [periodic_range_eq_image_Ico _ c.periodic 0]
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ≤ 1 := by simpa only [zero_add] using ht.2.le
    exact ⟨⟨t, ht.1, ht'⟩, (c.agrees _).symm⟩

end Bolza.PaperSkeleton.BersDraft.FiniteTraces.Realization
