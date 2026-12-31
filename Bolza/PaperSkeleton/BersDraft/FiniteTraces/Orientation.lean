/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.Carriers

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.FiniteTraces.Orientation

open Model ClosedGeodesics Straightening.Carriers
open scoped UpperHalfPlane

/-- Reversing the translation preserves its displacement function and hence
its carrier. For a nonidentity motion this is the same unoriented axis. -/
theorem carrier_inv {X : Surface} (g : X.group) : carrier g⁻¹ = carrier g := by
  let e : ℍ ≃ᵢ ℍ := g
  have hd (z : ℍ) : dist z (e.symm z) = dist z (e z) := calc
    _ = dist (e z) (e (e.symm z)) := (e.dist_eq _ _).symm
    _ = _ := by rw [e.apply_symm_apply, dist_comm]
  have hlen : translationLength X g⁻¹ = translationLength X g := by
    unfold translationLength
    exact congrArg (fun f : ℍ → ℝ => ⨅ z : ℍ, f z) (funext hd)
  ext z
  change dist z (e.symm z) = translationLength X g⁻¹ ↔
    dist z (e z) = translationLength X g
  rw [hd, hlen]

end Bolza.PaperSkeleton.BersDraft.FiniteTraces.Orientation
