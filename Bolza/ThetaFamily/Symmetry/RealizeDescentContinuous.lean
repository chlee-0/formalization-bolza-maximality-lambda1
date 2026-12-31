/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Symmetry.RealizeDescentData
import Mathlib.Topology.Clopen
import Mathlib.Topology.Piecewise

@[expose] public section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Symmetry.RealizeDescentContinuous

open Set Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Double ThetaFamily.Symmetry.RealizeDescentData

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ} {Y : Type*} [TopologicalSpace Y]

private theorem continuous_on_representatives (f : Bool → Pants H → Y)
    (hf : ∀ b, Continuous (f b)) : Continuous (fun x : Bool × Pants H => f x.1 x.2) := by
  have hb : IsClopen {x : Bool × Pants H | x.1 = true} :=
    (show IsClopen ({true} : Set Bool) from ⟨isClosed_discrete _, isOpen_discrete _⟩).preimage
      continuous_fst
  have he : (fun x : Bool × Pants H => f x.1 x.2) =
      (fun x => if x.1 = true then f true x.2 else f false x.2) := by
    funext x
    obtain ⟨b, p⟩ := x
    cases b <;> simp
  rw [he]
  exact ((hf true).comp continuous_snd).if (by rw [hb.frontier_eq]; simp)
    ((hf false).comp continuous_snd)

/-- Continuity is checked on the two clopen components before taking the quotient. -/
theorem descend_continuous (f : Bool → Pants H → Y)
    (hcross : ∀ p q, f false p = f true q ↔ Cross H t p q)
    (hf : ∀ b, Continuous (f b)) : Continuous (descend f hcross) :=
  lift_continuous (continuous_on_representatives f hf)
    (fun i s => (hcross _ _).mpr ⟨i, s, rfl, rfl⟩)

end Bolza.ThetaFamily.Symmetry.RealizeDescentContinuous
