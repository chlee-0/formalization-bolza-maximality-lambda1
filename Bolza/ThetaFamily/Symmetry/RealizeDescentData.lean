/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Double

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Symmetry.RealizeDescentData

open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Double

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ} {Y : Type*}

/-- Agreement on the cuff generators makes the two maps descend. -/
def descend (f : Bool → Pants H → Y)
    (hcross : ∀ p q, f false p = f true q ↔ Cross H t p q) : Double H t → Y :=
  lift (fun x => f x.1 x.2) (fun i s => (hcross _ _).mpr ⟨i, s, rfl, rfl⟩)

theorem descend_incl (f : Bool → Pants H → Y)
    (hcross : ∀ p q, f false p = f true q ↔ Cross H t p q)
    (b : Bool) (p : Pants H) :
    descend f hcross (incl H t b p) = f b p :=
  rfl

end Bolza.ThetaFamily.Symmetry.RealizeDescentData
