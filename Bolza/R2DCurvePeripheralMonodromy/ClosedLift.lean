/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2CCyclicCoverIdentification.Covering
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
noncomputable section

namespace Bolza.R2DCurvePeripheralMonodromy.ClosedLift

open Bolza.R2CCyclicCoverIdentification.Base
open Bolza.R2CCyclicCoverIdentification.Covering
open CategoryTheory

abbrev projectionMap : C(Z, U) := ⟨projection, projection_continuous⟩

/-- A based loop fixes a given point of the fibre exactly when it belongs to the
range of the pointed fundamental group homomorphism of the cyclic projection. -/
theorem fixed_iff_mem_range (z : Z) {x : U} (hz : projection z = x)
    (γ : FundamentalGroup U x) :
    projection_isCoveringMap.monodromyPerm x γ ⟨z, hz⟩ = ⟨z, hz⟩ ↔
      γ ∈ (FundamentalGroup.mapOfEq projectionMap hz).range := by
  subst x
  let e : projection ⁻¹' ({projection z} : Set U) := ⟨z, rfl⟩
  change projection_isCoveringMap.monodromy γ.asHom e = e ↔ _
  constructor
  · intro h
    have ht : z = (projection_isCoveringMap.monodromy γ.asHom e).val :=
      (congrArg Subtype.val h).symm
    let Γ := projection_isCoveringMap.liftPathQuotient γ.asHom e
    refine ⟨FundamentalGroup.fromPath (Γ.cast rfl ht), ?_⟩
    apply End.ext
    rw [FundamentalGroup.mapOfEq_apply]
    change (((Γ.cast rfl ht).map projectionMap).cast rfl rfl) = γ.asHom
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.map_cast]
    have hsource : projection e.val = projection z := rfl
    have htarget : projection (projection_isCoveringMap.monodromy γ.asHom e).val = projection z :=
      (projection_isCoveringMap.monodromy γ.asHom e).property
    have hmap : Γ.map projectionMap = Path.Homotopic.Quotient.cast γ.asHom hsource htarget :=
      projection_isCoveringMap.map_liftPathQuotient γ.asHom e
    rw [hmap]
    have hsourceBack : projection z = projection e.val := rfl
    have htargetBack : projection z = projection (projection_isCoveringMap.monodromy γ.asHom e).val :=
      congrArg projection ht
    exact (Path.Homotopic.Quotient.cast_cast γ.asHom hsource htarget hsourceBack htargetBack).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl γ.asHom)
  · rintro ⟨Γ, rfl⟩
    rw [FundamentalGroup.mapOfEq_apply]
    change projection_isCoveringMap.monodromy
      ((Path.Homotopic.Quotient.map Γ.asHom projectionMap).cast rfl rfl) e = e
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    exact projection_isCoveringMap.monodromy_map Γ.asHom

end Bolza.R2DCurvePeripheralMonodromy.ClosedLift
