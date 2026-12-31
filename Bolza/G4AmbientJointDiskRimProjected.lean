/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimProduced
public import Bolza.G4AmbientJointDiskDescent

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimProjected

open Set Topology PaperSkeleton.Model
open G4AnnulusMarkedDiskPosition (MarkedDisk)
open G4AmbientJointDiskDescent (exists_projected_disk_of_enclosing_rim)
open G4AmbientJointDiskRimProduced (exists_enclosing_rim)
open G4TorusSidesReturnRegion (ReturnRegion)

/-- The innermost return has one jointly marked disk in the native
surface. The full moving mark is a crosscut, the full fixed mark lies
on a crosscut, and the two original contacts are distinct and interior. -/
theorem exists_projected_joint_disk {X : Surface} {π : ℂ → X.carrier}
    (hπ : Continuous π) (ho : IsOpenMap π) {ι κ : Type*}
    {F : ι → C(ℝ, ℂ)} {G : κ → C(ℝ, ℂ)} (E : ReturnRegion F G)
    (hiF : ∀ i, Function.Injective (F i)) (hiG : ∀ j, Function.Injective (G j))
    (hpreF : ∀ {K : Set ℂ}, IsCompact K → IsCompact (F E.i ⁻¹' K))
    (hpreG : ∀ {K : Set ℂ}, IsCompact K → IsCompact (G E.j ⁻¹' K))
    {U : Set ℂ} (hU : IsOpen U) (hAU : E.region ⊆ U) (hi : InjOn π U)
    {L M : Set X.carrier}
    (hU₁ : ∀ z ∈ U, π z ∈ L ↔ z ∈ range (F E.i))
    (hU₂ : ∀ z ∈ U, π z ∈ M ↔ z ∈ range (G E.j))
    (hL : π ⁻¹' L ∩ E.region = F E.i '' uIcc E.s E.t)
    (hM : π ⁻¹' M ∩ E.region = G E.j '' uIcc E.u E.v)
    (hfin : (L ∩ M).Finite) :
    ∃ B : Set X.carrier, Nonempty (MarkedDisk (X := X) L M B) ∧
      π (F E.i E.s) ∈ (L ∩ M) ∩ interior B ∧
      π (F E.i E.t) ∈ (L ∩ M) ∩ interior B ∧ π (F E.i E.s) ≠ π (F E.i E.t) := by
  obtain ⟨J, hJ, hin, hout, hf, hg⟩ :=
    exists_enclosing_rim E hiF hiG hpreF hpreG hU hAU hi hU₁ hU₂ hL hM hfin
  exact exists_projected_disk_of_enclosing_rim hπ ho E (hiF E.i) (hiG E.j)
    hpreF hpreG hi hU₁ hU₂ hL hM hJ hin hout hf hg

end Bolza.G4AmbientJointDiskRimProjected
