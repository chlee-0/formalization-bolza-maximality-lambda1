/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesReturnRegion
public import Bolza.G4TorusSidesMarkedDiskDescent
import Bolza.G4AmbientJointDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskDescent

open Set Topology TauCeti PaperSkeleton.Model
open G4TorusSidesReturnRegion (ReturnRegion)
open G4AnnulusMarkedDiskPosition (MarkedDisk)
open G4AmbientJointDisk (exists_joint_chart_of_rim)
open G4TorusSidesMarkedDiskDescent (exists_projected_marked_disk)

private theorem full_mark_in_enclosing_disk {Y : Type*} {π : ℂ → Y} {L : Set Y}
    {B U T : Set ℂ} (hBU : B ⊆ U) (hmark : ∀ z ∈ U, π z ∈ L ↔ z ∈ T) :
    π ⁻¹' L ∩ B = T ∩ B := by
  ext z
  exact ⟨fun hz => ⟨(hmark z (hBU hz.2)).mp hz.1, hz.2⟩,
    fun hz => ⟨(hmark z (hBU hz.2)).mpr hz.1, hz.2⟩⟩

/-- An enclosing rim with at most two hits per retained lift supplies
the marked disk for descent. Both original corners lie in the
interior, and projection preserves their distinction. -/
theorem exists_projected_disk_of_enclosing_rim {X : Surface} {π : ℂ → X.carrier}
    (hπ : Continuous π) (ho : IsOpenMap π) {ι κ : Type*}
    {F : ι → C(ℝ, ℂ)} {G : κ → C(ℝ, ℂ)} (E : ReturnRegion F G)
    (hiF : Function.Injective (F E.i)) (hiG : Function.Injective (G E.j))
    (hpreF : ∀ {K : Set ℂ}, IsCompact K → IsCompact (F E.i ⁻¹' K))
    (hpreG : ∀ {K : Set ℂ}, IsCompact K → IsCompact (G E.j ⁻¹' K))
    {U : Set ℂ} (hi : InjOn π U) {L M : Set X.carrier}
    (hU₁ : ∀ z ∈ U, π z ∈ L ↔ z ∈ range (F E.i))
    (hU₂ : ∀ z ∈ U, π z ∈ M ↔ z ∈ range (G E.j))
    (hL : π ⁻¹' L ∩ E.region = F E.i '' uIcc E.s E.t)
    (hM : π ⁻¹' M ∩ E.region = G E.j '' uIcc E.u E.v)
    {J : Set ℂ} (hJ : IsJordanCurve J)
    (hinner : E.region ⊆ interior (filledHull J)) (houter : filledHull J ⊆ U)
    (hboundF : ∃ p q : ℂ, range (F E.i) ∩ J ⊆ {p, q})
    (hboundG : ∃ p q : ℂ, range (G E.j) ∩ J ⊆ {p, q}) :
    ∃ B : Set X.carrier, Nonempty (MarkedDisk (X := X) L M B) ∧
      π (F E.i E.s) ∈ (L ∩ M) ∩ interior B ∧
      π (F E.i E.t) ∈ (L ∩ M) ∩ interior B ∧ π (F E.i E.s) ≠ π (F E.i E.t) := by
  have hstartL : F E.i E.s ∈ π ⁻¹' L ∩ E.region :=
    hL.symm.subset ⟨E.s, left_mem_uIcc, rfl⟩
  have hfinishL : F E.i E.t ∈ π ⁻¹' L ∩ E.region :=
    hL.symm.subset ⟨E.t, right_mem_uIcc, rfl⟩
  have hstartM : F E.i E.s ∈ π ⁻¹' M ∩ E.region :=
    hM.symm.subset ⟨E.u, left_mem_uIcc, E.start.symm⟩
  have hfinishM : F E.i E.t ∈ π ⁻¹' M ∩ E.region :=
    hM.symm.subset ⟨E.v, right_mem_uIcc, E.finish.symm⟩
  have hs := hinner hstartL.2
  have ht := hinner hfinishL.2
  obtain ⟨D, a, b, c, d, u, v, hu, hv, hF, hG⟩ := exists_joint_chart_of_rim hJ
    (F E.i) (G E.j) hiF hiG hpreF hpreG ⟨_, mem_range_self E.s, hs⟩
    ⟨G E.j E.u, mem_range_self E.u, E.start ▸ hs⟩ hboundF hboundG
  exact exists_projected_marked_disk hπ ho D (hi.mono houter) u v hu hv
    ((full_mark_in_enclosing_disk houter hU₁).trans hF)
    (((full_mark_in_enclosing_disk houter hU₂).trans hG).subset)
    ⟨⟨hstartL.1, hstartM.1⟩, hs⟩ ⟨⟨hfinishL.1, hfinishM.1⟩, ht⟩
    (fun he => E.distinct (hiF he))

end Bolza.G4AmbientJointDiskDescent
