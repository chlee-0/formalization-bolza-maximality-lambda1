/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskMinimumReturn
public import Bolza.G4AmbientJointDiskRimProjected
import Bolza.G4TorusSidesMinimumMarkedDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskMinimumDisk

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesicsHomotopy
open G4AnnulusMarkedDiskPosition (MarkedDisk)
open G4AmbientJointDiskMinimumReturn (exists_retained_return_at_positive_minimum)
open G4AmbientJointDiskRimProjected (exists_projected_joint_disk)
open G4TorusSidesContactMinimum (IsContactMinimum)
open G4TorusSidesDevelopedProjection (nativeProjection_continuous nativeProjection_open)
open G4TorusSidesMinimumMarkedDisk (marked_disk_interior_contacts_subsingleton)

/-- Supply the marked disk at a positive finite minimum by applying
the projected disk theorem to the actual retained proper lifts. -/
theorem exists_joint_disk_at_positive_minimum {X : Surface} {x : X.carrier}
    (p : Path x x) (ξ : SimpleGeodesic X) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hh : FreeHomotopic X p ξ.path) (hfin : (range p ∩ range ξ.path).Finite)
    (hmin : IsContactMinimum p (range ξ.path)) (hn : (range p ∩ range ξ.path).Nonempty) :
    ∃ (B : Set X.carrier) (_ : MarkedDisk (X := X) (range p) (range ξ.path) B),
      ∃ a b : X.carrier, a ∈ (range p ∩ range ξ.path) ∩ interior B ∧
        b ∈ (range p ∩ range ξ.path) ∩ interior B ∧ a ≠ b := by
  obtain ⟨e, L, M, E, U, hiL, hiM, hpreL, hpreM, hU, hEU, hfU, hUL, hUM, hbL, hbM⟩ :=
    exists_retained_return_at_positive_minimum p ξ hp hh hfin hmin hn
  obtain ⟨B, ⟨D⟩, ha, hb, hab⟩ :=
    exists_projected_joint_disk (X := X) (nativeProjection_continuous X e) (nativeProjection_open X e)
      E hiL hiM (fun {K} hK => hpreL K hK) (fun {K} hK => hpreM K hK)
      hU hEU hfU hUL hUM hbL hbM hfin
  exact ⟨B, D, _, _, ha, hb, hab⟩

/-- Two distinct interior contacts in the jointly marked disk
contradict the single-contact bound at a finite minimum. -/
theorem disjoint_at_finite_minimum {X : Surface} {x : X.carrier}
    (p : Path x x) (ξ : SimpleGeodesic X) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1})
    (hh : FreeHomotopic X p ξ.path) (hfin : (range p ∩ range ξ.path).Finite)
    (hmin : IsContactMinimum p (range ξ.path)) : Disjoint (range p) (range ξ.path) := by
  by_contra h
  obtain ⟨B, D, a, b, ha, hb, hab⟩ := exists_joint_disk_at_positive_minimum
    p ξ hp hh hfin hmin (not_disjoint_iff_nonempty_inter.mp h)
  exact hab (marked_disk_interior_contacts_subsingleton p D hfin hmin ha hb)

end Bolza.G4AmbientJointDiskMinimumDisk
