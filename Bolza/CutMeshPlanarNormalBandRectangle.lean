/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandCoordinates
public import Bolza.CutMeshPlanarNormalDiskChambers
public import Bolza.CutMeshPlanarNormalLatitude
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandRectangle

open Set Metric Topology
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalBandCoordinates
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLatitude

private theorem secantHeight_injective {p q : ℂ} (hpq : p ≠ q) :
    Function.Injective (secantHeight p q) := by
  intro t s h
  have hd : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm)
  exact add_right_cancel (mul_left_cancel₀ hd h)

private theorem secantHeight_continuous (p q : ℂ) : Continuous (secantHeight p q) :=
  continuous_const.mul (continuous_id.add continuous_const)

/-- A nondegenerate closed band is a closed rectangle. The first coordinate
is the exact secant level and the second coordinate marks the two circular
rim arcs by its endpoints. -/
theorem exists_band_rectangle (p q : ℂ) (r : ℝ) (hr : 0 < r)
    (hsecant : ∀ t ∈ Icc (-r) r, ∃ z ∈ ball (0 : ℂ) 1, chordSide p q z = t) :
    ∃ H : (↥(Icc (-r) r) × unitInterval) ≃ₜ ↥(closedBand p q r),
      ∀ t u, chordSide p q (H (t, u)).val = t.val ∧
        ((H (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1) := by
  have hpq : p ≠ q := by
    intro h
    subst q
    obtain ⟨z, _, hz⟩ := hsecant r ⟨by linarith only [hr], le_rfl⟩
    exact hr.ne' (by simpa [chordSide] using hz.symm)
  let R := secantTurn p q hpq
  let I := ↥(Icc (-r) r)
  let y (t : I) := secantHeight p q t.val
  have hy (t : I) : y t ^ 2 < 1 := by
    obtain ⟨z, hz, ht⟩ := hsecant t.val t.property
    have hi := secantHeight_square_lt_one hpq hz
    rwa [ht] at hi
  let G (x : I × unitInterval) : ℂ := R.symm (latitudePoint (y x.1) x.2)
  have hGrot (x : I × unitInterval) : R (G x) = latitudePoint (y x.1) x.2 := R.apply_symm_apply _
  have hGlevel (x : I × unitInterval) : chordSide p q (G x) = x.1.val := by
    apply secantHeight_injective hpq
    exact (secantTurn_im hpq (G x)).symm.trans
      ((congrArg Complex.im (hGrot x)).trans (latitudePoint_im (y x.1) x.2))
  have hGnorm (x : I × unitInterval) : ‖G x‖ = ‖latitudePoint (y x.1) x.2‖ :=
    (secantTurn_norm hpq (G x)).symm.trans (congrArg norm (hGrot x))
  let F (x : I × unitInterval) : ↥(closedBand p q r) := ⟨G x, by
    refine ⟨mem_closedBall_zero_iff.mpr ((hGnorm x).trans_le
      (mem_closedBall_zero_iff.mp (latitudePoint_mem_closedBall (hy x.1) x.2))), ?_⟩
    change |chordSide p q (G x)| ≤ r
    rw [hGlevel]
    exact abs_le.mpr x.1.property⟩
  have hFinj : Function.Injective F := by
    rintro ⟨t, u⟩ ⟨s, v⟩ h
    have he : G (t, u) = G (s, v) := congrArg Subtype.val h
    have ht : t = s := Subtype.ext ((hGlevel (t, u)).symm.trans ((congrArg (chordSide p q) he).trans (hGlevel (s, v))))
    subst s
    have hu : latitudePoint (y t) u = latitudePoint (y t) v :=
      (hGrot (t, u)).symm.trans ((congrArg R he).trans (hGrot (t, v)))
    exact congrArg (Prod.mk t) (latitudePoint_injective (hy t) hu)
  have hFsurj : Function.Surjective F := by
    intro z
    have hz : |chordSide p q z.val| ≤ r := z.property.2
    let t : I := ⟨chordSide p q z.val, abs_le.mp hz⟩
    have hRz : R z.val ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr
      ((secantTurn_norm hpq z.val).trans_le (mem_closedBall_zero_iff.mp z.property.1))
    obtain ⟨u, hu⟩ := exists_latitudePoint (hy t) hRz (secantTurn_im hpq z.val)
    refine ⟨(t, u), Subtype.ext ?_⟩
    change R.symm (latitudePoint (y t) u) = z.val
    rw [hu, R.symm_apply_apply]
  have hyc : Continuous y := (secantHeight_continuous p q).comp continuous_subtypeVal
  have hGcont : Continuous G := R.symm.continuous.comp
    (latitudePoint_continuous.comp ((hyc.comp continuous_fst).prodMk continuous_snd))
  letI intervalCompact : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let H := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFinj, hFsurj⟩) (hGcont.subtype_mk _)
  refine ⟨H, fun t u => ⟨hGlevel (t, u), ?_⟩⟩
  change G (t, u) ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1
  rw [mem_sphere_zero_iff_norm, hGnorm, ← mem_sphere_zero_iff_norm]
  exact latitudePoint_mem_sphere_iff (hy t) u

end Bolza.CutMeshPlanarNormalBandRectangle
