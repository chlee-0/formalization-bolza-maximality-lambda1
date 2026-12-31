/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Reference
import Bolza.NativeRotationSectorComponents
import Bolza.NativeTempleTrialLift
import Bolza.T3NativeTrialMass

/-! The Temple trial triple in the original Bolza form domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.HLineTrial

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)

/-- The native H¹ lift of the sixteen-term Temple trial. -/
abbrev trial : Fin 3 → Reference.H1 G A :=
  NativeMemberUnionTemple.raw5 G A

/-- The upper Rayleigh bound for the trial,
written after multiplying by the total native mass. -/
def TrialRayleighBound : Prop :=
  (∑ i, Reference.energy G A (trial G A i) (trial G A i)) ≤
    (38388872818 / 10000000000 : ℝ) *
      (∑ i, Reference.mass G A (trial G A i) (trial G A i))

theorem trial_covariant : NativeRotationSector.RhoCovariant G A (trial G A) := by
  apply NativeRotationSector.covariant_of_component G A
    (Finset.univ : Finset (Fin 16)) ThinPartVertexNamedTrial.realCoef
    ThinPartVertexNamedTrial.a ThinPartVertexNamedTrial.b ThinPartVertexNamedTrial.c
    ThinPartVertexNamedTrial.d 1 (trial G A)
  intro i
  filter_upwards [NativeMemberUnionTemple.raw5_value G A i] with p hp
  simpa only [one_mul] using hp

theorem trial_mem_sector (i : Fin 3) : trial G A i ∈ NativeRotationSector.rhoSector G A :=
  NativeRotationSector.mem_of_covariant G A (trial G A) (trial_covariant G A) i

theorem trial_mean_zero (i : Fin 3) :
    (∫ p, Reference.value G A (trial G A i) p ∂BolzaSpectralInput.nativeVolume G) = 0 :=
  NativeRotationSector.covariant_integral_zero G A (trial G A) (trial_covariant G A) i

private theorem mass_eq_norm_sq (u : Reference.H1 G A) :
    Reference.mass G A u u = ‖Reference.value G A u‖ ^ 2 := by
  change inner ℝ (Reference.value G A u) (Reference.value G A u) = _
  exact real_inner_self_eq_norm_sq _

private theorem first_component_mass_pos :
    0 < Reference.mass G A (trial G A 0) (trial G A 0) :=
  T3NativeTrialMass.mass_pos G A (Finset.univ : Finset (Fin 16)) ThinPartVertexNamedTrial.realCoef
    ThinPartVertexNamedTrial.a ThinPartVertexNamedTrial.b ThinPartVertexNamedTrial.c
    ThinPartVertexNamedTrial.d 0 (trial G A 0) (NativeMemberUnionTemple.raw5_value G A 0)
    GluedCurve.infinity NativeTempleTable.temple_hp0

theorem trial_mass_pos : 0 < ∑ i, Reference.mass G A (trial G A i) (trial G A i) := by
  refine (first_component_mass_pos G A).trans_le
    (Finset.single_le_sum (f := fun i : Fin 3 => Reference.mass G A (trial G A i) (trial G A i))
      (fun i _ => ?_) (Finset.mem_univ (0 : Fin 3)))
  rw [mass_eq_norm_sq]
  exact sq_nonneg _

/-- The bound on the total energy over total mass supplies a component
with strict Rayleigh bound. -/
theorem exists_low_trial (h : TrialRayleighBound G A) :
    ∃ i : Fin 3, Reference.energy G A (trial G A i) (trial G A i) <
      BolzaSpectralInput.cutoff * ‖Reference.value G A (trial G A i)‖ ^ 2 := by
  by_contra hn
  have hsum :
      (∑ i : Fin 3, BolzaSpectralInput.cutoff * ‖Reference.value G A (trial G A i)‖ ^ 2) ≤
        ∑ i, Reference.energy G A (trial G A i) (trial G A i) :=
    Finset.sum_le_sum (fun i _ => le_of_not_gt (not_exists.mp hn i))
  rw [← Finset.mul_sum] at hsum
  have hcutoff : (38388872818 / 10000000000 : ℝ) < BolzaSpectralInput.cutoff := by
    norm_num [BolzaSpectralInput.cutoff]
  unfold TrialRayleighBound at h
  have hstrict := h.trans_lt (mul_lt_mul_of_pos_right hcutoff (trial_mass_pos G A))
  simp only [mass_eq_norm_sq] at hstrict
  exact (not_le_of_gt hstrict) hsum

end Bolza.KYBall.HLineTrial
