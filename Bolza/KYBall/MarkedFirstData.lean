/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HOddDetect
import Bolza.KYBall.HOddForms
import Bolza.KYBall.HOddRotation
import Bolza.KYBall.MarkedGap.MeanZero
import Bolza.KYBall.MarkedTrialValues
import Bolza.KYBall.NativeMarkedTrialAntipodal
import Bolza.SpectralTrace.FirstTripleMarked
import Bolza.SpectralTrace.RhoEigenExclusion
import Bolza.TheoryTop.Marked.Gap

/-! The sixth-slot bound `96 / 25 < e 6` gives the rotation-sector gap at ten for the marked surface.
The first eigenspace is spanned by a rotation copy and is odd under the antipodal map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.MarkedFirstData

open GluedCurve MeasureTheory Module
open scoped InnerProductSpace
open Ac0060SpectralMultiplicityProof
open BolzaSpectralInput (lambdaB eigenspace nativeVolume)
open FrameRealizeColumns (Cover AntipodalOddOnFirst)
open MarkedFrameTypes (markedGeometry Intertwiner SpansFirst)
open SpectralTrace
open SpectralTrace.BolzaTriangleGeometryIndex (reduceDeck)
open EigenRegularityNative (eigenspaceAt)
open FirstTripleMarked (SixthSlot)
open NativeOctahedralRowsRepresentation (rho)
open NativeSectorEquivarianceIntertwiner (intertwinerSpan)
open SigmaLiftBase (markedComparison)

local notation "G" => markedGeometry
set_option quotPrecheck false in
local notation "Rot" => intertwinerSpan ((rho markedComparison).comp reduceDeck) (FirstEigenspace.Deck.pullback markedComparison)

/-- An orthonormal frame of a three-dimensional space spans it. The dimension is an explicit premise. -/
private theorem orthogonal_of_frame {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {K : Submodule ℝ V} (hd : finrank ℝ K = 3)
    {f : Fin 3 → V} (hf : ∀ i, f i ∈ K) (hON : ∀ i j, ⟪f i, f j⟫_ℝ = if i = j then 1 else 0) {x : V} (hx : ∀ i, ⟪f i, x⟫_ℝ = 0) : x ∈ Kᗮ := by
  have : FiniteDimensional ℝ K := .of_finrank_pos (by omega)
  have hs : Submodule.span ℝ (Set.range f) = K := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hf i))
    (by rw [finrank_span_eq_card (orthonormal_iff_ite.mpr hON).linearIndependent, hd, Fintype.card_fin])
  refine (Submodule.mem_orthogonal _ _).mpr fun v hv => ?_
  rw [← hs] at hv
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  simp [sum_inner, real_inner_smul_left, hx]

variable (A : Cover)

/-- Under the sixth-slot bound, any rotation intertwiner at a value ≤ 10 distinct from the first eigenvalue vanishes. -/
theorem no_low_intertwiner (h6 : SixthSlot G A) {x : ℝ} (hne : x ≠ lambdaB G A) (hx : x ≤ 10) (T : Intertwiner)
    (hT : ∀ v, T v ∈ eigenspaceAt G A x) : T = 0 := by
  obtain ⟨_, hlt, T₁, hT₁, hr⟩ := FirstTripleMarked.first_multiplicity_of_sixth_slot A h6
  have h₁ (v) : T₁ v ∈ eigenspaceAt G A (lambdaB G A) := by
    change T₁.toLinearMap v ∈ eigenspace G A
    rw [← hr]
    exact LinearMap.mem_range_self T₁.toLinearMap v
  by_contra h0
  refine (RhoEigenExclusion.ten_lt_of_two_rho_eigen A T₁ T hT₁ h0 _ x (fun i => h₁ _) (fun i => hT _) (fun v w => ?_)
    (hlt.le.trans (by norm_num))).not_ge hx
  exact Submodule.isOrtho_iff_inner_eq.mp (FirstTripleNative.eigenspaces_orthogonal A (Native.value G A) (Native.energy G A)
    (Native.energy_symmetric G A) (FirstTripleMarked.eigenspace_weak G A) _ x hne.symm) _ (h₁ v) _ (hT w)

/-- The gap 10 on the rotation isotypic span, off the first eigenspace. -/
theorem sector_gap (h6 : SixthSlot G A) (u : Native.Hone G A) (hu : Native.value G A u ∈ Rot)
    (hu0 : ∫ p, Native.value G A u p ∂Native.volume G = 0) (ho : Native.value G A u ∈ (eigenspaceAt G A (lambdaB G A))ᗮ) :
    10 * ‖Native.value G A u‖ ^ 2 ≤ Native.energy G A u u := by
  obtain ⟨b, e, w, hm, h0, _, hb, hw, heq, hmean, _⟩ := Native.exists_basis G A
  refine RotationGapEnergy.lower_bound (Native.value G A) (Native.energy G A) b e w (Native.energy_symmetric G A)
    (Native.energy_nonneg G A) hw heq u 10 (by norm_num) fun n hn => ?_
  have hbn := FirstTripleMarked.mem_eigenspace G A (h0.ge.trans (hm n.zero_le)) (hb n)
  rcases eq_or_ne n 0 with rfl | _
  · exact hmean _ hu0
  by_cases he : e n = lambdaB G A
  · exact (Submodule.mem_orthogonal _ _).mp ho _ (he ▸ hbn)
  · exact (Submodule.mem_orthogonal _ _).mp
      (RotationGapProjection.orthogonal_of_no_intertwiner A (e n) (no_low_intertwiner A h6 he hn.le) hu) _ hbn

/-- The marked rotation-sector gap for functions orthogonal to an orthonormal first eigenframe. -/
theorem native_gap (h6 : SixthSlot G A) : TheoryTop.Marked.Gap.NativeGap G A := by
  intro E hE hON r hrS _ hr
  have hv := Native.value_eq_source G A r
  have h := sector_gap A h6 r
    (NativeOctahedralRows.rhoSector_le_isotypic_of_geometry markedComparison A (Submodule.mem_map_of_mem hrS))
    (by rw [hv]; exact MarkedGap.mean_zero _ A r hrS)
    (by rw [hv]; exact orthogonal_of_frame (FirstTripleMarked.first_multiplicity_of_sixth_slot A h6).1 hE hON hr)
  rw [hv, ← real_inner_self_eq_norm_sq] at h
  exact h

/-- One odd column of the marked trial, not orthogonal to the first eigenspace. -/
theorem exists_odd_trial (h6 : SixthSlot G A) : ∃ u : Reference.H1 G A,
    HOddPullback.pullback G A (Reference.value G A u) = -Reference.value G A u ∧ Reference.value G A u ∉ (eigenspace G A)ᗮ := by
  obtain ⟨N⟩ := OctagonMarkedDeveloping.normalization_nonempty
  obtain ⟨F, hc, hm⟩ := OctagonMarkedDeveloping.exists_axis_comparison N
  obtain ⟨u, hval, hcov, hb⟩ := MarkedTrialValues.exists_trial_values G A F hc hm KleinResidualLoadTrialBound.wedge_cross_nonpos
  refine ⟨u 0, NativeMarkedTrialAntipodal.marked_value_odd G A F hc hm 0 (hval 0), fun ho => ?_⟩
  have hv := Native.value_eq_source G A (u 0)
  have hS := NativeRotationSector.mem_of_covariant G A u hcov 0
  have h := sector_gap A h6 (u 0)
    (NativeOctahedralRows.rhoSector_le_isotypic_of_geometry markedComparison A (Submodule.mem_map_of_mem hS))
    (by rw [hv]; exact MarkedGap.mean_zero _ A _ hS) (by rw [hv]; exact ho)
  rw [hv] at h
  have h' := h.trans (hb 0).2
  linarith only [h', (hb 0).1]

/-- The sixth-slot bound gives a spanning intertwiner and antipodal oddness on the first eigenspace. -/
theorem first_data (h6 : SixthSlot G A) : ∃ T : Intertwiner, T ≠ 0 ∧ SpansFirst A T ∧ AntipodalOddOnFirst A := by
  obtain ⟨_, _, T, hT, hr⟩ := FirstTripleMarked.first_multiplicity_of_sixth_slot A h6
  have hspan : SpansFirst A T := by
    change Submodule.span ℝ (Set.range fun i => T.toLinearMap (Pi.basisFun ℝ (Fin 3) i)) = _
    rw [Set.range_comp' T.toLinearMap (Pi.basisFun ℝ (Fin 3)), ← Submodule.map_span, Basis.span_eq, Submodule.map_top]
    exact hr
  obtain ⟨u, hodd, hn⟩ := exists_odd_trial A h6
  exact ⟨T, hT, hspan, HOddRotation.all_first_odd_of_nonzero A T hspan (HOddDetect.exists_odd_first_of_not_orthogonal G A hn hodd
    (fun _ hx => (HOddForms.pullback_first_onto G A).1 hx)
    (fun x hx => HOddPullback.square_eq_self_of_hyperelliptic_even G A x (HOddDeck.first_hyperelliptic_even A T hspan hx)))⟩

end Bolza.KYBall.MarkedFirstData

#print axioms Bolza.KYBall.MarkedFirstData.orthogonal_of_frame
#print axioms Bolza.KYBall.MarkedFirstData.no_low_intertwiner
#print axioms Bolza.KYBall.MarkedFirstData.sector_gap
#print axioms Bolza.KYBall.MarkedFirstData.native_gap
#print axioms Bolza.KYBall.MarkedFirstData.exists_odd_trial
#print axioms Bolza.KYBall.MarkedFirstData.first_data
