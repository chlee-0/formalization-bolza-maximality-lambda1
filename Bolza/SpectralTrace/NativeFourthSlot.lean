/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060SpectralFourthHeatProof
import Bolza.KYBall.FirstEnclosureClose
import Bolza.KYBall.HLineMinMax
import Bolza.NativeSpectralSectorInputDefs
import Bolza.SpectralTrace.FirstMultiplicityJoin
import Bolza.SpectralTrace.FourthSlotMargins
import Bolza.SpectralTrace.NativeSixthSlot
import Bolza.SpectralTrace.PlaneNativeExclusion

/-! The fourth mean-zero value of each Bolza geometry exceeds `39/10`.
The seven-mode test gives `39/10 < e 6`. The first eigenspace occupies three of the first five positive slots.
The line and plane exclusions rule out a second eigenvalue at most `39/10` in the remaining two slots. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.NativeFourthSlot

open GluedCurve MeasureTheory Module
open scoped UpperHalfPlane BigOperators Matrix InnerProductSpace
open Ac0060SpectralMultiplicityProof.Native (resolvent)
open BolzaSpectralInput (eigenspace fourthValue lambdaB)
open EigenfunctionMultiplierDisk (upperCoordinates)
open EigenRegularityNative (eigenspaceAt nativeVolume)
open R2FMetricTransport (geometry)
open SigmaLiftBase (markedComparison)
open SigmaModeDomainBase (DomainL2)
open ThinPartAmbientCharts (action)
open ThinPartNativeDirichlet (cell)
open WPNativeBolzaEvaluation (Geometry S_B systole systole_pos)

section Modes

variable {Γ ι : Type*} [Group Γ] [MulAction Γ ℍ] [Fintype ι] [DecidableEq ι]
  [IsIsometricSMul Γ ℍ] [ProperlyDiscontinuousSMul Γ ℍ] [SMulInvariantMeasure Γ ℍ volume]
  [Countable Γ] (χ : Γ →* Matrix.unitaryGroup ι ℂ) (F : Set ℍ)

/-- `SurfaceBallCount.no_seven_modes` with the bound `39/10` in place of `96/25`. -/
theorem no_seven_modes (hF : MeasurableSet F) (o : ℍ) (B : ℝ) (hbounded : ∀ w ∈ F, dist o w ≤ B)
    (hfund : IsFundamentalDomain Γ F volume) (hvol : (volume : Measure ℍ).real F = 4 * Real.pi)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : Real.cosh s = 5 + 4 * Real.sqrt 2)
    (hdisp : ∀ γ : Γ, γ ≠ 1 → ∀ x : ℍ, s ≤ dist x (γ • x)) (hι : Fintype.card ι = 1)
    (e : Option (Fin 6) → ℝ) (he0 : e none = 0) (hlow : ∀ j, e (some j) ≤ 39 / 10)
    (v : Option (Fin 6) → DomainL2 F ι) (u : Option (Fin 6) → ℍ → ι → ℂ) (hv : Orthonormal ℂ v)
    (hχ : ∀ j γ w, u j (γ • w) = (χ γ).val *ᵥ u j w)
    (hu : ∀ j i, ContDiffOn ℝ 2 (upperCoordinates (fun w => u j w i)) UpperHalfPlane.upperHalfPlaneSet)
    (he : ∀ j i w, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u j a i) w = (e j : ℂ) * u j w i)
    (hvu : ∀ j, (v j : ℍ → EuclideanSpace ℂ ι) =ᵐ[volume.restrict F] fun w => WithLp.toLp 2 (u j w)) : False := by
  have h1 := RhoModeRows.finite_transform_sum_le_at χ F (c := 4 / 9) (R := 3 / 2)
    (by norm_num) (by norm_num) hF o B hbounded hfund
    e v u hv hχ hu he hvu
  have h2 := SurfaceBallCount.row_energy_degree_one χ F hfund hvol hs0 hs hdisp hι
  simp only [SurfaceBallCount.transform_weight, Fintype.sum_option, he0] at h1
  exact absurd (h1.trans h2) (not_le.mpr (FourthSlotMargins.cap_lt_seven_modes (fun j => e (some j)) hlow))

end Modes

/-- `NativeSixthSlot.sixth_slot_gt` with the bound `39/10` in place of `96/25`. -/
theorem sixth_slot_gt (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (nativeVolume G))) (e : ℕ → ℝ)
    (hm : Monotone e) (hzero : e 0 = 0)
    (hb : ∀ n, resolvent G A (b n) = (e n + 1)⁻¹ • b n) : 39 / 10 < e 6 := by
  letI := action G.group
  letI : IsIsometricSMul G.group ℍ := ⟨fun g => (g : ℍ ≃ᵢ ℍ).isometry⟩
  letI := Q1BDeckActionInstances.Proper.properlyDiscontinuousSMul G
  letI := NativeDeckVolume.invariant G.group G.disjoint G.analytic
  letI := NativeFundamentalDomain.bolza_countable G
  let o := UpperHalfPlane.I
  let F := cell G.group o
  let χ : G.group →* Matrix.unitaryGroup (Fin 1) ℂ := 1
  obtain ⟨hF, hfund, radius, _, hbounded⟩ := NativeFundamentalDomain.bolza G o
  obtain ⟨v, u, hv, hDeck, hSmooth, hEigen, hRepr⟩ :=
    NativeSurfaceCountModes.counted_seven_on_cell G A o b e hm hzero hb
  by_contra! hlow
  have hLow (i : Fin 6) : e (i.val + 1) ≤ 39 / 10 :=
    (hm (by omega : i.val + 1 ≤ 6)).trans hlow
  refine no_seven_modes χ F hF o radius hbounded hfund
    (NativeSurfaceCellArea.cell_area G o) (s := systole) systole_pos.le SystoleTrace.cosh_systole
    (R2TriangleMap.TauCetiR2.s_B_proved G) (by simp) (fun j => e (j.elim 0 fun k => k.val + 1)) hzero hLow
    v u hv ?_ hSmooth hEigen hRepr
  intro j γ z
  rw [show (χ γ).val = (1 : Matrix (Fin 1) (Fin 1) ℂ) from rfl, Matrix.one_mulVec]
  exact hDeck j γ z

/-- Slot count: a value of multiplicity three below slot six, and no value of multiplicity one or two in `(0, L]`, put slot four above `L`. -/
theorem fourth_slot_gt {e : ℕ → ℝ} (hm : Monotone e) (h0 : e 0 = 0) (hpos : ∀ n, 0 < e (n + 1)) {L κ : ℝ} (h6 : L < e 6)
    (hκ : 0 < κ) (hκL : κ ≤ L) (hd : {n | e n = κ}.ncard = 3)
    (hsmall : ∀ x, 0 < x → x ≤ L → {n | e n = x}.ncard ≠ 1 ∧ {n | e n = x}.ncard ≠ 2) : L < e 4 := by
  by_contra! h4
  have sub (x : ℝ) (hx : 0 < x) (hxL : x ≤ L) : {n | e n = x} ⊆ (Finset.Ico 1 6 : Finset ℕ) := by
    intro n hn
    have hn' : e n = x := hn
    have h1 : n ≠ 0 := by rintro rfl; exact hx.ne' (hn'.symm.trans h0)
    have h2 : n < 6 := by
      by_contra! h
      exact absurd (hm h) (not_le.mpr (hn'.trans_le hxL |>.trans_lt h6))
    simp only [Finset.coe_Ico, Set.mem_Ico]
    omega
  obtain ⟨n, hn, hne⟩ : ∃ n ∈ Finset.Ico 1 5, e n ≠ κ := by
    by_contra! h
    have h1 : ((Finset.Ico 1 5 : Finset ℕ) : Set ℕ) ⊆ {n | e n = κ} := fun n hn => h n (Finset.mem_coe.mp hn)
    have h2 := Set.ncard_le_ncard h1 ((Finset.finite_toSet _).subset (sub κ hκ hκL))
    rw [Set.ncard_coe_finset, hd] at h2
    simp at h2
  have hn1 := Finset.mem_Ico.mp hn
  have hx : 0 < e n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact hpos k
  have hxL : e n ≤ L := (hm (show n ≤ 4 by omega)).trans h4
  have hf := (Finset.finite_toSet (Finset.Ico 1 6)).subset (sub (e n) hx hxL)
  have hg := (Finset.finite_toSet (Finset.Ico 1 6)).subset (sub κ hκ hκL)
  have h1 : 0 < {k | e k = e n}.ncard := (Set.ncard_pos hf).mpr ⟨n, rfl⟩
  have hdis : Disjoint {k | e k = e n} {k | e k = κ} := by
    rw [Set.disjoint_left]
    intro k hk hk'
    exact hne ((show e k = e n from hk).symm.trans hk')
  have h2 := Set.ncard_le_ncard (Set.union_subset (sub (e n) hx hxL) (sub κ hκ hκL)) (Finset.finite_toSet _)
  rw [Set.ncard_union_eq hdis hf hg, hd, Set.ncard_coe_finset, Nat.card_Ico] at h2
  have h3 := hsmall (e n) hx hxL
  omega

/-- No eigenspace of the marked geometry with a value in `(0, 4]` has dimension one or two. -/
theorem marked_no_small (A : ThinPartAmbientL2.Cover (geometry markedComparison).group (geometry markedComparison).disjoint)
    {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 4) :
    finrank ℝ (eigenspaceAt (geometry markedComparison) A x) ≠ 1 ∧ finrank ℝ (eigenspaceAt (geometry markedComparison) A x) ≠ 2 :=
  ⟨fun h => LineNativeExclusion.not_invariant_line A hx.ne' hx4 ⊤ ((finrank_top ℝ _).trans h) fun _ _ _ => Submodule.mem_top,
    fun h => PlaneNativeExclusion.not_invariant_plane A hx.ne' hx4 ⊤ ((finrank_top ℝ _).trans h) fun _ _ _ => Submodule.mem_top⟩

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

/-- The same for each geometry, because the dimensions of the eigenspaces agree. -/
theorem no_small {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 4) :
    finrank ℝ (eigenspaceAt G A x) ≠ 1 ∧ finrank ℝ (eigenspaceAt G A x) ≠ 2 := by
  rw [(WitnessSpectralTransport.spectral_eq G (geometry markedComparison) A (ThinPartAmbientL2.canonicalCover _ _)).2 x]
  exact marked_no_small _ hx hx4

theorem first_lt : lambdaB G A < 96 / 25 := by
  rw [(WitnessSpectralTransport.spectral_eq G (geometry markedComparison) A (ThinPartAmbientL2.canonicalCover _ _)).1]
  exact (FirstMultiplicityJoin.marked_first_triple _).2.1

/-- **The fourth mean-zero value of each Bolza geometry is above `3.9`.** -/
theorem fourth_value_gt : 39 / 10 < fourthValue G A := by
  obtain ⟨b, e, w, hm, h0, hpos, hres, _, _, _, hcount, hfourth, _⟩ := Ac0060SpectralFourthHeatProof.exists_counted_minmax_basis G A
  have hc (x : ℝ) : finrank ℝ (eigenspaceAt G A x) = {n | e n = x}.ncard := hcount x
  rw [hfourth]
  refine fourth_slot_gt hm h0 hpos (sixth_slot_gt G A b e hm h0 hres) (KYBall.FirstEnclosureClose.first_pos G A)
    ((first_lt G A).le.trans (by norm_num)) ((hc _).symm.trans (FirstMultiplicityJoin.first_multiplicity G A)) fun x hx hxL => ?_
  rw [← hc x]
  exact no_small G A hx (hxL.trans (by norm_num))

/-- The source's global spectral premise follows from the native fourth value. -/
theorem global_input :
    NativeSpectralSectorInput.GlobalInput G A NativeSpectralSectorInput.globalCutoff :=
  ⟨fourth_value_gt G A⟩

attribute [local instance] T3AxialBaseline.sourcePseudoMetric T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance : CompactSpace Space := CurveAtlas.topology_model.1

/-- The full H¹ energy gap at `39/10` for mean-zero functions orthogonal to the first eigenspace. -/
theorem full_gap (u : KYBall.Reference.H1 G A) (hmean : (∫ p, KYBall.Reference.value G A u p ∂BolzaSpectralInput.nativeVolume G) = 0)
    (hu : KYBall.Reference.value G A u ∈ (eigenspace G A)ᗮ) :
    39 / 10 * ‖KYBall.Reference.value G A u‖ ^ 2 ≤ KYBall.Reference.energy G A u u := by
  rw [KYBall.HLineMinMax.energy_eq_dirichlet]
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have h := ThinPartFormMinMax.source_first_triplet_full G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo (LocalMaximalityCurveDensityRegularity.cover_isometry
      G.metric G.projection G.localDiffeo G.pullback) A
    (lambdaB G A) (39 / 10) (KYBall.FirstEnclosureClose.first_pos G A) ((first_lt G A).trans (by norm_num))
    (FirstMultiplicityJoin.first_multiplicity G A).ge (fourth_value_gt G A).le
  exact h.2.2 u hmean hu

/-- A mean-zero trial below the Rayleigh threshold `39/10` has a nonzero projection onto the first eigenspace. -/
theorem not_orthogonal_of_low_trial (u : KYBall.Reference.H1 G A)
    (hmean : (∫ p, KYBall.Reference.value G A u p ∂BolzaSpectralInput.nativeVolume G) = 0)
    (htrial : KYBall.Reference.energy G A u u < 39 / 10 * ‖KYBall.Reference.value G A u‖ ^ 2) :
    KYBall.Reference.value G A u ∉ (eigenspace G A)ᗮ := fun hu => (full_gap G A u hmean hu).not_gt htrial

end Bolza.SpectralTrace.NativeFourthSlot

#print axioms Bolza.SpectralTrace.NativeFourthSlot.no_seven_modes
#print axioms Bolza.SpectralTrace.NativeFourthSlot.sixth_slot_gt
#print axioms Bolza.SpectralTrace.NativeFourthSlot.fourth_slot_gt
#print axioms Bolza.SpectralTrace.NativeFourthSlot.marked_no_small
#print axioms Bolza.SpectralTrace.NativeFourthSlot.no_small
#print axioms Bolza.SpectralTrace.NativeFourthSlot.first_lt
#print axioms Bolza.SpectralTrace.NativeFourthSlot.fourth_value_gt
#print axioms Bolza.SpectralTrace.NativeFourthSlot.global_input
#print axioms Bolza.SpectralTrace.NativeFourthSlot.full_gap
#print axioms Bolza.SpectralTrace.NativeFourthSlot.not_orthogonal_of_low_trial
