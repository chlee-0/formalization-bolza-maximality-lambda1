/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Native
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceSmooth
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.MarkedSheet
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.PlacedArea
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Integrands
import Bolza.PaperSkeleton.IntegratedChart.TrialSquare
import Bolza.PaperSkeleton.IntegratedChart.TrialCenteredRule
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.PantsRayleigh

/-! The actual centered H¹ deficit on the closed double in the exact KY rows. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.CenteredDeficit

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups NNReal BigOperators
open LengthMap (HalfLengths ofLen bolza pieceMotion openSq closedSq op_sq sq_compact)
open LengthMap.Program (om Jl)
open PaperSkeleton.Theta (Lengths Triple)
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing
open HyperbolicPants.Area (pieceArea pantsArea)
open HyperbolicPants.Topology (region_compact)
open ThinPartUniformizingAction (nativeSL2)
open ThetaFamily.DoubleAtlasBall (pieceInclusion pieceInclusion_isometry)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon thetaHexagon_orientation)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface)
open SurfaceTheta.DoubleTrial.Integrals
open SurfaceTheta.DoubleTrial.Integrals.PieceGradient (pieceEnergyDensity piece_energy_ae)
open SurfaceTheta.DoubleTrial.Integrals.Energy (pantsEnergy)
open SurfaceTheta.DoubleTrial.Integrals.Quotient (pantsVariance centeredMass)
open SurfaceTheta.DoubleTrial.Integrals.Volume (half half_continuous volume_eq_halves integral_map_add)
open SurfaceTheta.DoubleTrial.Descent (CuffCompatible)
open SurfaceTheta.DoubleTrial.Surface (surfaceTrial surfaceTrial_incl)
open LipschitzNativeH1.Admission (SourceH1 sourceValue sourceVolume sourceDirichlet gradientNorm volume_eq)
open KYFiniteReplay.Basic (Trial)
open KYFiniteReplay.Analytic (trialColumn Basis MatrixEntry)
open TrialSquare.Base
open TrialSlices.Integrands
open MarkedSheet (lengthArea sheet)
open RuledTrialGerm (ambientValue_piece)
open private rowPair from Bolza.PaperSkeleton.IntegratedChart.TrialRows

private theorem integrable_square {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g closedSq) :
    IntegrableOn g openSq :=
  (hg.integrableOn_compact sq_compact).mono_set op_sq

private theorem row_integrable (J : HalfLengths) (e : MatrixEntry) (s : TrialRows.Piece) :
    IntegrableOn (TrialRows.quadraticEntry J.len e s) openSq := by
  rcases he : rowPair e with ⟨i, j⟩
  have h₂ := (gfam (![i, j] : Fin 2 → Basis) (fun _ => 1) J).co s
  have hi := (gfam (fun _ : Fin 1 => i) (fun _ => 1) J).co s
  have hj := (gfam (fun _ : Fin 1 => j) (fun _ => 1) J).co s
  apply integrable_square
  have hc : ContinuousOn (fun _ : ℝ × ℝ => (1 / 2 : ℝ)) closedSq := continuousOn_const
  refine (hc.mul ((h₂.sub hi).sub hj)).congr ?_
  intro x hx
  have h := quadraticEntry_polarization J e s hx
  rw [he] at h
  dsimp only at h
  change TrialRows.quadraticEntry J.len e s x =
    (1 / 2 : ℝ) * (gR ![i, j] (fun _ => 1) J s x -
      gR (fun _ : Fin 1 => i) (fun _ => 1) J s x -
      gR (fun _ : Fin 1 => j) (fun _ => 1) J s x)
  linarith only [h]

/-- Transfer a sheet observable to the same placed hexagon's native area. -/
theorem transfer {K : RightAngledHexagon} (J : HalfLengths) (a : SL(2, ℝ))
    (ha : ∀ p, nativeSL2 a p ∈ region K ↔ p ∈ region J.native)
    (F : ℂ → ℝ) (G : Piece K → ℝ)
    (hFG : ∀ p : Piece J.native, F (p.val : ℂ) = G (pieceMotion a ha p))
    (hG : Integrable G (pieceArea K)) :
    Integrable F (lengthArea J) ∧ (∫ p, F p ∂lengthArea J) = ∫ p, G p ∂pieceArea K := by
  let q : Piece J.native → ℂ := fun p => (p.val : ℂ)
  let e := pieceMotion a ha
  have hq : MeasurableEmbedding q :=
    UpperHalfPlane.measurableEmbedding_coe.comp
      (MeasurableEmbedding.subtypeVal (region_compact J.native).isClosed.measurableSet)
  have inc := PlacedArea.subtype_measurePreserving J.native
  have hqm : MeasurePreserving q (pieceArea J.native) (lengthArea J) := by
    refine ⟨hq.measurable, ?_⟩
    change (pieceArea J.native).map (UpperHalfPlane.coe ∘ Subtype.val) = _
    rw [← Measure.map_map UpperHalfPlane.measurable_coe inc.measurable, inc.map_eq, lengthArea]
  have hem := PlacedArea.pieceMotion_measurePreserving a ha
  have he := e.toHomeomorph.measurableEmbedding
  have hcomp : F ∘ q = G ∘ e := funext hFG
  refine ⟨(hqm.integrable_comp_emb hq).mp ?_, ?_⟩
  · rw [hcomp]
    exact (hem.integrable_comp_emb he).mpr hG
  · rw [← hqm.integral_comp hq F]
    change (∫ p, (F ∘ q) p ∂pieceArea J.native) = _
    rw [hcomp]
    exact hem.integral_comp he G

private theorem half_integrable (l : Lengths) (t : Triple)
    (F : (closedDoubleSurface l t).carrier → ℝ)
    (hF : Integrable F (PaperSkeleton.Model.volume (closedDoubleSurface l t))) :
    Integrable (F ∘ half l t false) (pantsArea (thetaHexagon l)) := by
  rw [volume_eq_halves] at hF
  exact hF.left_of_add_measure.comp_measurable (half_continuous l t false).measurable

private theorem piece_integrable {K : RightAngledHexagon} {F : Pants K → ℝ}
    (hF : Integrable F (pantsArea K)) (b : Bool) :
    Integrable (F ∘ pieceInclusion K b) (pieceArea K) := by
  rw [pantsArea] at hF
  cases b
  · exact hF.left_of_add_measure.comp_measurable (left_isometry K).continuous.measurable
  · exact hF.right_of_add_measure.comp_measurable (right_isometry K).continuous.measurable

/-- The centered exact row contraction uses the sum of the two sheet means. -/
def rows (l : Fin 3 → ℝ) (u : Triple) (z : Trial) : ℝ :=
  quadratic (fun e => exactQuadraticRows l (.inl e)) (fun i => trialColumn u z (.inl i)) +
    quadratic (fun e => exactQuadraticRows l (.inr e)) (fun i => trialColumn u z (.inr i)) +
      threshold * (mean (exactMeanRows l) (fun i => trialColumn u z (.inl i))) ^ 2 / (2 * Real.pi)

private theorem mean_integrable (J : HalfLengths) (i : Fin 5) (s : TrialRows.Piece) :
    IntegrableOn (TrialRows.meanEntry J.len i s) openSq := by
  rw [← funext (mR_eq_meanEntry i J s)]
  exact integrable_square ((mfam (.inl i) J).co s)

private theorem area_integrable (J : HalfLengths) (s : TrialRows.Piece) :
    IntegrableOn (areaDensity J.len s) openSq := by
  have hw : om s = HalfLengths.ω s := by cases s <;> rfl
  change IntegrableOn (fun x => om s x * Jl J.len s x) openSq
  simp_rw [hw, J.prog_Jl]
  exact integrable_square ((HalfLengths.ω_continuous s).continuousOn.mul (J.J_continuousOn s))

private theorem square_area (J : HalfLengths) :
    Int4 (fun s x => 2 * areaDensity J.len s x) = 2 * Real.pi := by
  simpa only [Int4, areaDensity, mul_assoc] using Area.square_area_eq_two_pi J

set_option maxHeartbeats 800000 in
/-- The folded pants trial realizes the centered exact row contraction. -/
private theorem exists_pants_deficit_eq_rows (l : Lengths) (hl : ∀ i, l.val i ≤ 3.51)
    (u : Triple) (z : Trial) :
    ∃ (g : Pants (thetaHexagon l) → ℝ) (D : ℝ≥0),
      CuffCompatible (Cuff.twist (thetaHexagon l) u) g ∧ LipschitzWith D g ∧
        pantsEnergy g - threshold * pantsVariance l g = rows l.val u z := by
  classical
  let J := ofLen l.val l.property hl
  have hlen (i : Fin 3) : (thetaHexagon l).length (cuffIndex i) = J.a i :=
    HyperbolicPants.Lengths.hexagon_length l.val l.property i
  obtain ⟨a, _, ha, hs⟩ := LengthMapOrientation.exists_native_transport J.native (thetaHexagon l)
    (fun i => (J.native_length i).trans (hlen i).symm)
    (mul_pos J.native_orientation (thetaHexagon_orientation l))
  let e := pieceMotion a ha
  have hside (i : Fin 6) (p : Piece J.native) :
      (e p).val ∈ (thetaHexagon l).side i ↔ p.val ∈ J.native.side i := hs i p.val
  obtain ⟨f, _, hf, hLip⟩ := ReferenceSmooth.exists_reference_lipschitz u z
  let g := Pullback.target J e hside f
  let t := Cuff.twist (thetaHexagon l) u
  let hc : CuffCompatible t g := Pullback.target_compatible J e hside hlen hf
  let X := closedDoubleSurface l t
  let S := sheet J a ha hside hf false
  let T := sheet J a ha hside hf true
  obtain ⟨D, hD⟩ := Pullback.target_lipschitz J e hside hLip
  obtain ⟨_, _, _, hLp, _⟩ := SurfaceTheta.DoubleTrial.Integrals.Admission.surfaceTrial_native_h1 l t g hc hD
  have hEn : Integrable (fun x => gradientNorm (surfaceTrial l t g hc) x ^ 2)
      (PaperSkeleton.Model.volume X) := by
    rw [volume_eq]
    exact (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).mp hLp
  have hEn' := half_integrable l t _ hEn
  have hEnergy (b : Bool) : Integrable (pieceEnergyDensity g b) (pieceArea (thetaHexagon l)) :=
    (piece_integrable hEn' b).congr
      ((piece_energy_ae l t g hc false b ∅ measure_empty).mono fun _ hp => hp.2)
  have hMoment (F : ℝ → ℝ) (hF : Continuous F) :
      Integrable (F ∘ g) (pantsArea (thetaHexagon l)) := by
    have hi := half_integrable l t _ (Moments.trial_integrable l t g hc hD F hF)
    refine hi.congr (Filter.Eventually.of_forall fun p => ?_)
    change F (surfaceTrial l t g hc (half l t false p)) = F (g p)
    rw [half, surfaceTrial_incl]
  have hE (b : Bool) :=
    transfer J a ha (sheet J a ha hside hf b).energy (pieceEnergyDensity g b)
      (fun p => ambientValue_piece (fun q => pieceEnergyDensity g b (e q)) p) (hEnergy b)
  have hM (F : ℝ → ℝ) (hF : Continuous F) (b : Bool) :
      Integrable (fun w => F ((sheet J a ha hside hf b).value w)) (lengthArea J) ∧
        (∫ w, F ((sheet J a ha hside hf b).value w) ∂lengthArea J) =
          ∫ p, F (g (pieceInclusion (thetaHexagon l) b p)) ∂pieceArea (thetaHexagon l) :=
    transfer J a ha _ _
      (fun p => congrArg F (ambientValue_piece (fun q => g (pieceInclusion (thetaHexagon l) b (e q))) p))
      (piece_integrable (hMoment F hF) b)
  have hsum (F : ℝ → ℝ) (hF : Continuous F) :
      (∫ w, F (S.value w) ∂lengthArea J) + (∫ w, F (T.value w) ∂lengthArea J) =
        ∫ p, F (g p) ∂pantsArea (thetaHexagon l) := by
    have hi := hMoment F hF
    rw [pantsArea] at hi
    calc
      _ = (∫ p, F (g (pieceInclusion (thetaHexagon l) false p)) ∂pieceArea (thetaHexagon l)) +
            ∫ p, F (g (pieceInclusion (thetaHexagon l) true p)) ∂pieceArea (thetaHexagon l) :=
        congrArg₂ (· + ·) (hM F hF false).2 (hM F hF true).2
      _ = _ := (integral_map_add (left_isometry _).continuous.measurable
        (right_isometry _).continuous.measurable hi).symm
  have hrows := TrialSquare.native_centered_rows u z S T (row_integrable J)
    (mean_integrable J) (area_integrable J) (square_area J)
    (hE false).1 (hE true).1 (hM id continuous_id false).1 (hM id continuous_id true).1
    (hM (fun r => r ^ 2) (continuous_id.pow 2) false).1
    (hM (fun r => r ^ 2) (continuous_id.pow 2) true).1
  have hr : pantsEnergy g - threshold * pantsVariance l g = rows J.len u z := by
    change _ = rows J.len u z at hrows
    rw [(hE false).2, (hE true).2, hsum (fun r => r ^ 2) (continuous_id.pow 2)] at hrows
    have hm := hsum id continuous_id
    simp only [id_eq] at hm
    rw [hm] at hrows
    unfold pantsEnergy pantsVariance
    rw [← hrows]
    ring
  have hj : J.len = l.val := LengthMap.ofLen_len l.val l.property hl
  rw [hj] at hr
  exact ⟨g, D, hc, hD, hr⟩

/-- The native H¹ trial on the closed double has twice the exact centered
deficit of the folded pants. -/
theorem exists_deficit_eq_rows (l : Lengths) (hl : ∀ i, l.val i ≤ 3.51)
    (u : Triple) (z : Trial) :
    let X := closedDoubleSurface l (Cuff.twist (thetaHexagon l) u)
    ∃ v : SourceH1 X,
      (sourceDirichlet X v v - threshold * centeredMass (sourceVolume X) (sourceValue X v)) / 2 =
        rows l.val u z := by
  obtain ⟨g, D, hc, hD, hr⟩ := exists_pants_deficit_eq_rows l hl u z
  obtain ⟨v, _, hE, hM, _⟩ :=
    SurfaceTheta.DoubleTrial.Integrals.Quotient.surfaceTrial_quotient l _ g hc hD
  refine ⟨v, ?_⟩
  rw [hE, hM, ← hr]
  ring

/-- Negativity of the exact rows forces a strict physical spectral bound. -/
theorem lambda1_lt_of_rows_neg (l : Lengths) (hl : ∀ i, l.val i ≤ 3.51)
    (u : Triple) (z : Trial) (hneg : rows l.val u z < 0) :
    PaperSkeleton.Model.lambda1 (closedDoubleSurface l (Cuff.twist (thetaHexagon l) u)) <
      threshold := by
  obtain ⟨g, D, hc, hD, hrows⟩ := exists_pants_deficit_eq_rows l hl u z
  by_contra! h
  have hnonneg := SurfaceTheta.DoubleTrial.PantsRayleigh.pants_deficit_nonneg_of_level
    l (Cuff.twist (thetaHexagon l) u) g hc hD
    (level := threshold) (by norm_num [threshold]) h
  exact (not_lt_of_ge (hrows ▸ hnonneg)) hneg

/-- The signed quadrature rule bounds the exact centered row contraction.
The area in the mean correction is the actual folded area. -/
theorem rows_le_of_rule (J : HalfLengths) (hJ : J.Long)
    (Q : KYBall.KYNativeZQuadrature.Rule 23)
    (D : TrialTaylor.Compare.Dat4) (ξ : Triple)
    (hRule : TrialTaylor.Compare.RuleBound D ξ (TrialTaylor.Rule.nodes Q.nodes Q.weights J))
    (U : ℝ) (hBudget : (D.u : ℝ) / 2 ^ 100 ≤ U) (hBelow : U < Real.pi) :
    ∃ m : Fin 5 → ℝ,
      (∀ i, |m i - TrialTaylor.Model.qv ξ (D.tH.getD i []) / 2 ^ 40| ≤
        (D.η : ℝ) / 2 ^ 40 + 1 / 100000000) ∧
      ∀ (u : Triple) (z : Trial),
        let a : Fin 5 → ℝ := fun i => trialColumn u z (.inl i)
        let b : Fin 3 → ℝ := fun i => trialColumn u z (.inr i)
        rows J.len u z ≤
          (∑ i, ∑ j, a i * a j * TrialTaylor.Compare.pol ξ 0 D.tP i j) +
          (∑ i, ∑ j, b i * b j * TrialTaylor.Compare.pol ξ 5 D.tQ i j) -
          ((D.ρ : ℝ) / 2 ^ 40 - 35 / 1000000) * ((∑ i, a i ^ 2) + ∑ i, b i ^ 2) +
          threshold * (∑ i, a i * m i) ^ 2 / (2 * Real.pi - 2 * U) := by
  obtain ⟨m, hm, hb⟩ := TrialCenteredRule.centered_le J hJ Q D ξ hRule U hBudget hBelow
  refine ⟨m, hm, ?_⟩
  intro u z
  let a : Fin 5 → ℝ := fun i => trialColumn u z (.inl i)
  let b : Fin 3 → ℝ := fun i => trialColumn u z (.inr i)
  let E := quadratic (fun e => exactQuadraticRows J.len (.inl e)) a +
    quadratic (fun e => exactQuadraticRows J.len (.inr e)) b
  let M := mean (exactMeanRows J.len) a
  have h := hb a b E 0 M (by
    intro c
    rw [TrialSquare.even_integral J.len a c (fun e => row_integrable J (.inl e))
      (mean_integrable J) (area_integrable J),
      TrialSquare.odd_integral J.len b (fun e => row_integrable J (.inr e)),
      square_area J]
    dsimp only [E, M]
    ring)
  simpa only [rows, E, M, a, b, mul_zero, sub_zero] using h

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.CenteredDeficit

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.CenteredDeficit.transfer
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.CenteredDeficit.exists_deficit_eq_rows
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.CenteredDeficit.lambda1_lt_of_rows_neg
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.CenteredDeficit.rows_le_of_rule
