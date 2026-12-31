/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedProjectedColumns
import Bolza.KYBall.NativeAxisComparison
import Bolza.KYBall.FrameRealizeSmooth
import Bolza.KYBall.FrameRealizeRotations
import Bolza.KYBall.HOddPullback
import Bolza.SpectralTrace.WitnessRotationGap

/-! Use the same smooth KY frame for the marked polynomial error estimates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeMarkedErrorFrame

open GluedCurve MeasureTheory
open scoped InnerProductSpace BigOperators
open SpectralTrace MarkedFrameTypes FrameRealizeColumns
open NativeTraceCovariance (axes trialSign)
open NativeQuarterCovariance (framePerm frameSign)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)

local notation "G" => markedGeometry
local notation "B" => SigmaLiftBase.markedComparison
local notation "μ" => BolzaSpectralInput.nativeVolume G

private def kyIndex : Equiv.Perm (Fin 3) where
  toFun i := i + 1
  invFun i := i + 2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private theorem continuous_row {d : Space → Space}
    (hd : MeasurePreserving d μ μ) (hcont : Continuous d)
    {f g : Space → ℝ} {u v : ColumnSpace} {s : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfu : f =ᵐ[μ] u) (hgv : g =ᵐ[μ] v)
    (hrow : (fun p => u (d p)) =ᵐ[μ] fun p => s * v p) :
    ∀ p, f (d p) = s * g p := by
  have h₁ := hd.quasiMeasurePreserving.ae_eq_comp hfu
  have he : (fun p => f (d p)) =ᵐ[μ] fun p => s * g p := by
    filter_upwards [h₁, hgv, hrow] with p hp hq hr
    change f (d p) = u (d p) at hp
    rw [hp, hq, hr]
  exact congrFun (FirstEigenRepresentative.eq_of_ae_eq G (hf.comp hcont)
    (continuous_const.mul hg) he)

variable (A : Cover)
local notation "H₁" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "M" => Reference.mass G A
local notation "D" => Reference.energy G A

/-- Under the antipodal law on the first eigenspace, form the smooth marked
KY frame whose columns are the positively aligned projections of the
literal trial columns. All errors refer to this frame on the native metric. -/
theorem exists_frame_with_comparison_errors_of_gap (gap : TheoryTop.Marked.Gap.NativeGap G A) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F) (hodd : AntipodalOddOnFirst A) :
    ∃ (P : Inputs.Frame G A) (c : ℝ) (h : Fin 3 → H₁), 0 < c ∧
      ∀ i, let p := Reference.lift G A (P.phi i) (P.smooth i)
        let t := fun x => c * NativeMarkedTrialC1.trial G F hc hm (i + 1) x
        t =ᵐ[μ] (val (h i) : Space → ℝ) ∧ M (h i) (h i) = 1 ∧
        M (h i - p) (h i - p) ≤ (25 / 1000000000 : ℝ) ^ 2 ∧
        D (h i - p) (h i - p) ≤ (7 / 100000000 : ℝ) ^ 2 ∧
        sSup (Set.range (fun x => |t x - P.phi i x|)) < (1 / 10000000 : ℝ) := by
  obtain ⟨c, p, h, φ, hcpos, hCov, hON, hSpan, hErr⟩ :=
    NativeMarkedProjectedColumns.exists_projected_columns_of_gap G A gap F hc hm
  have hpE (i : Fin 3) : val (p i) ∈ BolzaSpectralInput.eigenspace G A := by
    rw [← hSpan]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose f hf hRep using fun i => FrameRealizeSmooth.exists_smooth_representative A (val (p i)) (hpE i)
  have hVal (i : Fin 3) := FrameRealizeSmooth.lift_value_eq A (hf i) (hRep i)
  have hLift (i : Fin 3) : Reference.lift G A (f i) (hf i) = p i :=
    Subtype.ext (hVal i)
  obtain ⟨hGenAE, hQuarterAE⟩ := (NativeRotationSector.rhoCovariant_iff G A p).mp hCov
  have hGen (g : GeneratorTransport.Generator) (i : Fin 3) (x : Space) :
      f i (g.homeomorph x) = trialSign g i * f (axes g i) x :=
    continuous_row (T3NativeTrialLaws.generator_measurePreserving G g) g.homeomorph.continuous
      (hf i).continuous (hf (axes g i)).continuous (hRep i) (hRep (axes g i)) (hGenAE g i) x
  have hQuarter (i : Fin 3) (x : Space) :
      f i (GlobalQuarter.homeomorph x) = frameSign i * f (framePerm i) x :=
    continuous_row (T3NativeQuarter.quarter_measurePreserving G) GlobalQuarter.homeomorph.continuous
      (hf i).continuous (hf (framePerm i)).continuous (hRep i) (hRep (framePerm i)) (hQuarterAE i) x
  have hAnti (i : Fin 3) (x : Space) : f i (Antipodal.antipodal x) = -f i x := by
    simpa only [neg_one_mul] using continuous_row (HOddPullback.preserving G A)
      Antipodal.antipodal.continuous (hf i).continuous (hf i).continuous (hRep i) (hRep i)
      (s := -1) (by simpa only [neg_one_mul] using hodd (val (p i)) (hpE i)) x
  have hRange : Set.range (fun i : Fin 3 => val (p (i + 1))) =
      Set.range (fun i : Fin 3 => val (p i)) :=
    kyIndex.surjective.range_comp (fun i => val (p i))
  let P : Inputs.Frame G A :=
    { phi := fun i => f (i + 1)
      smooth := fun i => hf (i + 1)
      ortho := by
        have he : (fun i : Fin 3 => val (Reference.lift G A (f (i + 1)) (hf (i + 1)))) =
            (fun i : Fin 3 => val (p i)) ∘ kyIndex := by
          funext i
          change val (Reference.lift G A (f (i + 1)) (hf (i + 1))) = val (p (i + 1))
          exact hVal (i + 1)
        rw [he]
        exact hON.comp kyIndex kyIndex.injective
      span_eq := by rw [show (fun i => val (Reference.lift G A (f (i + 1)) (hf (i + 1)))) =
        (fun i : Fin 3 => val (p (i + 1))) from funext (fun i => hVal (i + 1)), hRange, hSpan]
      rotation := fun g x i => (hGen g (i + 1) x).trans
        (FrameRealizeRotations.generator_row_in_ky_order (fun j => f j x) g i).symm
      quarter := fun x i => by
        have hi : (framePerm (i + 1) + 2) + 1 = framePerm (i + 1) := by fin_cases i <;> rfl
        simpa only [hi] using hQuarter (i + 1) x
      odd := fun x i => hAnti (i + 1) x }
  refine ⟨P, c, fun i => h (i + 1), hcpos, ?_⟩
  intro i
  obtain ⟨ht, hUnit, hcont, hAE, hM, hD, hSup⟩ := hErr (i + 1)
  have he := FirstEigenRepresentative.eq_of_ae_eq G hcont (hf (i + 1)).continuous
    (hAE.trans (hRep (i + 1)).symm)
  rw [he] at hSup
  dsimp only [P]
  rw [hLift]
  exact ⟨ht, hUnit, hM, hD, hSup⟩

theorem exists_frame_with_comparison_errors {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc : CenterMark F) (hm : MidpointMark F) (hodd : AntipodalOddOnFirst A) :
    ∃ (P : Inputs.Frame G A) (c : ℝ) (h : Fin 3 → H₁), 0 < c ∧
      ∀ i, let p := Reference.lift G A (P.phi i) (P.smooth i)
        let t := fun x => c * NativeMarkedTrialC1.trial G F hc hm (i + 1) x
        t =ᵐ[μ] (val (h i) : Space → ℝ) ∧ M (h i) (h i) = 1 ∧
        M (h i - p) (h i - p) ≤ (25 / 1000000000 : ℝ) ^ 2 ∧
        D (h i - p) (h i - p) ≤ (7 / 100000000 : ℝ) ^ 2 ∧
        sSup (Set.range (fun x => |t x - P.phi i x|)) < (1 / 10000000 : ℝ) :=
  exists_frame_with_comparison_errors_of_gap A (SpectralTrace.WitnessRotationGap.native_gap G A) F hc hm hodd

theorem exists_frame_with_marked_errors
    (hc : CenterMark B) (hm : MidpointMark B) (hodd : AntipodalOddOnFirst A) :
    ∃ (P : Inputs.Frame G A) (c : ℝ) (h : Fin 3 → H₁), 0 < c ∧
      ∀ i, let p := Reference.lift G A (P.phi i) (P.smooth i)
        let t := fun x => c * NativeMarkedTrialC1.trial G B hc hm (i + 1) x
        t =ᵐ[μ] (val (h i) : Space → ℝ) ∧ M (h i) (h i) = 1 ∧
        M (h i - p) (h i - p) ≤ (25 / 1000000000 : ℝ) ^ 2 ∧
        D (h i - p) (h i - p) ≤ (7 / 100000000 : ℝ) ^ 2 ∧
        sSup (Set.range (fun x => |t x - P.phi i x|)) < (1 / 10000000 : ℝ) :=
  exists_frame_with_comparison_errors A B hc hm hodd

/-- The positively aligned marked projections prove antipodal oddness on
the full native first eigenspace. -/
theorem antipodal_odd_on_first_of_comparison_of_gap (gap : TheoryTop.Marked.Gap.NativeGap G A) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F) :
    AntipodalOddOnFirst A := by
  obtain ⟨_, _, _, _, _, _, _, _, hOdd, _⟩ :=
    NativeMarkedProjectedColumns.exists_projected_columns_and_parity_of_gap G A gap F hc hm
  intro v hv
  exact (HOddPullback.odd_iff_ae G A v).mp (hOdd v hv)

theorem antipodal_odd_on_first_of_comparison {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F) :
    AntipodalOddOnFirst A :=
  antipodal_odd_on_first_of_comparison_of_gap A (SpectralTrace.WitnessRotationGap.native_gap G A) F hc hm

theorem antipodal_odd_on_first_of_marks (hc : CenterMark B) (hm : MidpointMark B) :
    AntipodalOddOnFirst A :=
  antipodal_odd_on_first_of_comparison A B hc hm

/-- The marked frame and errors use the oddness proved from the same trial
and the native first projection. -/
theorem exists_frame_with_marked_errors_of_marks (hc : CenterMark B) (hm : MidpointMark B) :
    ∃ (P : Inputs.Frame G A) (c : ℝ) (h : Fin 3 → H₁), 0 < c ∧
      ∀ i, let p := Reference.lift G A (P.phi i) (P.smooth i)
        let t := fun x => c * NativeMarkedTrialC1.trial G B hc hm (i + 1) x
        t =ᵐ[μ] (val (h i) : Space → ℝ) ∧ M (h i) (h i) = 1 ∧
        M (h i - p) (h i - p) ≤ (25 / 1000000000 : ℝ) ^ 2 ∧
        D (h i - p) (h i - p) ≤ (7 / 100000000 : ℝ) ^ 2 ∧
        sSup (Set.range (fun x => |t x - P.phi i x|)) < (1 / 10000000 : ℝ) :=
  exists_frame_with_marked_errors A hc hm (antipodal_odd_on_first_of_marks A hc hm)

/-- Select the positive-axis comparison on the fixed marked metric and
cover. The trial chart and the three column errors use the same selection. -/
theorem exists_frame_with_axis_errors :
    let N := SigmaLiftBase.markedNormalization
    let F := NativeAxisComparison.comparison N
    let hc : CenterMark F := NativeAxisComparison.center_branch N
    let hm : MidpointMark F := NativeAxisComparison.midpoint_branch N
    ∃ (P : Inputs.Frame G A) (c : ℝ) (h : Fin 3 → H₁), 0 < c ∧
      ∀ i, let p := Reference.lift G A (P.phi i) (P.smooth i)
        let t := fun x => c * NativeMarkedTrialC1.trial G F hc hm (i + 1) x
        t =ᵐ[μ] (val (h i) : Space → ℝ) ∧ M (h i) (h i) = 1 ∧
        M (h i - p) (h i - p) ≤ (25 / 1000000000 : ℝ) ^ 2 ∧
        D (h i - p) (h i - p) ≤ (7 / 100000000 : ℝ) ^ 2 ∧
        sSup (Set.range (fun x => |t x - P.phi i x|)) < (1 / 10000000 : ℝ) := by
  let N := SigmaLiftBase.markedNormalization
  let F := NativeAxisComparison.comparison N
  have hc : CenterMark F := NativeAxisComparison.center_branch N
  have hm : MidpointMark F := NativeAxisComparison.midpoint_branch N
  exact exists_frame_with_comparison_errors A F hc hm
    (antipodal_odd_on_first_of_comparison A F hc hm)

end Bolza.KYBall.NativeMarkedErrorFrame

#print axioms Bolza.KYBall.NativeMarkedErrorFrame.exists_frame_with_marked_errors

#print axioms Bolza.KYBall.NativeMarkedErrorFrame.antipodal_odd_on_first_of_marks
#print axioms Bolza.KYBall.NativeMarkedErrorFrame.exists_frame_with_marked_errors_of_marks
#print axioms Bolza.KYBall.NativeMarkedErrorFrame.exists_frame_with_comparison_errors
#print axioms Bolza.KYBall.NativeMarkedErrorFrame.antipodal_odd_on_first_of_comparison
#print axioms Bolza.KYBall.NativeMarkedErrorFrame.exists_frame_with_axis_errors

set_option pp.fullNames true in
#print axioms Bolza.KYBall.NativeMarkedErrorFrame.exists_frame_with_comparison_errors_of_gap
set_option pp.fullNames true in
#print axioms Bolza.KYBall.NativeMarkedErrorFrame.antipodal_odd_on_first_of_comparison_of_gap
