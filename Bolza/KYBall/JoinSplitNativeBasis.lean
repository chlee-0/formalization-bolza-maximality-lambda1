/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinBetaCovarianceGradient
import Bolza.CharacterIdentityAe
import Bolza.CharacterPremiseLaws
import Bolza.GeneratorBeltramiImag

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinSplitNativeBasis

open Complex GluedCurve MeasureTheory WPNativeBolzaEvaluation
open GeneratorTransport (Generator)
open T3NativeCharacterIdentity (cyc entries)
open scoped BigOperators

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho
local notation "ν" => fun k : Fin 3 => I • NU k
local notation "H" => Reference.H1 G A

private def frameIndex (g : Generator) (i : Fin 3) : Fin 3 :=
  match g with
  | .reciprocal | .negation => i
  | .cycle => cyc i

private def frameSign (g : Generator) (i : Fin 3) : ℝ :=
  match g with
  | .reciprocal => Octahedral.turnX i i
  | .negation => Octahedral.turnZ i i
  | .cycle => 1

local notation "a" => fun (P : Inputs.Frame G A) i => Reference.gradient G (P.phi (i + 2))

private theorem phi_old_law (P : Inputs.Frame G A) (g : Generator) (i : Fin 3) (p : Space) :
    P.phi (i + 2) (g.homeomorph p) = frameSign g i * P.phi (frameIndex g i + 2) p := by
  rw [P.rotation]
  cases g <;> fin_cases i <;> norm_num [SphereGeneratorAction.matrix, frameIndex, frameSign,
    cyc, Octahedral.turnX, Octahedral.turnZ, Octahedral.cycle, Fin.sum_univ_three]

private theorem actual_generator (P : Inputs.Frame G A) (g : Generator) :
    ∃ ch : FormPullback.Change μ,
      (∀ k, ch.beltrami (ν k) =ᵐ[μ] g.sign k • ν (g.index k)) ∧
      (∀ i, ch.covector (a P i) =ᵐ[μ] frameSign g i • a P (frameIndex g i)) := by
  obtain ⟨R, ch, hVal, _, _, hMap, hAnti, hCov, hCoeff⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A g
  obtain ⟨_, _, _, D, _, hD⟩ := T3NativeH1Coefficient.quotient_admission G A
  let F (i : Fin 3) : H := Reference.lift G A (P.phi (i + 2)) (P.smooth (i + 2))
  have hValue (u : H) : (Reference.value G A (R u) : Space → ℝ) =ᵐ[μ]
      fun p => Reference.value G A u (ch.map p) := by
    filter_upwards [hVal u] with p hp
    simpa only [hMap p] using hp
  have hFrame (i : Fin 3) : R (F i) = frameSign g i • F (frameIndex g i) :=
    JoinBetaCovarianceGradient.pullback_lift P ch R hValue (i + 2) (frameIndex g i + 2)
      (frameSign g i) (fun p => by rw [hMap, phi_old_law])
  have hRaw (i : Fin 3) : D (F i) =ᵐ[μ] a P i :=
    (hD (F i)).trans (T3NativeH1Coefficient.smooth_raw_ae G A (P.phi (i + 2)) (P.smooth (i + 2)))
  refine ⟨ch, ?_, ?_⟩
  · intro k
    exact CharacterPremiseLaws.beltrami_ae_of_eq ch _ _ _ (GeneratorBeltramiImag.beltrami_imag_holo
      ch hAnti _ _ _ (hCoeff k))
  · intro i
    have h := CharacterPremiseLaws.covector_frame ch D R (hCov D hD) F
      (frameSign g) (frameIndex g) hFrame i
    refine (ChangeComp.covector_congr_ae ch _ _ (hRaw i).symm).trans (h.trans ?_)
    filter_upwards [hRaw (frameIndex g i)] with p hp
    exact congrArg (fun z : ℂ => frameSign g i • z) hp

/-- The three imaginary entries in the source direction signs and the
Z, X, Y row order used by the two-half-turn character identity. -/
theorem imaginary_basis (P : Inputs.Frame G A) (k : Fin 3) :
    entries μ (ν k) (a P) =
      Octahedral.splitting (FormPullback.variation μ (ν 0) (a P 0) (a P 2)) (Octahedral.axis k) := by
  obtain ⟨gX, hX, hAX⟩ := actual_generator P .reciprocal
  obtain ⟨gZ, hZ, hAZ⟩ := actual_generator P .negation
  obtain ⟨gC, hC, hAC⟩ := actual_generator P .cycle
  refine CharacterIdentityAe.basis_entries_ae gX gZ gC ν (a P) hX hZ ?_ ?_ hAX hAZ ?_ k
  · simpa [Generator.sign, Generator.index, neg_one_smul] using hC 0
  · simpa [Generator.sign, Generator.index] using hC 1
  · intro i
    simpa only [frameSign, frameIndex, one_smul] using hAC i

end Bolza.KYBall.JoinSplitNativeBasis
