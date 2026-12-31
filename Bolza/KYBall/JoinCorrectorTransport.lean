/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EnergyFrame
import Bolza.GeneratorBeltramiAction

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinCorrectorTransport

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped Manifold BigOperators

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A

abbrev z (P : Inputs.Frame G A) (i : Fin 3) : H :=
  Reference.lift G A (Inputs.Z P i) (Inputs.smooth_Z P i)

theorem z_sum (P : Inputs.Frame G A) : ∑ i, z P i = 0 := by
  rw [Fin.sum_univ_three]
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  apply Subtype.ext
  let v : Fin 3 → Lp ℝ 2 μ := fun i => val (z P i)
  change v 0 + v 1 + v 2 = 0
  apply Lp.ext
  have hz (i : Fin 3) : (v i : Space → ℝ) =ᵐ[μ] Inputs.Z P i :=
    T3AxialBaseline.liftSmooth_ae G A (Inputs.Z P i) (Inputs.smooth_Z P i)
  filter_upwards [Lp.coeFn_add (v 0 + v 1) (v 2), Lp.coeFn_add (v 0) (v 1),
    Lp.coeFn_zero ℝ 2 μ, hz 0, hz 1, hz 2] with p hA hB h0 hz0 hz1 hz2
  simp only [Pi.add_apply, Pi.zero_apply] at hA hB h0
  rw [hA, hB, h0, hz0, hz1, hz2]
  change (P.phi 1 p ^ 2 - P.phi 2 p ^ 2) + (P.phi 2 p ^ 2 - P.phi 0 p ^ 2) +
    (P.phi 0 p ^ 2 - P.phi 1 p ^ 2) = 0
  ring

/-- Pass a pointwise law for two smooth representatives to their native H1 lifts. -/
theorem lift_pullback (ch : FormPullback.Change μ) (R : H →ₗ[ℝ] H)
    (hVal : ∀ u, (val (R u) : Space → ℝ) =ᵐ[μ] fun p => val u (ch.map p))
    (f g : Space → ℝ) (hf : Reference.Smooth f) (hg : Reference.Smooth g)
    (a : ℝ) (hfg : ∀ p, f (ch.map p) = a * g p) :
    R (Reference.lift G A f hf) = a • Reference.lift G A g hg := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let u := Reference.lift G A f hf
  let v := Reference.lift G A g hg
  apply Subtype.ext
  change val (R u) = a • val v
  apply Lp.ext
  have hu : (val u : Space → ℝ) =ᵐ[μ] f := T3AxialBaseline.liftSmooth_ae G A f hf
  have hv : (val v : Space → ℝ) =ᵐ[μ] g := T3AxialBaseline.liftSmooth_ae G A g hg
  filter_upwards [hVal u, ch.preserving.quasiMeasurePreserving.ae_eq_comp hu,
    hv, Lp.coeFn_smul a (val v)] with p h₁ h₂ h₃ h₄
  change val (R u) p = (a • val v : Lp ℝ 2 μ) p
  change val u (ch.map p) = f (ch.map p) at h₂
  change (a • val v : Lp ℝ 2 μ) p = a * val v p at h₄
  rw [h₁, h₂, hfg p, h₄, h₃]

private theorem z_cycle (P : Inputs.Frame G A) (p : Space) (i : Fin 3) :
    Inputs.Z P i (GeneratorTransport.Generator.cycle.homeomorph p) = Inputs.Z P (i + 2) p := by
  have h (j : Fin 3) :
      P.phi j (GeneratorTransport.Generator.cycle.homeomorph p) = P.phi (j + 2) p := by
    rw [P.rotation]
    fin_cases j <;> norm_num [SphereGeneratorAction.matrix, Octahedral.cycle, Fin.sum_univ_three]
  simp only [Inputs.Z, h, add_right_comm i 1 2]

/-- Both reference Gram forms respect the actual cyclic permutation of the correctors. -/
theorem cyclic (P : Inputs.Frame G A) :
    (∀ i j, Reference.mass G A (z P i) (z P j) =
      Reference.mass G A (z P (i + 2)) (z P (j + 2))) ∧
    (∀ i j, Reference.energy G A (z P i) (z P j) =
      Reference.energy G A (z P (i + 2)) (z P (j + 2))) := by
  obtain ⟨R, ch, hVal, hEnergy, hMass, hMap, _, _, _⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A .cycle
  have hVal' (u : H) : (val (R u) : Space → ℝ) =ᵐ[μ] fun p => val u (ch.map p) := by
    filter_upwards [hVal u] with p hp
    simpa only [hMap p] using hp
  have hz (i : Fin 3) : R (z P i) = z P (i + 2) := by
    simpa only [one_smul] using lift_pullback ch R hVal' (Inputs.Z P i)
      (Inputs.Z P (i + 2)) (Inputs.smooth_Z P i) (Inputs.smooth_Z P (i + 2)) 1
      (fun p => by rw [hMap p, z_cycle, one_mul])
  constructor
  · intro i j
    simpa only [hz] using (hMass (z P i) (z P j)).symm
  · intro i j
    simpa only [hz] using (hEnergy (z P i) (z P j)).symm

end Bolza.KYBall.JoinCorrectorTransport
