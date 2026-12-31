/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.NativeDeckLiftCyclic
import Bolza.SpectralTrace.BolzaTriangleGeometryHyperelliptic
import Bolza.R2EOctagonBelyiSide.PeripheralComparison

/-! Identify the arithmetic centre turn by positive peripheral monodromy
on the two actual ordinary coverings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonQuarterMarking

open Set Topology GluedCurve Complex
open scoped UpperHalfPlane
open R2CCyclicCoverIdentification
open R2CCyclicCoverIdentification.Base (U Z projection sub_one_ne_zero)
open R2CCyclicCoverIdentification.Covering (projection_isCoveringMap)
open R2DCurvePeripheralMonodromy.Loops (basePt loop0 periph0 fullTurn)
open R2DCurvePeripheralMonodromy.Fiber (zeta8 fiberPoint fiberPoint_surjective fiberPoint_add_coord)
open R2EOctagonBelyiSide.Action (XOct pOct r)
open R2EOctagonBelyiSide.Character (q)
open R2EOctagonBelyiSide.Deck (DeckGroup q_smul_pOct)
open R2EOctagonBelyiSide.CommonBase (RegularOctagon regularProjection regularProjection_covering)
open R2EOctagonBelyiSide.OrdinaryComparison (regularProjection_beta)
open R2EOctagonBelyiSide.DeckMonodromy (fiberDeck regularDeck_stabilizer)
open R2EOctagonBelyiSide.PeripheralComparison (ordinary_base_fiber_nonempty monodromy_center_deck)
open R2EOctagonBelyiSide.ComparisonFibers (curve_regular_values)
open R2EOctagonBelyiSide.RegularCover (smul_injective_at)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient betaOct)
open R2FMetricTransport.Base (BiholomorphicComparison)
open SpectralTrace.BolzaTriangleGeometryHyperelliptic (exists_deck_of_beta_preserving)
open SpectralTrace.NativeDeckLiftCyclic (quarter_betaC)

private theorem zeta8_eq_zeta : zeta8 = GlobalQuarter.zeta := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hn : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : 0 < (2 : ℝ))).ne'
  unfold zeta8 fullTurn GlobalQuarter.zeta
  rw [show (2 * (Real.pi : ℂ) * I) / 8 = ((Real.pi / 4 : ℝ) : ℂ) * I by
    push_cast
    ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  apply (eq_div_iff hn).mpr
  linear_combination ((1 + I) / 2) * h2

private theorem cyclic_quarter (k : ZMod 8) :
    (curveToCyclic.symm (fiberPoint (k + 1)).val).val =
      GlobalQuarter.homeomorph (curveToCyclic.symm (fiberPoint k).val).val := by
  have hy := fiberPoint_add_coord k 1
  simp only [Nat.cast_one, pow_one, zeta8_eq_zeta] at hy
  change (curveToCyclic.symm (fiberPoint (k + 1)).val).val =
    GlobalQuarter.quarter (curveToCyclic.symm (fiberPoint k).val).val
  rw [curveToCyclic_symm_val, curveToCyclic_symm_val, GlobalQuarter.restriction]
  apply congrArg (inclusion false)
  apply Subtype.ext
  have hp : ((basePt : U) : ℂ) - 1 ≠ 0 := sub_one_ne_zero basePt
  change (((fiberPoint (k + 1)).val.val.2) ^ 2 / ((basePt : ℂ) - 1),
      (fiberPoint (k + 1)).val.val.2) =
    (I * ((fiberPoint k).val.val.2 ^ 2 / ((basePt : ℂ) - 1)), GlobalQuarter.zeta *
      (fiberPoint k).val.val.2)
  rw [hy, mul_pow, GlobalQuarter.zeta_sq]
  apply Prod.ext
  · dsimp only
    field_simp [hp]
    <;> ring
  · dsimp only
    exact mul_comm _ _

private def cyclicComparison {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N)) :
    C(RegularOctagon N, Z) :=
  ⟨fun x => curveToCyclic ⟨F.homeomorph x.val, by
      have hb : betaC (F.homeomorph x.val) = betaOct N x.val := congrFun F.beta_comp x.val
      rw [Set.mem_preimage, curve_regular_values, hb]
      exact x.property⟩,
    curveToCyclic.continuous.comp
      ((F.homeomorph.continuous.comp continuous_subtypeVal).subtype_mk _)⟩

private theorem cyclicComparison_projection {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (x : RegularOctagon N) :
    projection (cyclicComparison F x) = regularProjection N x := by
  let y : RestrictedCurve := ⟨F.homeomorph x.val, (by
    have hb : betaC (F.homeomorph x.val) = betaOct N x.val := congrFun F.beta_comp x.val
    rw [Set.mem_preimage, curve_regular_values, hb]
    exact x.property)⟩
  change projection (curveToCyclic y) = regularProjection N x
  apply Subtype.ext
  apply OnePoint.coe_eq_coe.mp
  change baseInclusion (projection (curveToCyclic y)) = baseInclusion (regularProjection N x)
  have hproj : projection (curveToCyclic y) = curveProjection y :=
    congrFun projection_comp_curveToCyclic y
  rw [hproj, curveProjection_spec, regularProjection_beta]
  exact congrFun F.beta_comp x.val

private theorem cyclicComparison_inverse {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (x : RegularOctagon N) :
    (curveToCyclic.symm (cyclicComparison F x)).val = F.homeomorph x.val := by
  change (curveToCyclic.symm (curveToCyclic ⟨F.homeomorph x.val, _⟩)).val = _
  rw [curveToCyclic.symm_apply_apply]

private theorem positive_peripheral_matches {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (a : R2EOctagonBelyiSide.CommonBase.Fiber N) :
    F.homeomorph (q r • a.val.val) = GlobalQuarter.homeomorph (F.homeomorph a.val.val) := by
  let S := cyclicComparison F
  let b : R2DCurvePeripheralMonodromy.Fiber.Fiber :=
    ⟨S a.val, (cyclicComparison_projection F a.val).trans a.property⟩
  obtain ⟨k, hk⟩ := fiberPoint_surjective b
  let cov := regularProjection_covering N
  let Γ := cov.liftPath loop0.toContinuousMap a.val (loop0.source.trans a.property.symm)
  have hΓ := cov.liftPath_lifts loop0.toContinuousMap a.val (loop0.source.trans a.property.symm)
  have hstart := cov.liftPath_zero loop0.toContinuousMap a.val (loop0.source.trans a.property.symm)
  have hpath : projection ∘ S.comp Γ = loop0 := by
    funext t
    change projection (S (Γ t)) = loop0 t
    rw [cyclicComparison_projection]
    exact congrFun hΓ t
  have hs0 : S.comp Γ 0 = b.val := congrArg S hstart
  have hsource := cov.monodromy_eq_apply_one (γ := loop0) (e := a) (Γ := Γ) hΓ hstart
  change (R2EOctagonBelyiSide.CommonBase.monodromy N periph0 a).val = Γ 1 at hsource
  rw [monodromy_center_deck] at hsource
  have htarget := projection_isCoveringMap.monodromy_eq_apply_one (γ := loop0)
    (e := b) (Γ := S.comp Γ) hpath hs0
  change (R2DCurvePeripheralMonodromy.monodromy periph0 b).val = S (Γ 1) at htarget
  rw [← hk, R2DCurvePeripheralMonodromy.monodromy_periph0, ← hsource] at htarget
  have hbranch (t : RegularOctagon N) := cyclicComparison_inverse F t
  calc
    F.homeomorph (q r • a.val.val) =
        (curveToCyclic.symm (S (fiberDeck N (q r) a).val)).val :=
      (hbranch (fiberDeck N (q r) a).val).symm
    _ = (curveToCyclic.symm (fiberPoint (k + 1)).val).val := by rw [htarget]
    _ = GlobalQuarter.homeomorph (F.homeomorph a.val.val) := by
      rw [cyclic_quarter, hk]
      exact congrArg GlobalQuarter.homeomorph (hbranch a.val)

/-- The positive arithmetic centre turn is the algebraic quarter-turn
in the same Belyi comparison. -/
theorem rotation_projects {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (z : ℍ) :
    F.homeomorph (pOct ((r : ℍ ≃ᵢ ℍ) z)) = GlobalQuarter.homeomorph (F.homeomorph (pOct z)) := by
  let J : XOct → XOct := F.homeomorph.symm ∘ GlobalQuarter.homeomorph ∘ F.homeomorph
  have hJ : Continuous J :=
    F.homeomorph.symm.continuous.comp
      (GlobalQuarter.homeomorph.continuous.comp F.homeomorph.continuous)
  have hβ (x : XOct) : betaOct N (J x) = betaOct N x := by
    change (octagonQuotient N).beta (J x) = (octagonQuotient N).beta x
    rw [← congrFun F.beta_comp (J x), ← congrFun F.beta_comp x]
    change betaC (F.homeomorph (F.homeomorph.symm (GlobalQuarter.homeomorph (F.homeomorph x)))) = _
    rw [F.homeomorph.apply_symm_apply]
    exact congrFun quarter_betaC (F.homeomorph x)
  obtain ⟨d, hd⟩ := exists_deck_of_beta_preserving N J hJ hβ
  have hact (x : XOct) : F.homeomorph (d • x) =
      GlobalQuarter.homeomorph (F.homeomorph x) := by
    rw [← hd]
    exact F.homeomorph.apply_symm_apply _
  obtain ⟨a⟩ := ordinary_base_fiber_nonempty N
  have he : d = q r := by
    apply smul_injective_at a.val.val (regularDeck_stabilizer N a.val)
    exact F.homeomorph.injective
      ((hact a.val.val).trans (positive_peripheral_matches F a).symm)
  rw [← q_smul_pOct, ← he]
  exact hact (pOct z)

end Bolza.KYBall.OctagonQuarterMarking

#print axioms Bolza.KYBall.OctagonQuarterMarking.rotation_projects
