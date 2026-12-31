/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoLiftBase
import Bolza.SpectralTrace.RhoLiftSurfaceIntegral
import Bolza.SpectralTrace.SigmaLiftMeasure
import Bolza.SpectralTrace.SigmaModeDomainBase

/-! The lifted coordinates as an L² vector on the doubled chamber. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoLiftL2

open GluedCurve MeasureTheory
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open SigmaModeDomainBase (DomainL2)
open SigmaLiftBase (nativeVolume)
open SigmaLiftMeasure (projection_quasiMeasurePreserving)
open SigmaLiftTiles (polygon_subset)
open RhoLiftBase (Intertwiner lift)
open scoped UpperHalfPlane BigOperators

local notation "F" => orientedFundamentalPolygon
local notation "e" => Pi.basisFun ℝ (Fin 3)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))
variable (T : Intertwiner B)

def nativeProduct (U : Intertwiner B) (x : Space) : ℝ :=
  ∑ i, (T (e i)) x * (U (e i)) x

theorem nativeProduct_integrable (U : Intertwiner B) :
    Integrable (nativeProduct B T U) (nativeVolume B) := by
  unfold nativeProduct
  exact integrable_finsetSum _ fun i _ => (Lp.memLp (T (e i))).integrable_mul (Lp.memLp (U (e i)))

private theorem norm_lift_sq (z : ℍ) :
    ‖(WithLp.toLp 2 (lift B T z) : EuclideanSpace ℂ (Fin 3))‖ ^ 2 =
      nativeProduct B T T ((geometry B).projection z) := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℂ), nativeProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.toLp_apply, lift, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two]

private theorem lift_memLp : MemLp (fun z => (WithLp.toLp 2 (lift B T z) :
    EuclideanSpace ℂ (Fin 3))) 2 (volume.restrict F) := by
  have hn : MemLp (fun x : Space => (WithLp.toLp 2 (fun i => ((T (e i)) x : ℂ)) :
      EuclideanSpace ℂ (Fin 3))) 2 (nativeVolume B) := by
    apply MemLp.of_eval_piLp
    intro i
    let f := T (e i)
    exact MemLp.ae_eq (NativeSectorEquivarianceL2.realToComplex_ae (nativeVolume B) f)
      (Lp.memLp (NativeSectorEquivarianceL2.realToComplex (nativeVolume B) f))
  have ha := hn.aestronglyMeasurable.comp_quasiMeasurePreserving (projection_quasiMeasurePreserving B)
  apply (memLp_two_iff_integrable_sq_norm ha.restrict).mpr
  have hi := (RhoLiftSurfaceIntegral.surface_integral B _ (nativeProduct_integrable B T T)).1
  refine Integrable.congr (hi.mono_set polygon_subset) (Filter.Eventually.of_forall ?_)
  intro z
  exact (norm_lift_sq B T z).symm

def liftL2 : DomainL2 F (Fin 3) := (lift_memLp B T).toLp _

theorem liftL2_ae :
    (liftL2 B T : ℍ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume.restrict F]
      fun z => WithLp.toLp 2 (lift B T z) :=
  (lift_memLp B T).coeFn_toLp

end Bolza.SpectralTrace.RhoLiftL2
