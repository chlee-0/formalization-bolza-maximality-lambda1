/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.ResidualError
import Bolza.KYBall.ResidualUniformError
import Bolza.KYBall.NativeWeakRadial
import Bolza.KYBall.FirstEigenRepresentative
import Bolza.KYBall.HLineMinMax

/-! The native residual controls the mass, Dirichlet and uniform
errors of the same reference-frame column. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeResidualTransfer

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "M" => Reference.mass G A
local notation "D" => Reference.energy G A
local notation "val" => Reference.value G A
local notation "Λ" => BolzaSpectralInput.lambdaB G A

/-- Apply the residual bounds and the disk estimate to the same native
error representative. The class gap is imposed on the orthogonal
remainder of the trial. -/
theorem errors_of_native_residual (p h : Reference.H1 G A) (lam : ℝ)
    (hp : M p p = 1) (hh : M h h = 1) (halign : 0 ≤ M p h)
    (heig : ∀ t, D p t = lam * M p t)
    (hgap : let b := h - M p h • p; 8 * M b b ≤ D b b)
    (r : Lp ℝ 2 μ) (hr : ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ))
    (hweak : ∀ t, D h t - (3.83888726 : ℝ) * M h t = inner ℝ r (val t))
    (v d : Space → ℝ) (hv : MemLp v 2 μ) (hd : MemLp d 2 μ)
    (hvalue : hv.toLp v = val (h - p))
    (hΔ : hd.toLp d = r + (3.83888726 : ℝ) • hv.toLp v +
      ((3.83888726 : ℝ) - lam) • val p)
    (hDisk : sSup (Set.range (fun x => |v x|)) ≤
      (6 / 10) * NativeDiskTransfer.nativeL2 G v + (3 / 10) * NativeDiskTransfer.nativeL2 G d) :
    M (h - p) (h - p) ≤ (25 / 1000000000 : ℝ) ^ 2 ∧
      D (h - p) (h - p) ≤ (7 / 100000000 : ℝ) ^ 2 ∧
      sSup (Set.range (fun x => |v x|)) < (1 / 10000000 : ℝ) := by
  obtain ⟨hmass, henergy⟩ :=
    ResidualError.native_ky_errors p h lam hp hh halign heig hgap r hr hweak
  refine ⟨hmass, henergy, ?_⟩
  have hnorm (t : Reference.H1 G A) : M t t = ‖val t‖ ^ 2 := by
    change inner ℝ (val t) (val t) = ‖val t‖ ^ 2
    exact real_inner_self_eq_norm_sq _
  have hφ : ‖val p‖ = 1 := by
    have hsq : ‖val p‖ ^ 2 = (1 : ℝ) ^ 2 := by rw [← hnorm p, hp, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have he : ‖hv.toLp v‖ ≤ 25 / 1000000000 := by
    rw [hvalue]
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    exact (hnorm (h - p)).symm.trans_le hmass
  have hrnorm : ‖r‖ ≤ 48 / 1000000000 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    exact hr.trans (by norm_num)
  have hdecomp : val h = val p + hv.toLp v := by
    rw [hvalue]
    change val h = val p + (val h - val p)
    abel
  have hproj :=
    ResidualError.native_projected_residual p h lam 3.83888726 (hv.toLp v) r
      hdecomp heig hweak
  exact ResidualUniformError.uniform_error_of_projected_residual G v d hv hd
    (val p) r lam hφ he hrnorm hproj hΔ hDisk

/-- The weak trial equation and a C¹ representative of the column error
supply the native weak Laplacian and its disk estimate. -/
theorem errors_of_native_residual_c1 (p h : Reference.H1 G A) (lam : ℝ)
    (hp : M p p = 1) (hh : M h h = 1) (halign : 0 ≤ M p h)
    (heig : ∀ t, D p t = lam * M p t)
    (hgap : let b := h - M p h • p; 8 * M b b ≤ D b b)
    (r : Lp ℝ 2 μ) (hr : ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ))
    (hweak : ∀ t, D h t - (3.83888726 : ℝ) * M h t = inner ℝ r (val t))
    (v : Space → ℝ) (hv : MemLp v 2 μ) (hvalue : hv.toLp v = val (h - p))
    (hC1 : ContDiffOn ℝ 1 (v ∘ G.projection ∘ UpperHalfPlane.ofComplex)
      UpperHalfPlane.upperHalfPlaneSet) :
    M (h - p) (h - p) ≤ (25 / 1000000000 : ℝ) ^ 2 ∧
      D (h - p) (h - p) ≤ (7 / 100000000 : ℝ) ^ 2 ∧
      sSup (Set.range (fun x => |v x|)) < (1 / 10000000 : ℝ) := by
  let load : Lp ℝ 2 μ := r + (3.83888726 : ℝ) • hv.toLp v +
    ((3.83888726 : ℝ) - lam) • val p
  let d : Space → ℝ := load
  have hd : MemLp d 2 μ := Lp.memLp load
  have hload : hd.toLp d = load := Lp.toLp_coeFn load hd
  have hval : (fun x => val (h - p) x) =ᵐ[μ] v := by
    rw [← hvalue]
    exact hv.coeFn_toLp
  have hvalsub : hv.toLp v = val h - val p := hvalue
  have herror (t : Reference.H1 G A) : D (h - p) t = inner ℝ (hd.toLp d) (val t) := by
    have htrial := hweak t
    have href := heig t
    change D h t - (3.83888726 : ℝ) * inner ℝ (val h) (val t) = _ at htrial
    change D p t = lam * inner ℝ (val p) (val t) at href
    rw [hload]
    simp only [map_sub, LinearMap.sub_apply, load, hvalsub, inner_add_left, inner_sub_left,
      real_inner_smul_left]
    linear_combination htrial - href
  obtain ⟨hSup, hNorm⟩ := NativeWeakRadial.disk_bound_of_weak G A
    (DiskEmbedding.bolza_injRadiusAtLeastOne G) (h - p) v d hv hd hval hC1 herror
  exact errors_of_native_residual p h lam hp hh halign heig hgap r hr hweak
    v d hv hd hvalue hload (hSup.trans hNorm)

/-- Use the smooth representative of the actual first eigencolumn and a
native C¹ trial in the same H¹ form. The class gap and the trial's weak
residual equation apply to their given H¹ elements. -/
theorem errors_of_first_residual_trial (p h : Reference.H1 G A)
    (hfirst : val p ∈ BolzaSpectralInput.eigenspace G A)
    (hp : M p p = 1) (hh : M h h = 1) (halign : 0 ≤ M p h)
    (hgap : let b := h - M p h • p; 8 * M b b ≤ D b b)
    (r : Lp ℝ 2 μ) (hr : ‖r‖ ^ 2 ≤ (23 / 10 ^ 16 : ℝ))
    (hweak : ∀ t, D h t - (3.83888726 : ℝ) * M h t = inner ℝ r (val t))
    (trial : Space → ℝ) (htrialAE : trial =ᵐ[μ] (val h : Space → ℝ))
    (htrial : ContMDiff 𝓘(ℝ, ThinPartFermi.Plane) 𝓘(ℝ, ℝ) 1 trial) :
    ∃ φ : Space → ℝ, Continuous φ ∧ φ =ᵐ[μ] (val p : Space → ℝ) ∧
      M (h - p) (h - p) ≤ (25 / 1000000000 : ℝ) ^ 2 ∧
      D (h - p) (h - p) ≤ (7 / 100000000 : ℝ) ^ 2 ∧
      sSup (Set.range (fun x => |trial x - φ x|)) < (1 / 10000000 : ℝ) := by
  obtain ⟨u, hu, hE⟩ := SpectralTrace.EigenRegularityNative.eigenspace_weak G A
    (e := Λ) hfirst
  have hup : u = p := Subtype.ext hu
  have heig (t : Reference.H1 G A) : D p t = Λ * M p t := by
    calc
      D p t = D u t := congrArg (fun w : Reference.H1 G A => D w t) hup.symm
      _ = Λ * M p t := by
        rw [HLineMinMax.energy_eq_dirichlet]
        exact hE t
  obtain ⟨φ, hφ, hφAE, hs, _⟩ := FirstEigenRepresentative.exists_representative G A hfirst
  let v : Space → ℝ := fun x => trial x - φ x
  have hae : (val (h - p) : Space → ℝ) =ᵐ[μ] v := by
    change (val h - val p : Lp ℝ 2 μ) =ᵐ[μ] v
    filter_upwards [Lp.coeFn_sub (val h) (val p), htrialAE, hφAE] with x hx htx hφx
    change (val h - val p : Lp ℝ 2 μ) x = trial x - φ x
    rw [hx, Pi.sub_apply, htx, hφx]
  have hv : MemLp v 2 μ := (memLp_congr_ae hae).mp (Lp.memLp (val (h - p)))
  have hvalue : hv.toLp v = val (h - p) := Lp.ext (hv.coeFn_toLp.trans hae.symm)
  have ht := NativeUpperSmooth.contDiffOn_of_contMDiff G htrial
  have hC1 : ContDiffOn ℝ 1 (v ∘ G.projection ∘ UpperHalfPlane.ofComplex)
      UpperHalfPlane.upperHalfPlaneSet :=
    ht.sub (hs.of_le (by simp))
  exact ⟨φ, hφ, hφAE, errors_of_native_residual_c1 p h Λ
    hp hh halign heig hgap r hr hweak v hv hvalue hC1⟩

end Bolza.KYBall.NativeResidualTransfer

#print axioms Bolza.KYBall.NativeResidualTransfer.errors_of_native_residual
#print axioms Bolza.KYBall.NativeResidualTransfer.errors_of_native_residual_c1
#print axioms Bolza.KYBall.NativeResidualTransfer.errors_of_first_residual_trial
