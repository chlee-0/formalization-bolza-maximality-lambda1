/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.FirstTriple
import Bolza.SpectralTrace.LineNativeExclusion
import Bolza.SpectralTrace.PlaneNativeExclusion
import Bolza.SpectralTrace.RotationGapEnergy
import Bolza.SpectralTrace.RotationGapProjection

/-! The first eigenspace of the marked Bolza curve is one copy of the rotation representation. The premises are an ordered weak
eigenbasis, `96/25 < e 6`, and one vector of the rotation isotypic span with energy below `96/25`. No multiplicity statement and no
bound for the fourth slot are used. `H`, `J`, `D` are the form domain, its inclusion in `L²` and the Dirichlet form. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.FirstTripleNative

open GluedCurve MeasureTheory Module
open scoped InnerProductSpace
open BolzaTriangleGeometryIndex (reduceDeck)
open BolzaTriangleGeometryQuotient (deckQuotient abstractProjection)
open EigenRegularityNative (eigenspaceAt nativeVolume)
open FirstEigenspace.Deck (pullback pullback_mem_eigenspace eigenspaceAction)
open NativeOctahedralRowsRepresentation (rho)
open NativeSectorEquivarianceIntertwiner (intertwinerSpan)
open R2FMetricTransport (geometry)
open SigmaLiftBase (markedComparison)
open SmallRepresentation (Stable Relations)
open TauCeti (TriangleGroup)

private abbrev G := geometry markedComparison
local notation "L2" => Lp ℝ 2 (nativeVolume G)
local notation "U" => pullback markedComparison
local notation "Tρ" => RhoLiftBase.Intertwiner markedComparison
local notation "X" => abstractProjection (TriangleGroup.x 8 3 2)
local notation "Y" => abstractProjection (TriangleGroup.y 8 3 2)
local notation "Z" => abstractProjection (TriangleGroup.z 8 3 2)

theorem relations : Relations (U X) (U Y) (U Z) where
  eight := by rw [← map_pow, ← map_pow, TriangleGroup.x_pow, map_one, map_one]
  three := by rw [← map_pow, ← map_pow, TriangleGroup.y_pow, map_one, map_one]
  two := by rw [← map_pow, ← map_pow, TriangleGroup.z_pow, map_one, map_one]
  product := by rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, TriangleGroup.z_mul_y_mul_x, map_one, map_one]

theorem pullback_inner (d : deckQuotient) (x y : L2) : ⟪U d x, U d y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (BolzaTriangleGeometryDeckAction.curveDeckAction markedComparison d⁻¹)
    (NativeDeckLiftVolume.deck_measurePreserving markedComparison d⁻¹)).inner_map_map x y

variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)

/-- A subspace of an eigenspace that is stable under the two generators does not have dimension one or two. -/
theorem no_small {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 4) {S : Submodule ℝ L2} (hS : S ≤ eigenspaceAt G A x)
    (hq : Stable S (U X)) (hc : Stable S (U Y)) : finrank ℝ S ≠ 1 ∧ finrank ℝ S ≠ 2 := by
  let S' : Submodule ℝ (eigenspaceAt G A x) := S.comap (eigenspaceAt G A x).subtype
  have hd : finrank ℝ S' = finrank ℝ S := (Submodule.comapSubtypeEquivOfLe hS).finrank_eq
  have hf (h : finrank ℝ S ≠ 0) : FiniteDimensional ℝ S' := FiniteDimensional.of_finrank_pos (by omega)
  have hs (h : finrank ℝ S ≠ 0) : ∀ d, Stable S' (eigenspaceAction markedComparison A x d) := by
    have := hf h
    exact PlaneExclusion.stable_of_generators _ (by rw [← map_pow, TriangleGroup.x_pow, map_one]) (by rw [← map_pow, TriangleGroup.y_pow, map_one])
      PlaneNativeExclusion.deck_generators (fun v hv => hq _ hv) fun v hv => hc _ hv
  exact ⟨fun h => LineNativeExclusion.not_invariant_line A hx.ne' hx4 S' (hd.trans h) (hs (by omega)),
    fun h => PlaneNativeExclusion.not_invariant_plane A hx.ne' hx4 S' (hd.trans h) (hs (by omega))⟩

section Form
variable {H : Type*} [AddCommGroup H] [Module ℝ H] (J : H →ₗ[ℝ] L2) (D : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
  (hsymm : ∀ v t, D v t = D t v) (hnonneg : ∀ v, 0 ≤ D v v)
include hsymm

/-- The full weak equation separates the eigenspaces. -/
theorem eigenspaces_orthogonal (hweak : ∀ (x : ℝ) (v : L2), v ∈ eigenspaceAt G A x → ∃ u : H, J u = v ∧ ∀ t, D u t = x * ⟪v, J t⟫_ℝ)
    (x y : ℝ) (hxy : x ≠ y) : eigenspaceAt G A x ⟂ eigenspaceAt G A y := by
  refine Submodule.isOrtho_iff_inner_eq.mpr fun v hv t ht => ?_
  obtain ⟨u, rfl, hu⟩ := hweak x v hv
  obtain ⟨r, rfl, hr⟩ := hweak y t ht
  have h := hsymm u r
  rw [hu, hr, real_inner_comm] at h
  rw [real_inner_comm]
  exact (mul_eq_zero.mp (show (x - y) * ⟪J r, J u⟫_ℝ = 0 by linarith)).resolve_left (sub_ne_zero.mpr hxy)

include hnonneg

/-- A vector of the rotation isotypic span with energy below `q`, orthogonal to the constant, gives a nonzero intertwiner into one eigenspace below `q`. -/
theorem exists_low_intertwiner (b : HilbertBasis ℕ ℝ L2) (e : ℕ → ℝ) (w : ℕ → H) (hw : ∀ n, J (w n) = b n)
    (heq : ∀ n v, D (w n) v = e n * ⟪b n, J v⟫_ℝ) (u : H) (hu : J u ∈ intertwinerSpan ((rho markedComparison).comp reduceDeck) U)
    (hu0 : ⟪b 0, J u⟫_ℝ = 0) (hbe : ∀ n, b n ∈ eigenspaceAt G A (e n)) {q : ℝ} (hq : 0 ≤ q) (hlt : D u u < q * ‖J u‖ ^ 2) :
    ∃ n, n ≠ 0 ∧ e n < q ∧ ∃ T : Tρ, T ≠ 0 ∧ ∀ v, T v ∈ eigenspaceAt G A (e n) := by
  by_contra hno
  refine hlt.not_ge (RotationGapEnergy.lower_bound J D b e w hsymm hnonneg hw heq u q hq fun n hn => ?_)
  rcases eq_or_ne n 0 with rfl | h0
  · exact hu0
  · refine (Submodule.mem_orthogonal _ _).mp (RotationGapProjection.orthogonal_of_no_intertwiner A (e n) (fun T hT => ?_) hu) _ (hbe n)
    by_contra hT0
    exact hno ⟨n, h0, hn, T, hT0, hT⟩

/-- The first eigenspace is the range of one rotation intertwiner, and its dimension is three. -/
theorem first_eigenspace_rho (b : HilbertBasis ℕ ℝ L2) (e : ℕ → ℝ) (w : ℕ → H) (hw : ∀ n, J (w n) = b n)
    (heq : ∀ n v, D (w n) v = e n * ⟪b n, J v⟫_ℝ) (hmono : Monotone e) (h0 : e 0 = 0) (h1 : 0 < e 1) (h6 : 96 / 25 < e 6)
    (hbe : ∀ n, b n ∈ eigenspaceAt G A (e n))
    (hweak : ∀ (x : ℝ) (v : L2), v ∈ eigenspaceAt G A x → ∃ u : H, J u = v ∧ ∀ t, D u t = x * ⟪v, J t⟫_ℝ)
    (hfin : ∀ x, FiniteDimensional ℝ (eigenspaceAt G A x))
    (u : H) (hu : J u ∈ intertwinerSpan ((rho markedComparison).comp reduceDeck) U) (hu0 : ⟪b 0, J u⟫_ℝ = 0)
    (hlt : D u u < 96 / 25 * ‖J u‖ ^ 2) :
    finrank ℝ (eigenspaceAt G A (e 1)) = 3 ∧ e 1 < 96 / 25 ∧
      ∃ T : Tρ, T ≠ 0 ∧ LinearMap.range T.toLinearMap = eigenspaceAt G A (e 1) := by
  obtain ⟨n, hn, hnL, T, hT, hTm⟩ := exists_low_intertwiner A J D hsymm hnonneg b e w hw heq u hu hu0 hbe (by norm_num) hlt
  have stable (d : deckQuotient) : Stable (LinearMap.range T.toLinearMap) (U d) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨(rho markedComparison).comp reduceDeck d v, DFunLike.congr_fun (T.isIntertwining' d) v⟩
  have h := FirstTriple.first_eigenspace relations (pullback_inner X) (pullback_inner Y) b hmono h0 h1 h6 (eigenspaceAt G A) hfin
    (fun x v hv => pullback_mem_eigenspace markedComparison A X x v hv) (fun x v hv => pullback_mem_eigenspace markedComparison A Y x v hv)
    hbe (eigenspaces_orthogonal A J D hsymm hweak)
    (fun x hx hxL S hS hq hc => (no_small A hx (hxL.trans (by norm_num)) hS hq hc).1)
    (fun x hx hxL S hS hq hc => (no_small A hx (hxL.trans (by norm_num)) hS hq hc).2) hn hnL.le (K := LinearMap.range T.toLinearMap)
    (by rintro _ ⟨v, rfl⟩; exact hTm v)
    (fun h => hT (Representation.IntertwiningMap.ext (LinearMap.range_eq_bot.mp h)))
    ((LinearMap.finrank_range_le _).trans (by simp)) (stable X) (stable Y)
  exact ⟨h.2.2, h.1.trans_lt hnL, T, hT, h.2.1.symm⟩

end Form

end Bolza.SpectralTrace.FirstTripleNative

#print axioms Bolza.SpectralTrace.FirstTripleNative.relations
#print axioms Bolza.SpectralTrace.FirstTripleNative.pullback_inner
#print axioms Bolza.SpectralTrace.FirstTripleNative.no_small
#print axioms Bolza.SpectralTrace.FirstTripleNative.eigenspaces_orthogonal
#print axioms Bolza.SpectralTrace.FirstTripleNative.exists_low_intertwiner
#print axioms Bolza.SpectralTrace.FirstTripleNative.first_eigenspace_rho
