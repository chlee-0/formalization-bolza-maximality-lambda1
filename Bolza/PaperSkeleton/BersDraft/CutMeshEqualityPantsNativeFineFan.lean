/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativePatchTrace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeFineFan

open Set Metric Topology MeasureTheory Model Geodesics
open ThinPartFanTriangles ThinPartTriangleSquare ThinPartNativeHalfspaces
open CutMeshPolygonMarks CutMeshClosedFan CutMeshFanBases CutMeshFanCoverage
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTriangleProjection
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativePatchTrace
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}

def fanTriangle (P : MarkedPolygonFamily A D o) (q : FanFace P) : NativeTriangle :=
  ⟨(P.center q.1).val, baseLeft q.2, baseRight q.2⟩

theorem fine_fan_cover (P : MarkedPolygonFamily A D o) (q : FanFace P) (n : ℕ) :
    (⋃ S : (fanTriangle P q).descendants n, S.val.region) = faceDomain P q :=
  NativeTriangle.descendants_cover n (fanTriangle P q)

private theorem compact_fan (P : MarkedPolygonFamily A D o) :
    IsCompact (⋃ q : FanFace P, faceDomain P q) := by
  letI finiteFan : Finite (FanFace P) := fanFace_finite P
  exact isCompact_iUnion fun q => triangle_compact (P.center q.1).val (baseLeft q.2) (baseRight q.2)

/-- A single number of midpoint subdivisions meets the specified affine
radius throughout the realized fan. -/
theorem exists_fine_fan_depth (P : MarkedPolygonFamily A D o) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ (q : FanFace P) (S : NativeTriangle), S ∈ (fanTriangle P q).descendants n →
      dist (coordinates S.y) (coordinates S.x) < δ ∧
        dist (coordinates S.z) (coordinates S.x) < δ := by
  let U := ⋃ q : FanFace P, faceDomain P q
  have hK : IsCompact U := compact_fan P
  obtain ⟨r, hr, hnear⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous coordinates_continuous.continuousOn) δ hδ
  obtain ⟨d, hd⟩ := Metric.isBounded_iff.mp hK.isBounded
  let L := max d 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr hL) (by norm_num : (1 / 2 : ℝ) < 1)
  have hscale : L * (1 / 2 : ℝ) ^ n < r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp hn
  refine ⟨n, fun q S hS => ?_⟩
  let T := fanTriangle P q
  have hmem {z : ℍ} (hz : z ∈ T.region) : z ∈ U := mem_iUnion.mpr ⟨q, hz⟩
  have hT : T.sidesBounded L :=
    ⟨(hd (hmem T.vertices_mem.1) (hmem T.vertices_mem.2.1)).trans (le_max_left _ _),
     (hd (hmem T.vertices_mem.2.1) (hmem T.vertices_mem.2.2)).trans (le_max_left _ _),
     (hd (hmem T.vertices_mem.2.2) (hmem T.vertices_mem.1)).trans (le_max_left _ _)⟩
  have hsub := NativeTriangle.descendant_region_subset hS
  obtain ⟨h₀, _, h₂⟩ := NativeTriangle.descendant_sides hT hS
  have hx : S.x ∈ U := hmem (hsub S.vertices_mem.1)
  have hy : S.y ∈ U := hmem (hsub S.vertices_mem.2.1)
  have hz : S.z ∈ U := hmem (hsub S.vertices_mem.2.2)
  exact ⟨hnear S.y hy S.x hx (by rw [dist_comm S.y S.x]; exact h₀.trans_lt hscale),
    hnear S.z hz S.x hx (h₂.trans_lt hscale)⟩

/-- The finite midpoint family covers each realized fan face. Its triangles
carry native branches and the exact almost-everywhere trace in that face. -/
theorem exists_finite_native_fan_patches (P : MarkedPolygonFamily A D o) :
    ∃ n : ℕ, ∀ q : FanFace P,
      let leaves := (fanTriangle P q).descendants n
      leaves.Finite ∧ (⋃ S : leaves, S.val.region) = faceDomain P q ∧
      ∀ S : leaves, ∃ T : TrianglePatch X, T.x = S.val.x ∧ T.p = S.val.y ∧ T.q = S.val.z ∧
        T.face =ᵐ[Model.volume X]
          {y | ∃ hy : y ∈ cuffComplement c,
            (P.core.compression ⟨y, hy⟩).val ∈ closedFaceMap P q ''
              ((Subtype.val : faceDomain P q → ℍ) ⁻¹' interior S.val.region)} := by
  obtain ⟨δ, hδ, hpatch⟩ := exists_small_fan_triangle_patch_trace P
  obtain ⟨n, hn⟩ := exists_fine_fan_depth P hδ
  refine ⟨n, fun q => ⟨NativeTriangle.descendants_finite n _, fine_fan_cover P q n, ?_⟩⟩
  intro S
  have hsub : S.val.region ⊆ faceDomain P q :=
    NativeTriangle.descendant_region_subset (T := fanTriangle P q) S.property
  have hdet := NativeTriangle.descendant_det_ne (T := fanTriangle P q)
    (fanTriangle_determinant_ne P q.1 q.2) S.property
  have hv := S.val.vertices_mem
  obtain ⟨h₀, h₁⟩ := hn q S.val S.property
  exact hpatch q ⟨S.val.x, hsub hv.1⟩ ⟨S.val.y, hsub hv.2.1⟩ ⟨S.val.z, hsub hv.2.2⟩ h₀ h₁ hdet

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeFineFan
