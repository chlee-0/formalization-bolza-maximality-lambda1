/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
import Bolza.R2EOctagonBelyiSide.DiskModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRootDisk

open Set Metric Topology Function Convexity
open ThinPartFermi (Plane)
open CutMeshCellRealization CutMeshEqualityPantsSimplexSides
open CutMeshEqualityPantsTriangleCoordinates CutMeshEqualityPantsArcAttachment

private abbrev ComplexTriangle := R2EOctagonBelyiSide.DiskModel.triangle

private def shear : Plane ≃ₜ ℂ where
  toFun p := ⟨p.1, p.1 + p.2⟩
  invFun z := (z.re, z.im - z.re)
  left_inv p := Prod.ext rfl (add_sub_cancel_left p.1 p.2)
  right_inv z := Complex.ext rfl (by dsimp; ring)
  continuous_toFun := by
    change Continuous (Complex.equivRealProdCLM.symm ∘
      (fun p : Plane => (p.1, p.1 + p.2)))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (continuous_fst.add continuous_snd))
  continuous_invFun := Complex.continuous_re.prodMk (Complex.continuous_im.sub Complex.continuous_re)

private theorem shear_triangle : shear '' triangle = ComplexTriangle := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    change 0 ≤ p.1 ∧ p.1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 1
    exact ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩
  · intro hz
    refine ⟨(z.re, z.im - z.re), ?_, ?_⟩
    · exact ⟨hz.1, sub_nonneg.mpr hz.2.1, by dsimp; linarith [hz.2.2]⟩
    · exact Complex.ext rfl (by dsimp [shear]; ring)

private theorem triangle_interior_iff (p : Plane) :
    p ∈ interior triangle ↔ p ∈ strictTriangle := by
  have he : p ∈ interior triangle ↔ shear p ∈ interior ComplexTriangle := by
    rw [← shear_triangle, ← shear.image_interior]
    exact ⟨fun hp => ⟨p, hp, rfl⟩,
      fun ⟨q, hq, he⟩ => shear.injective he ▸ hq⟩
  rw [he, R2EOctagonBelyiSide.DiskModel.mem_triangle_interior_iff]
  change (0 < p.1 ∧ p.1 < p.1 + p.2 ∧ p.1 + p.2 < 1) ↔
    (0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1)
  constructor <;> rintro ⟨h₀, h₁, h₂⟩ <;> exact ⟨h₀, by linarith only [h₁], h₂⟩

private theorem triangle_closed : IsClosed triangle :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

private theorem triangle_compact : IsCompact triangle := by
  refine (isCompact_Icc.prod (isCompact_Icc) : IsCompact
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset triangle_closed ?_
  intro p hp
  exact ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩

private theorem triangle_convex : Convex ℝ triangle := by
  intro p hp q hq a b ha hb hab
  change 0 ≤ (a • p + b • q).1 ∧ 0 ≤ (a • p + b • q).2 ∧
    (a • p + b • q).1 + (a • p + b • q).2 ≤ 1
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hp.2.2 ha,
    mul_le_mul_of_nonneg_left hq.2.2 hb, hab]

/-- The root triangle is a closed disk. Its rim consists exactly of
the three labelled sides, as opposed to any identified corner classes. -/
theorem exists_root_disk :
    ∃ E : FaceDomain ≃ₜ Disk, ∀ x,
      (E x).val ∈ sphere (0 : Plane) 1 ↔
        ∃ (i : Fin 3) (t : EdgeDomain), x = StdSimplex.map (sideCorner i) t := by
  have hne : (interior triangle).Nonempty := ⟨(1 / 4, 1 / 4), (triangle_interior_iff _).mpr (by
    change (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) + 1 / 4 < 1
    norm_num)⟩
  obtain ⟨e, _, hd, hr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    triangle_convex hne triangle_compact.isBounded
  rw [triangle_closed.closure_eq] at hd
  let E := triangleChart.trans ((e.image triangle).trans (Homeomorph.setCongr hd))
  refine ⟨E, fun x => ?_⟩
  have he : (E x).val ∈ sphere (0 : Plane) 1 ↔ (triangleChart x).val ∈ frontier triangle := by
    change e (triangleChart x).val ∈ sphere (0 : Plane) 1 ↔ _
    rw [← hr]
    exact ⟨fun ⟨p, hp, he⟩ => e.injective he ▸ hp, fun hp => ⟨_, hp, rfl⟩⟩
  rw [he, triangle_closed.frontier_eq]
  constructor
  · rintro ⟨_, hx⟩
    rcases face_positive_or_side x with h | h
    · exact (hx ((triangle_interior_iff _).mpr ((triangleChart_positive x).mp h))).elim
    · exact h
  · rintro ⟨i, t, rfl⟩
    refine ⟨(triangleChart _).property, ?_⟩
    intro h
    have hpos := ((triangleChart_positive _).mpr ((triangle_interior_iff _).mp h)) (i + 2)
    rw [side_weight_zero] at hpos
    exact (lt_irrefl 0) hpos

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRootDisk
