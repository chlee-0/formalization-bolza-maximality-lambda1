/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.IntegratedChart.Relative
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.Degree

open CategoryTheory Set Filter Topology TauCeti Relative

abbrev Model := EuclideanSpace ℝ (Fin 6)

variable {M : Type} [TopologicalSpace M]

def boundaryImage (f : C(Disk, M)) : Set M :=
  range (fun b : DiskBoundary => f (boundaryInclusion b))

abbrev BoundaryComplement (f : C(Disk, M)) := ↥((boundaryImage f)ᶜ : Set M)

theorem isCompact_boundaryImage (f : C(Disk, M)) : IsCompact (boundaryImage f) :=
  isCompact_range (f.continuous.comp boundaryInclusion.hom.continuous)

theorem avoids_point (f : C(Disk, M)) (y : BoundaryComplement f) (b : DiskBoundary) :
    f (boundaryInclusion b) ∉ ({y.val} : Set M) :=
  fun hb => y.property ⟨b, hb⟩

/-- Nonvanishing of the image of the mod two relative fundamental class at a point. -/
def nonzero (f : C(Disk, M)) (y : BoundaryComplement f) : Prop :=
  relativeImage f (avoids_point f y) ≠ 0

theorem mem_range_of_nonzero (f : C(Disk, M)) (y : BoundaryComplement f)
    (hy : nonzero f y) : y.val ∈ range f := by
  by_contra h
  exact hy (relativeImage_eq_zero_of_notMem_range f h (avoids_point f y))

/-- Nearby points read the same image class relative to a compact coordinate ball. -/
theorem nonzero_iff_relativeImage_ne_zero (f : C(Disk, M)) {K : Set M}
    (hK : ∀ b : DiskBoundary, f (boundaryInclusion b) ∉ K)
    (z : BoundaryComplement f) (hz : z.val ∈ K)
    (hIso : IsIso (localHomologyRestriction coeff (singleton_subset_iff.2 hz) 6)) :
    nonzero f z ↔ relativeImage f hK ≠ 0 := by
  let res := localHomologyRestriction coeff (singleton_subset_iff.2 hz) 6
  letI resIso : IsIso res := hIso
  have hzero : ConcreteCategory.hom res 0 = 0 := map_zero (ConcreteCategory.hom res)
  have hres : res (relativeImage f hK) = relativeImage f (avoids_point f z) :=
    relativeImage_restrict f (singleton_subset_iff.2 hz) hK
  constructor
  · intro hn h0
    exact hn (hres.symm.trans ((congrArg (ConcreteCategory.hom res) h0).trans hzero))
  · intro hn h0
    apply hn
    apply (ConcreteCategory.bijective_of_isIso res).1
    exact hres.trans (h0.trans hzero.symm)

/-- The mod two degree is locally constant on the complement of the boundary image.
Testing nonvanishing suffices since each local homology group here is a copy of F₂. -/
theorem isLocallyConstant_nonzero [T2Space M] [ChartedSpace Model M]
    (f : C(Disk, M)) : IsLocallyConstant (nonzero f) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro y
  have hopen : IsOpen ((boundaryImage f)ᶜ : Set M) :=
    (isCompact_boundaryImage f).isClosed.isOpen_compl
  obtain ⟨K, hKn, _, hKsub, hIso⟩ :=
    exists_isCompact_subset_mem_nhds_isIso_localHomologyRestriction (E := Model) coeff
      (hopen.mem_nhds y.property) 6
  have hK : ∀ b : DiskBoundary, f (boundaryInclusion b) ∉ K :=
    fun b hb => hKsub hb ⟨b, rfl⟩
  have hyK := mem_of_mem_nhds hKn
  have hloc (z : BoundaryComplement f) (hz : z.val ∈ K) :=
    nonzero_iff_relativeImage_ne_zero f hK z hz (hIso z.val hz)
  have hval : Continuous (Subtype.val : BoundaryComplement f → M) := continuous_subtypeVal
  filter_upwards [hval.continuousAt.eventually hKn] with z hz
  exact propext ((hloc z hz).trans (hloc y hyK).symm)

end Bolza.PaperSkeleton.IntegratedChart.Degree
