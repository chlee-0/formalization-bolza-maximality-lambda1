/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionReadout
import Bolza.PeakMarkedChart.PeriodCircle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWindingDescent

open Set Metric Topology Model Geodesics
open ThinPartFermi (Plane)
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open TorusTwoHoledCutModelBoundary
open HighSystoleGeometryBetaPartitionReadout

private theorem model_compact : IsCompact fourHoledRegion := by
  have h₀ : IsClosed {p : Plane | ‖p‖ ≤ 4} := isClosed_le continuous_norm continuous_const
  have hcut (z : Plane) : IsClosed {p : Plane | (1 / 2 : ℝ) ≤ ‖p - z‖} :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hmid : IsClosed {p : Plane | (1 / 2 : ℝ) ≤ ‖p‖} :=
    isClosed_le continuous_const continuous_norm
  have hc : IsClosed fourHoledRegion :=
    h₀.inter ((hcut (-2, 0)).inter (hmid.inter (hcut (2, 0))))
  apply (isCompact_closedBall (0 : Plane) 4).of_isClosed_subset hc
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hp.1

variable {X : Surface} {c d : SimpleGeodesic X}

private theorem project_in_trace_of_modelBank (R : MarkedFourBankReadout c d)
    (i : Fin 2) (b : Bool) {p : fourHoledRegion} (hp : p ∈ modelBank (R.label (i, b))) :
    R.project p ∈ (![range c.path, range d.path] : Fin 2 → Set X.carrier) i := by
  rw [← R.bank_trace i b]
  exact mem_image_of_mem _ hp

private theorem project_surjective (R : MarkedFourBankReadout c d) : Function.Surjective R.project := by
  intro x
  by_cases hc : x ∈ range c.path
  · have hx : x ∈ R.project '' modelBank (R.label (0, false)) := by
      rw [R.bank_trace]
      exact hc
    obtain ⟨p, _, h⟩ := hx
    exact ⟨p, h⟩
  · by_cases hd : x ∈ range d.path
    · have hx : x ∈ R.project '' modelBank (R.label (1, false)) := by
        rw [R.bank_trace]
        exact hd
      obtain ⟨p, _, h⟩ := hx
      exact ⟨p, h⟩
    · obtain ⟨p, hp⟩ := R.interiorEquiv.surjective ⟨x, fun h => h.elim hc hd⟩
      refine ⟨⟨p.val, interior_subset p.property⟩, (R.project_interior p).trans ?_⟩
      exact congrArg (fun z : ↥((range c.path ∪ range d.path)ᶜ) => z.val) hp

private theorem project_fibre_on_other_complement (R : MarkedFourBankReadout c d)
    (F : C(fourHoledRegion, UnitAddCircle))
    (hF : ∀ b p, p ∈ modelBank (R.label (0, b)) → F p = 0)
    {p q : fourHoledRegion} (hp : R.project p ∉ range d.path) (he : R.project p = R.project q) :
    F p = F q := by
  have zero_on_cuff (z : fourHoledRegion) (hz : R.project z ∈ range c.path)
      (hd : R.project z ∉ range d.path) : F z = 0 := by
    have hn : z.val ∉ interior fourHoledRegion := by
      intro h
      apply (R.interiorEquiv ⟨z.val, h⟩).property
      refine Or.inl ?_
      rwa [← R.project_interior ⟨z.val, h⟩]
    obtain ⟨i, hi⟩ := (not_mem_interior_iff_mem_bank z).mp hn
    obtain ⟨⟨j, b⟩, rfl⟩ := R.label.surjective i
    fin_cases j
    · exact hF b z hi
    · exact (hd (project_in_trace_of_modelBank R 1 b hi)).elim
  by_cases hc : R.project p ∈ range c.path
  · exact (zero_on_cuff p hc hp).trans (zero_on_cuff q (he ▸ hc) (he ▸ hp)).symm
  · have inside_of_off (z : fourHoledRegion) (hc : R.project z ∉ range c.path)
        (hd : R.project z ∉ range d.path) : z.val ∈ interior fourHoledRegion := by
      by_contra h
      obtain ⟨i, hi⟩ := (not_mem_interior_iff_mem_bank z).mp h
      obtain ⟨⟨j, b⟩, rfl⟩ := R.label.surjective i
      fin_cases j
      · exact hc (project_in_trace_of_modelBank R 0 b hi)
      · exact hd (project_in_trace_of_modelBank R 1 b hi)
    have hpi := inside_of_off p hc hp
    have hqi := inside_of_off q (he ▸ hc) (he ▸ hp)
    have hsub : R.interiorEquiv ⟨p.val, hpi⟩ = R.interiorEquiv ⟨q.val, hqi⟩ := by
      apply Subtype.ext
      exact (R.project_interior ⟨p.val, hpi⟩).symm.trans
        (he.trans (R.project_interior ⟨q.val, hqi⟩))
    have hpq : p = q := by
      apply Subtype.ext
      exact congrArg (Subtype.val : ↥(interior fourHoledRegion) → Plane) (R.interiorEquiv.injective hsub)
    rw [hpq]

/-- A circle map constant on both banks of the retained cuff descends
after gluing those banks. The other cuff is still removed. -/
theorem exists_winding_map_off_other (R : MarkedFourBankReadout c d)
    (hcd : Disjoint (range c.path) (range d.path))
    (F : C(fourHoledRegion, UnitAddCircle)) (hF : ∀ b p, p ∈ modelBank (R.label (0, b)) → F p = 0) :
    ∃ G : C(↥((range d.path)ᶜ), UnitAddCircle),
      (∀ (p : fourHoledRegion) (h : R.project p ∉ range d.path), G ⟨R.project p, h⟩ = F p) ∧
      ∀ y : ↥((range d.path)ᶜ), y.val ∈ range c.path → G y = 0 := by
  letI modelCompact : CompactSpace fourHoledRegion := isCompact_iff_compactSpace.mp model_compact
  let S := (range d.path)ᶜ
  let q : C(↥(R.project ⁻¹' S), ↥S) :=
    ⟨S.restrictPreimage R.project, R.project.continuous.restrictPreimage⟩
  have hclosed : IsClosedMap q := R.project.continuous.isClosedMap.restrictPreimage S
  have hsur : Function.Surjective q := by
    intro y
    obtain ⟨p, hp⟩ := project_surjective R y.val
    have hmem : R.project p ∈ S := by rw [hp]; exact y.property
    exact ⟨⟨p, hmem⟩, Subtype.ext hp⟩
  have hq : IsQuotientMap q := hclosed.isQuotientMap q.continuous hsur
  let f : C(↥(R.project ⁻¹' S), UnitAddCircle) :=
    ⟨fun p => F p.val, F.continuous.comp continuous_subtypeVal⟩
  have he : Function.FactorsThrough f q := by
    intro p p' h
    exact project_fibre_on_other_complement R F hF p.property
      (congrArg (fun y : ↥S => y.val) h)
  let G := IsQuotientMap.lift (f := q) hq f he
  have hg (p : fourHoledRegion) (h : R.project p ∉ range d.path) :
      G ⟨R.project p, h⟩ = F p := by
    have hcomp := IsQuotientMap.lift_comp (f := q) hq f he
    exact congrArg (fun A : C(↥(R.project ⁻¹' S), UnitAddCircle) => A ⟨p, h⟩) hcomp
  refine ⟨G, hg, fun y hy => ?_⟩
  have hm : y.val ∈ R.project '' modelBank (R.label (0, false)) := by
    rw [R.bank_trace]
    exact hy
  obtain ⟨p, hp, hpy⟩ := hm
  have hd : R.project p ∉ range d.path := by
    rw [hpy]
    exact disjoint_left.mp hcd hy
  have eq : (⟨R.project p, hd⟩ : ↥S) = y := Subtype.ext hpy
  rw [← eq, hg]
  exact hF false p hp

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaWindingDescent
