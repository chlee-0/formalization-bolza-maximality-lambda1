/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CutClosedCollar
public import Bolza.PaperSkeleton.MetricPants.SignedCuffArcLengths

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SignedCuffPeriodCut

open Set Topology Model Theta
open MetricPants.ActualCollars MetricPants.LiftedSides MetricPants.BoundaryOrbits
open MetricPants.CutPieceCover MetricPants.CutArcLift MetricPants.CutCollarLift
open MetricPants.CutClosedCollar MetricPants.SignedCuffArcLengths MetricPants.FermiStrips
open MetricPants.CutCollarPeriod MetricPants.CutSideHomeomorph ThinPartFermiQuotient
open ClosedGeodesicsLoops
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b} {q : Adjacent A b}

def boundaryAt (T : InwardLift hz q) (t : ℝ) : Cut A b z :=
  cutProject X.val _ ⟨rawPoint T 0 t, (T.boundary.incident (rawPoint_zero T t)).1⟩

theorem rawPoint_zero_eq_cuffPoint (T : InwardLift hz q) (t : ℝ) :
    rawPoint T 0 t = cuffPoint q T.motion t := by
  unfold rawPoint cuffPoint
  have h : signedRadius q.val.2 0 = 0 := by cases q.val.2 <;> simp [signedRadius]
  rw [h, chart_axis]

theorem mem_axis_iff_rawPoint_zero (T : InwardLift hz q) (x : ℍ) :
    x ∈ T.boundary.axis ↔ ∃ t : ℝ, rawPoint T 0 t = x := by
  constructor
  · rw [← T.axis_eq, liftedAxis]
    rintro ⟨w, hw, rfl⟩
    let e := chart (A.axis q.val.1)
    have hw' : e (e.symm w) ∈ Straightening.Carriers.carrier (A.deck.element q.val.1) := by
      rw [e.apply_symm_apply]
      exact hw
    have h0 := (chart_carrier (A.axis q.val.1) (e.symm w)).mp hw'
    refine ⟨(e.symm w).2, ?_⟩
    rw [rawPoint_zero_eq_cuffPoint, cuffPoint, ← chart_axis]
    apply congrArg (T.motion : ℍ ≃ᵢ ℍ)
    have he : ((0 : ℝ), (e.symm w).2) = e.symm w := Prod.ext h0.symm rfl
    exact (congrArg e he).trans (e.apply_symm_apply w)
  · rintro ⟨t, rfl⟩
    exact rawPoint_zero T t

theorem boundaryAt_mem (T : InwardLift hz q) (t : ℝ) :
    boundaryAt T t ∈ signedBoundary hz q := by
  unfold boundaryAt
  exact (projects_into_signed_boundary_iff hz q _).mpr
    ⟨T.boundary, T.signed_label, rawPoint_zero T t⟩

private theorem forget_boundaryAt (T : InwardLift hz q) (t : ℝ) :
    forgetCut X.val (piece X.val (D.side b) z) (boundaryAt T t) =
      X.val.projection (chart (A.axis q.val.1) (signedRadius q.val.2 0, t)) := by
  unfold boundaryAt
  rw [forgetCut_proj]
  exact projection_invariant X.val T.motion _

theorem boundaryAt_eq_iff (T : InwardLift hz q) (s t : ℝ) :
    boundaryAt T s = boundaryAt T t ↔ (s : UnitAddCircle) = (t : UnitAddCircle) := by
  constructor
  · intro h
    have hp := congrArg (forgetCut X.val (piece X.val (D.side b) z)) h
    rw [forget_boundaryAt T s, forget_boundaryAt T t] at hp
    have hrad : |signedRadius q.val.2 0| < A.width := by
      rw [abs_signedRadius q.val.2 (le_refl 0)]
      exact A.positive
    obtain ⟨n, hn⟩ := projected_fermi_period q.val.1
      (p := (signedRadius q.val.2 0, s)) (p' := (signedRadius q.val.2 0, t)) hrad hrad hp
    have ht : t = s + (n : ℝ) := congrArg Prod.snd hn
    have hcoords : ((0 : ℝ), t) = (0, s + (n : ℝ)) := Prod.ext rfl ht
    have he := (plane_projection_eq_iff (0, s) (0, t)).mpr ⟨n, hcoords⟩
    exact congrArg (fun p : ℝ × UnitAddCircle => p.2) he
  · intro h
    have he : ThinPartFermiVolume.projection (0, s) = ThinPartFermiVolume.projection (0, t) := by
      exact congrArg (fun p : UnitAddCircle => ((0 : ℝ), p)) h
    obtain ⟨n, hn⟩ := (plane_projection_eq_iff (0, s) (0, t)).mp he
    have ht : t = s + (n : ℝ) := congrArg Prod.snd hn
    unfold boundaryAt
    refine (cutProject_eq_iff X.val _ _ _).mpr ⟨⟨_, cuff_period_stabilizes T n⟩, ?_⟩
    exact (rawPoint_moved T n 0 s).trans (congrArg (rawPoint T 0) ht.symm)

theorem mem_signedBoundary_iff (T : InwardLift hz q) (p : Cut A b z) :
    p ∈ signedBoundary hz q ↔ ∃ t, boundaryAt T t = p := by
  constructor
  · rintro ⟨U, hU, u, hu, rfl⟩
    have he : (Quotient.mk (orbitSetoid A b z) T.boundary) = Quotient.mk _ U :=
      (orbitEquivAdjacent A b z hz).injective (T.signed_label.trans hU.symm)
    obtain ⟨_, k, hk⟩ := Quotient.exact he
    have humem : u.val ∈ (k.val : ℍ ≃ᵢ ℍ) '' T.boundary.axis := hk.symm ▸ hu
    obtain ⟨v, hv, huv⟩ := humem
    obtain ⟨t, ht⟩ := (mem_axis_iff_rawPoint_zero T v).mp hv
    refine ⟨t, ?_⟩
    unfold boundaryAt
    refine (cutProject_eq_iff X.val _ _ u).mpr ⟨k, ?_⟩
    change (k.val : ℍ ≃ᵢ ℍ) (rawPoint T 0 t) = u.val
    rw [ht]
    exact huv
  · rintro ⟨t, rfl⟩
    exact boundaryAt_mem T t

private theorem period_injOn (T : InwardLift hz q) (s : ℝ) :
    InjOn (boundaryAt T) (Ico s (s + 1)) := by
  intro x hx y hy h
  have hc := (boundaryAt_eq_iff T x y).mp h
  have he := congrArg (AddCircle.equivIco (1 : ℝ) s) hc
  rw [AddCircle.equivIco_coe_eq hx, AddCircle.equivIco_coe_eq hy] at he
  exact congrArg Subtype.val he

private theorem boundaryAt_in_period (T : InwardLift hz q) (s : ℝ) (p : Cut A b z)
    (hp : p ∈ signedBoundary hz q) :
    ∃ t ∈ Ico s (s + 1), boundaryAt T t = p := by
  obtain ⟨u, rfl⟩ := (mem_signedBoundary_iff T p).mp hp
  let v := AddCircle.equivIco (1 : ℝ) s (u : UnitAddCircle)
  refine ⟨v.val, v.property, (boundaryAt_eq_iff T _ _).mpr ?_⟩
  exact AddCircle.coe_equivIco

private theorem cuff_arc_union (T : InwardLift hz q) {s t : ℝ} (hst : s < t) (hts : t < s + 1) :
    signedBoundary hz q \ {boundaryAt T s, boundaryAt T t} =
      boundaryAt T '' Ioo s t ∪ boundaryAt T '' Ioo t (s + 1) := by
  have hs : s ∈ Ico s (s + 1) := ⟨le_rfl, lt_add_of_pos_right s zero_lt_one⟩
  have ht : t ∈ Ico s (s + 1) := ⟨hst.le, hts⟩
  ext p
  constructor
  · rintro ⟨hp, hne⟩
    obtain ⟨v, hv, rfl⟩ := boundaryAt_in_period T s p hp
    have hv₀ : s < v := lt_of_le_of_ne hv.1 (fun h => hne (Or.inl (congrArg (boundaryAt T) h.symm)))
    rcases lt_trichotomy v t with h | h | h
    · exact Or.inl ⟨v, ⟨hv₀, h⟩, rfl⟩
    · exact False.elim (hne (Or.inr (congrArg (boundaryAt T) h)))
    · exact Or.inr ⟨v, ⟨h, hv.2⟩, rfl⟩
  · intro h
    have h' : ∃ v ∈ Ico s (s + 1), v ≠ s ∧ v ≠ t ∧ boundaryAt T v = p := by
      rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact ⟨v, ⟨hv.1.le, hv.2.trans hts⟩, hv.1.ne', hv.2.ne, rfl⟩
      · exact ⟨v, ⟨(hst.trans hv.1).le, hv.2⟩, (hst.trans hv.1).ne', hv.1.ne', rfl⟩
    obtain ⟨v, hv, hvs, hvt, rfl⟩ := h'
    refine ⟨boundaryAt_mem T v, ?_⟩
    rintro (h | h)
    · exact hvs (period_injOn T s hv hs h)
    · exact hvt (period_injOn T s hv ht h)

theorem signed_cuff_split_at_feet (T : InwardLift hz q) {p₀ p₁ : Cut A b z}
    (h₀ : p₀ ∈ signedBoundary hz q) (h₁ : p₁ ∈ signedBoundary hz q) (hne : p₀ ≠ p₁) :
    ∃ s t : ℝ, s < t ∧ t < s + 1 ∧ boundaryAt T s = p₀ ∧ boundaryAt T t = p₁ ∧
      signedBoundary hz q \ {p₀, p₁} =
        boundaryAt T '' Ioo s t ∪ boundaryAt T '' Ioo t (s + 1) := by
  obtain ⟨s, hs⟩ := (mem_signedBoundary_iff T p₀).mp h₀
  obtain ⟨t, ht, he⟩ := boundaryAt_in_period T s p₁ h₁
  have hst : s < t := lt_of_le_of_ne ht.1 (fun h => hne (hs.symm.trans ((congrArg (boundaryAt T) h).trans he)))
  exact ⟨s, t, hst, ht.2, hs, he, by rw [← hs, ← he]; exact cuff_arc_union T hst ht.2⟩

end Bolza.PaperSkeleton.MetricPants.SignedCuffPeriodCut
