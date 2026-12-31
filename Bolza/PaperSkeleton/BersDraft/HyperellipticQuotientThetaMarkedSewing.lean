/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaMarkedSide
import Bolza.ThetaFamily.DoubleDecomposition.SewnSides
import Bolza.ThetaFamily.Symmetry.RealizeDescent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaMarkedSewing

open scoped UpperHalfPlane
open Set Topology Model Theta Incidence
open HyperbolicPants.Gluing
open MetricPants.ActualCollars
open MetricPants.CuffLifts (projected_carrier)
open MetricPants.FermiStrips (chart chart_carrier)
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.DoubleDecomposition.SewnSides (sewnCuff)
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open ThetaFamily.Dumbbell.RealizeNativeCuff (axisValue)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Symmetry.RealizeDescent (homeomorph homeomorph_incl)
open ThetaFamily.Symmetry.RealizeDescentCuffs (mixed_eq_iff_of_cuffs)
open HyperellipticQuotientThetaMarkedSide HyperellipticQuotientThetaSideLabels

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D}

private theorem closure_side (hm : ∀ i, Mixed A i) (b : Bool) :
    closure (D.side b) = D.side b ∪ (⋃ i, range (D.curves i).path) := by
  rw [closure_eq_interior_union_frontier, (D.openSide b).interior_eq, theta_side_frontier A hm b]

private theorem axis_range (A : Collars D) (i : Fin 3) :
    range (axisValue A i) = range (D.curves i).path := by
  rw [← projected_carrier A.deck i]
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨chart (A.axis i) (0, s), (chart_carrier (A.axis i) (0, s)).mpr rfl, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨⟨r, s⟩, rfl⟩ := (chart (A.axis i)).surjective z
    have hr : r = 0 := (chart_carrier (A.axis i) (r, s)).mp hz
    subst r
    exact mem_range_self s

private theorem labelled_range {b : Bool} (M : MarkedSide A b) (i : Fin 3) :
    range (fun u => M.map (cuffParam (thetaHexagon l) i u)) = range (D.curves i).path := by
  rw [← axis_range A i]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective u
    change M.map (cuffParam (thetaHexagon l) i
      (v : AddCircle (period (thetaHexagon l) i))) ∈ range (axisValue A i)
    rw [M.cuff_coord i v]
    exact mem_range_self _
  · rintro ⟨s, rfl⟩
    let v : ℝ := angularSign (M.bank i) * (s - M.offset i) * l.val i
    refine ⟨(v : AddCircle (period (thetaHexagon l) i)), ?_⟩
    change M.map (cuffParam (thetaHexagon l) i
      (v : AddCircle (period (thetaHexagon l) i))) = axisValue A i s
    rw [M.cuff_coord i v]
    apply congrArg (axisValue A i)
    dsimp only [v]
    rw [mul_div_cancel_right₀ _ (l.property i).ne']
    cases M.bank i <;> simp [angularSign] <;> ring

private def twists (M : ∀ b, MarkedSide A b) : Triple :=
  fun i => angularSign ((M false).bank i) * l.val i * ((M true).offset i - (M false).offset i)

private theorem cuff_sewing (M : ∀ b, MarkedSide A b) (i : Fin 3)
    (u : AddCircle (period (thetaHexagon l) i)) :
    (M false).map (cuffParam (thetaHexagon l) i u) =
      (M true).map (paired (thetaHexagon l) (twists M) i u) := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective u
  have hb := opposite_theta_bank_signs A i ((M false).bank i) ((M true).bank i)
    ((M false).bank_tag i) ((M true).bank_tag i)
  rw [paired, ThetaFamily.Fold.fold_coe, (M false).cuff_coord, (M true).cuff_coord]
  apply congrArg (axisValue A i)
  unfold twists
  rw [hb]
  cases (M true).bank i <;> simp only [angularSign, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, if_false, if_true] <;>
    field_simp [(l.property i).ne'] <;> ring

/-- The sewing homeomorphism retains the actual cuff labels and the lift on
each of the four hexagons for the intrinsic comparison. -/
structure MarkedSewing (D : PantsDecomposition X l) where
  twist : Triple
  equiv : Double (thetaHexagon l) twist ≃ₜ X.val.carrier
  cuff_image : ∀ i, equiv '' sewnCuff (thetaHexagon l) twist i = range (D.curves i).path
  motion : Bool → Bool → (ℍ ≃ᵢ ℍ)
  piece_map : ∀ b c (p : Piece (thetaHexagon l)),
    equiv (incl (thetaHexagon l) twist b (pieceInclusion (thetaHexagon l) c p)) =
      X.val.projection (motion b c p.val)

/-- The two marked sides descend to an actual theta double. The three
twists are the three differences of initial feet in signed arclength. -/
theorem exists_markedSewing (A : Collars D) (hm : ∀ i, Mixed A i) :
    Nonempty (MarkedSewing D) := by
  let M (b : Bool) := Classical.choice (exists_markedSide A hm b)
  let f (b : Bool) := (M b).map
  have hf (b : Bool) : IsEmbedding (f b) := (M b).embedding
  have hcover : range (f false) ∪ range (f true) = univ := by
    rw [(M false).image, (M true).image, closure_side hm false, closure_side hm true]
    refine eq_univ_of_forall ?_
    intro x
    by_cases hx : x ∈ ⋃ i, range (D.curves i).path
    · exact Or.inl (Or.inr hx)
    · have h : x ∈ D.side false ∪ D.side true := by
        rw [D.complement]
        exact hx
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
  have hinter : range (f false) ∩ range (f true) = ⋃ i, range (D.curves i).path := by
    rw [(M false).image, (M true).image, closure_side hm false, closure_side hm true]
    ext x
    constructor
    · rintro ⟨hx | h, hy | h'⟩
      · exact (disjoint_left.mp D.sides_disjoint hx hy).elim
      · exact h'
      · exact h
      · exact h
    · exact fun hx => ⟨Or.inr hx, Or.inr hx⟩
  let hcross := mixed_eq_iff_of_cuffs f (fun b => (hf b).injective) _
    hinter (labelled_range (M false)) (cuff_sewing M)
  let e := homeomorph f hf hcover hcross
  have he (b : Bool) (p : Pants (thetaHexagon l)) :
      e (incl (thetaHexagon l) (twists M) b p) = f b p :=
    homeomorph_incl f hf hcover hcross b p
  refine ⟨⟨twists M, e, ?_, fun b => (M b).motion, ?_⟩⟩
  · intro i
    rw [sewnCuff, ← labelled_range (M false) i]
    ext x
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, (he false _).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, mem_range_self s, he false _⟩
  · intro b c p
    rw [he]
    exact (M b).map_piece c p

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaMarkedSewing
