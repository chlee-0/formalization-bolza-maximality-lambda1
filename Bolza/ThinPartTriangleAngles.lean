/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartTriangleDirections

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartTriangleAngles
open Topology Set MeasureTheory
open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartTriangleBoundary ThinPartTriangleDirections
open ThinPartTriangleSquare (determinant triangle_compact)
open ThinPartFanTriangles ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartCellSides

/-- Actual unit incoming velocity at the second endpoint. -/
def incoming (x p : ℍ) : Plane := p.im • direction x p 1
/-- The metric angle from the actual incoming tangent to the next outgoing tangent. -/
def exterior (x p q : ℍ) : ℝ :=
  Real.arccos (ThinPartFermi.upperMetric p (incoming x p) (outgoing p q))

theorem exterior_arccos (x p q : ℍ) :
    exterior x p q=Real.arccos (Real.cos (angle p q 0-angle x p 1)) := by
  unfold exterior
  congr 1
  dsimp [incoming,outgoing,direction,ThinPartFermi.upperMetric]
  rw [Real.cos_sub]
  field_simp [p.im_ne_zero]

theorem incoming_reverse (x p : ℍ) (hne : x≠p) : incoming x p= -outgoing p x := by
  rw [incoming,endpoint_direction_reverse x p hne,outgoing,smul_neg]

theorem exterior_corner (x p q : ℍ) (hne : x≠p) : exterior x p q=Real.pi-corner p x q := by
  rw [exterior,incoming_reverse x p hne]
  have he : ThinPartFermi.upperMetric p (-outgoing p x) (outgoing p q)=
      -ThinPartFermi.upperMetric p (outgoing p x) (outgoing p q) := by
    dsimp [ThinPartFermi.upperMetric]
    ring
  rw [he,Real.arccos_neg]
  rfl

theorem corner_comm (x p q : ℍ) : corner x p q=corner x q p := by
  rw [corner,corner,outgoing_pairing,outgoing_pairing,Real.cos_sub,Real.cos_sub]
  congr 1
  ring

/-- The strict triangle orientation determines the actual positive exterior-turn branch. -/
theorem exterior_sin_pos (x p q : ℍ) (hd : 0<determinant x p q) :
    0<Real.sin (angle p q 0-angle x p 1) := by
  have hv := determinant_vertices x p q (ne_of_gt hd)
  have hh := endpoint_direction_reverse x p hv.1
  have hc := congrArg Prod.fst hh
  have hs := congrArg Prod.snd hh
  change Real.cos (angle x p 1)= -Real.cos (angle p x 0) at hc
  change Real.sin (angle x p 1)= -Real.sin (angle p x 0) at hs
  have hp := outgoing_sin_pos p q x (by rwa [determinant_cyclic])
  rw [Real.sin_sub] at hp ⊢
  rw [hc,hs]
  nlinarith

/-- The lower half of the chosen direction branch uses the strict lexicographic endpoint order (re,-im). -/
def low (x p : ℍ) : Prop := x.re<p.re ∨ (x.re=p.re ∧ p.im<x.im)

instance low_decidable (x p : ℍ) : Decidable (low x p) := Classical.propDecidable _

theorem low_irrefl (x : ℍ) : ¬low x x := by simp [low]

theorem low_trans (x p q : ℍ) (hxp : low x p) (hpq : low p q) : low x q := by
  rcases hxp with hx|⟨hx,hi⟩ <;> rcases hpq with hp|⟨hp,hj⟩
  · exact Or.inl (lt_trans hx hp)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨hx.trans hp,lt_trans hj hi⟩

theorem low_total (x p : ℍ) (hne : x≠p) : low x p ∨ low p x := by
  rcases lt_trichotomy x.re p.re with h|h|h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy p.im x.im with hi|hi|hi
    · exact Or.inl (Or.inr ⟨h,hi⟩)
    · exact (hne (UpperHalfPlane.ext_re_im h hi.symm)).elim
    · exact Or.inr (Or.inr ⟨h.symm,hi⟩)
  · exact Or.inr (Or.inl h)

/-- A genuine closed triangle has both direction sectors, derived from the actual endpoint order. -/
theorem low_cycle (x p q : ℍ) (hd : determinant x p q≠0) :
    (low x p ∨ low p q ∨ low q x) ∧ (¬low x p ∨ ¬low p q ∨ ¬low q x) := by
  have hv := determinant_vertices x p q hd
  constructor
  · by_contra hn
    push_neg at hn
    have hpx := (low_total x p hv.1).resolve_left hn.1
    have hqp := (low_total p q hv.2.2).resolve_left hn.2.1
    have hxq := (low_total q x (Ne.symm hv.2.1)).resolve_left hn.2.2
    exact low_irrefl x (low_trans x p x (low_trans x q p hxq hqp) hpx)
  · by_contra hn
    push_neg at hn
    exact low_irrefl x (low_trans x q x (low_trans x p q hn.1 hn.2.1) hn.2.2)

/-- Full edge angle lifts occupy the actual half-circle sectors, including vertical endpoint ties. -/
theorem angle_sector (x p : ℍ) (hne : x≠p) (r : ℝ) :
    if low x p then -Real.pi/2≤angle x p r ∧ angle x p r<Real.pi/2
    else Real.pi/2≤angle x p r ∧ angle x p r<3*Real.pi/2 := by
  have h0 := Real.neg_pi_div_two_lt_arctan
    (((edgeMap x p r).1-ThinPartTriangleBoundary.circleCenter x p)/(edgeMap x p r).2)
  have h1 := Real.arctan_lt_pi_div_two
    (((edgeMap x p r).1-ThinPartTriangleBoundary.circleCenter x p)/(edgeMap x p r).2)
  by_cases hx : x.re<p.re
  · have hl : low x p := Or.inl hx
    simp only [if_pos hl,angle,if_pos hx,edgePhase]
    constructor <;> linarith
  · by_cases hp : p.re<x.re
    · have hl : ¬low x p := by rintro (hh|⟨hh,_⟩) <;> linarith
      simp only [if_neg hl,angle,if_neg hx,if_pos hp,edgePhase]
      constructor <;> linarith
    · have he : x.re=p.re := le_antisymm (le_of_not_gt hp) (le_of_not_gt hx)
      have hi : x.im≠p.im := by intro hh; exact hne (UpperHalfPlane.ext_re_im he hh)
      by_cases hh : x.im<p.im
      · have hl : ¬low x p := by simp [low,he,not_lt_of_ge hh.le]
        simp only [if_neg hl,angle,if_neg hx,if_neg hp,if_pos hh]
        constructor <;> linarith [Real.pi_pos]
      · have hh' : p.im<x.im := lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm hi)
        have hl : low x p := Or.inr ⟨he,hh'⟩
        simp only [if_pos hl,angle,if_neg hx,if_neg hp,if_neg hh]
        constructor <;> linarith [Real.pi_pos]

/-- Principal positive turns between two fixed half-circle sectors have exactly the indicated wrap. -/
theorem sector_turn (a b : ℝ) (L M : Prop) [Decidable L] [Decidable M]
    (ha : if L then -Real.pi/2≤a ∧ a<Real.pi/2 else Real.pi/2≤a ∧ a<3*Real.pi/2)
    (hb : if M then -Real.pi/2≤b ∧ b<Real.pi/2 else Real.pi/2≤b ∧ b<3*Real.pi/2)
    (hs : 0<Real.sin (b-a)) :
    Real.arccos (Real.cos (b-a))=b-a+(if ¬L ∧ M then 2*Real.pi else 0) := by
  have small (hlo : -Real.pi<b-a) (hhi : b-a<Real.pi) : 0<b-a := by
    by_contra hn
    have hh := Real.sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt hn) hlo.le
    linarith
  by_cases hL : L <;> by_cases hM : M <;> simp only [hL,hM,ite_true,ite_false] at ha hb ⊢
  · have hp := small (by linarith) (by linarith)
    rw [Real.arccos_cos hp.le (by linarith)]
    simp
  · have hp : 0<b-a := by linarith
    have ht : b-a<Real.pi := by
      by_contra hn
      have hh := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := b-a-2*Real.pi)
        (by linarith) (by linarith [le_of_not_gt hn])
      rw [Real.sin_sub_two_pi] at hh
      linarith
    rw [Real.arccos_cos hp.le ht.le]
    simp
  · have ht : b-a< -Real.pi := by
      by_contra hn
      have hh := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := b-a)
        (by linarith) (le_of_not_gt hn)
      linarith
    have hp : 0<b-a+2*Real.pi := by linarith
    have hq : b-a+2*Real.pi<Real.pi := by linarith
    rw [← Real.cos_add_two_pi (b-a),Real.arccos_cos hp.le hq.le]
    simp
  · have hp := small (by linarith) (by linarith)
    rw [Real.arccos_cos hp.le (by linarith)]
    simp

theorem exterior_branch (x p q : ℍ) (hd : 0<determinant x p q) :
    exterior x p q=angle p q 0-angle x p 1+
      (if ¬low x p ∧ low p q then 2*Real.pi else 0) := by
  have hv := determinant_vertices x p q (ne_of_gt hd)
  rw [exterior_arccos]
  exact sector_turn _ _ (low x p) (low p q) (angle_sector x p hv.1 1)
    (angle_sector p q hv.2.2 0) (exterior_sin_pos x p q hd)

theorem three_wraps (L M N : Prop) [Decidable L] [Decidable M] [Decidable N]
    (hn : (L∨M∨N) ∧ (¬L∨¬M∨¬N)) :
    (if ¬L ∧ M then 2*Real.pi else 0)+(if ¬M ∧ N then 2*Real.pi else 0)+
      (if ¬N ∧ L then 2*Real.pi else 0)=2*Real.pi := by
  by_cases hL : L <;> by_cases hM : M <;> by_cases hN : N <;> simp_all <;> ring

/-- The actual three-corner turn is derived from tangent branches and endpoint order, not assumed. -/
theorem triangle_total_turn (x p q : ℍ) (hd : 0<determinant x p q) :
    exterior x p q+exterior p q x+exterior q x p=
      2*Real.pi+((volume : Measure ℍ) (ThinPartFanTriangles.triangle x p q)).toReal := by
  have h1 := exterior_branch x p q hd
  have h2 := exterior_branch p q x (by rwa [determinant_cyclic])
  have h3 := exterior_branch q x p (by rwa [determinant_cyclic,determinant_cyclic])
  have hw := three_wraps (low x p) (low p q) (low q x) (low_cycle x p q (ne_of_gt hd))
  have ha := triangle_area_edge_turns x p q hd
  linarith

/-- Actual triangle angle-area law for original metric corners and original Gram area. -/
theorem triangle_angle_area (x p q : ℍ) (hd : 0<determinant x p q) :
    ((volume : Measure ℍ) (ThinPartFanTriangles.triangle x p q)).toReal=
      Real.pi-(corner x p q+corner p q x+corner q x p) := by
  have hv := determinant_vertices x p q (ne_of_gt hd)
  have ht := triangle_total_turn x p q hd
  rw [exterior_corner x p q hv.1,exterior_corner p q x hv.2.2,
    exterior_corner q x p (Ne.symm hv.2.1),corner_comm p x q,corner_comm q p x,corner_comm x q p] at ht
  linarith


theorem determinant_swap (x p q : ℍ) : determinant x q p= -determinant x p q := by
  dsimp [determinant]
  ring

/-- Swapping the actual endpoint choices preserves the literal barycentric region. -/
theorem triangle_swap (x p q : ℍ) : triangle x p q=triangle x q p := by
  have hs (a b : ℍ) : triangle x a b ⊆ triangle x b a := by
    rintro z ⟨u,v,hu,hv,huv,hz⟩
    refine ⟨v,u,hv,hu,by linarith,?_⟩
    rw [hz]
    have he : (1-u-v:ℝ)=1-v-u := by ring
    rw [he]
    abel
  exact Subset.antisymm (hs p q) (hs q p)

/-- Actual corner strictness is independent of the choice of endpoint orientation. -/
theorem corner_strict_of_det_ne (x p q : ℍ) (hd : determinant x p q≠0) :
    0<corner x p q ∧ corner x p q<Real.pi := by
  rcases lt_or_gt_of_ne hd with hn|hp
  · have hh := corner_strict x q p (by rw [determinant_swap]; linarith)
    rwa [corner_comm x q p] at hh
  · exact corner_strict x p q hp

/-- Original hyperbolic triangle angle-area law, with no coherent endpoint orientation premise. -/
theorem triangle_angle_area_unoriented (x p q : ℍ) (hd : determinant x p q≠0) :
    ((volume : Measure ℍ) (triangle x p q)).toReal=
      Real.pi-(corner x p q+corner p q x+corner q x p) := by
  rcases lt_or_gt_of_ne hd with hn|hp
  · have hh := triangle_angle_area x q p (by rw [determinant_swap]; linarith)
    rw [← triangle_swap x p q,corner_comm x q p,corner_comm q p x,corner_comm p x q] at hh
    linarith
  · exact triangle_angle_area x p q hp

/-- Each genuine triangle has area strictly below pi, using actual positive metric corners. -/
theorem triangle_area_lt_pi (x p q : ℍ) (hd : determinant x p q≠0) :
    ((volume : Measure ℍ) (triangle x p q)).toReal<Real.pi := by
  rw [triangle_angle_area_unoriented x p q hd]
  have hx := (corner_strict_of_det_ne x p q hd).1
  have hp : 0≤corner p q x := Real.arccos_nonneg _
  have hq : 0≤corner q x p := Real.arccos_nonneg _
  linarith

/-- The actual complete volume is the derived angle deficit, rather than a supplied area axiom. -/
theorem triangle_volume_angles (x p q : ℍ) (hd : determinant x p q≠0) :
    (volume : Measure ℍ) (triangle x p q)=
      ENNReal.ofReal (Real.pi-(corner x p q+corner p q x+corner q x p)) := by
  rw [← triangle_angle_area_unoriented x p q hd]
  exact (ENNReal.ofReal_toReal (triangle_compact x p q).measure_lt_top.ne).symm

/-- Actual native quotient Gram area is the finite sum of the genuine fan's metric angle deficits. -/
theorem quotient_angle_area (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    [CompactSpace (Ambient Γ)] (x : ℍ) :
    ThinPartAmbientVolume.metricVolume Γ h univ=
      ∑' g : sides Γ x, ENNReal.ofReal (Real.pi-
        (corner x (sideStart Γ h x g) (sideEnd Γ h x g)+
         corner (sideStart Γ h x g) (sideEnd Γ h x g) x+
         corner (sideEnd Γ h x g) x (sideStart Γ h x g))) := by
  rw [quotient_triangle_area Γ h x]
  exact tsum_congr (fun g => triangle_volume_angles x _ _
    (ThinPartTriangleSquareArea.side_determinant_ne Γ h x g))

end Bolza.ThinPartTriangleAngles
