/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaIdealApproach
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaDiskBanks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaIdealReadout

open Metric Set TauCeti
open Model ClosedGeodesics HyperbolicPolygons.Lines
open Straightening.AnnulusLift
open ThinPartUniformizingAction ThinPartCayleySchwarz
open HighSystoleGeometryBetaDiskBanks HighSystoleGeometryBetaIdealApproach
open scoped UpperHalfPlane ComplexConjugate

private theorem cayley_real_norm (r : ℝ) : ‖toDisk UpperHalfPlane.I (r : ℂ)‖ = 1 := by
  have he : conj ((r : ℂ) - Complex.I) = (r : ℂ) - conj Complex.I := by simp
  have hn : ((r : ℂ) - conj Complex.I) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
  change ‖((r : ℂ) - Complex.I) / ((r : ℂ) - conj Complex.I)‖ = 1
  rw [norm_div, ← he, Complex.norm_conj]
  apply div_self
  apply norm_ne_zero_iff.mpr
  intro h
  apply hn
  rw [← he, h]
  simp

private theorem cayley_real_height (r : ℝ) :
    (toDisk UpperHalfPlane.I (r : ℂ)).im = (-2 * r) / Complex.normSq ((r : ℂ) + Complex.I) := by
  change (((r : ℂ) - Complex.I) / ((r : ℂ) - conj Complex.I)).im = _
  rw [Complex.conj_I, sub_neg_eq_add, Complex.div_im]
  congr 1
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem cayley_real_re_height_neg {a r : ℝ} (h : 0 < a * r) :
    a * (toDisk UpperHalfPlane.I (r : ℂ)).im < 0 := by
  have hn : (r : ℂ) + Complex.I ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
  rw [cayley_real_height, ← mul_div_assoc]
  apply div_neg_of_neg_of_pos
  · nlinarith only [h]
  · exact Complex.normSq_pos.mpr hn

private def diskApproach {L : GeodesicLine} {u : ℍ} (P : IdealApproach L u) : C(unitInterval, ℂ) :=
  ⟨fun t => toDisk UpperHalfPlane.I (P.arc t),
    by
      change Continuous (fun t => (P.arc t - Complex.I) / (P.arc t - conj Complex.I))
      apply (P.arc.continuous.sub continuous_const).div (P.arc.continuous.sub continuous_const)
      intro t he
      change P.arc t - conj Complex.I = 0 at he
      have h := congrArg Complex.im he
      simp only [Complex.conj_I, sub_neg_eq_add, Complex.add_im, Complex.I_im, Complex.zero_im] at h
      linarith only [P.im_nonneg t, h]⟩

private theorem avoid_cut_at_endpoint {α : Path (-1 : ℂ) 1}
    (hc : α.IsCrosscut (ball (0 : ℂ) 1)) {w : ℂ}
    (hw : ‖w‖ = 1) (hi : w.im ≠ 0) : w ∉ range α := by
  rintro ⟨s, rfl⟩
  by_cases h₀ : s = 0
  · exact hi (by rw [h₀, α.source]; simp)
  by_cases h₁ : s = 1
  · exact hi (by rw [h₁, α.target]; simp)
  have hs : s ∈ Ioo (0 : unitInterval) 1 :=
    ⟨lt_of_le_of_ne s.property.1 (Ne.symm h₀), lt_of_le_of_ne s.property.2 h₁⟩
  exact (mem_ball_zero_iff.mp (hc.mapsTo_interior hs)).ne hw

private theorem readout_at_rim {X : Surface} {g : X.group}
    {A : AxisData X g} {G : C(ℝ, ℍ)} (B : RootTraceBanks A G)
    {z : ℍ} {b : Bool} (hz : z ∈ B.split.bank b) {T : Set ℂ}
    (hT : IsPreconnected T) (hTd : T ⊆ closedBall 0 1) (hTc : Disjoint T (range B.cut))
    (hzT : rootChart A z ∈ T) {q : ℂ} (hq : q ∈ T) (hqs : q ∈ sphere 0 1) :
    q ∈ range (B.rim b) := by
  let F (d : Bool) := filledHull (range B.cut ∪ range (B.rim d))
  have hJ (d : Bool) : IsJordanCurve (range B.cut ∪ range (B.rim d)) :=
    B.crosscut.isJordanCurve_range_union_range_of_subset_sphere (B.rim_injective d) (B.rim_sphere d)
  have hu : F false ∪ F true = closedBall 0 1 :=
    B.crosscut.filledHull_union_filledHull_eq_closedBall
      (B.rim_injective false) (B.rim_injective true) (B.rim_sphere false) (B.rim_sphere true) B.rim_inter
  have hi : F false ∩ F true = range B.cut :=
    B.crosscut.filledHull_inter_filledHull_eq_range_of_subset_sphere
      (B.rim_injective false) (B.rim_injective true) (B.rim_sphere false) (B.rim_sphere true) B.rim_inter
  have hF (d : Bool) : IsClosed (F d) := (hJ d).isCompact.isClosed.isClosed_filledHull
  have hTi : T ∩ (F false ∩ F true) = ∅ := by rw [hi]; exact Set.disjoint_iff_inter_eq_empty.mp hTc
  have hzF : rootChart A z ∈ F b := by
    rw [B.bank_eq] at hz
    exact hz.1
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hT _ _ (hF false) (hF true)
        (hu.symm ▸ hTd) hTi with h | h
  · cases b
    · have he : q ∈ F false ∩ sphere 0 1 := ⟨h hq, hqs⟩
      rwa [B.crosscut.filledHull_range_union_range_inter_sphere (B.rim_sphere false)] at he
    · have hh : rootChart A z ∈ F false ∩ F true := ⟨h hzT, hzF⟩
      rw [hi] at hh
      exact (Set.disjoint_left.mp hTc hzT hh).elim
  · cases b
    · have hh : rootChart A z ∈ F false ∩ F true := ⟨hzF, h hzT⟩
      rw [hi] at hh
      exact (Set.disjoint_left.mp hTc hzT hh).elim
    · have he : q ∈ F true ∩ sphere 0 1 := ⟨h hq, hqs⟩
      rwa [B.crosscut.filledHull_range_union_range_inter_sphere (B.rim_sphere true)] at he

/-- A normalized old-cuff lift approaching the ideal circle reads the
same bank label there as at its marked point. The sign of the ideal
height is opposite to the real part of the normalized point. -/
theorem exists_rim_readout {X : Surface} {g : X.group} {A : AxisData X g} {G : C(ℝ, ℍ)}
    (B : RootTraceBanks A G) (L : GeodesicLine)
    (hd : Disjoint L.carrier ((nativeSL2 A.matrix).symm '' range G))
    {z : ℍ} {b : Bool} (hz : z ∈ B.split.bank b)
    (hL : (nativeSL2 A.matrix).symm z ∈ L.carrier)
    (hn : ((nativeSL2 A.matrix).symm z).re ≠ 0) :
    ∃ q ∈ range (B.rim b), ((nativeSL2 A.matrix).symm z).re * q.im < 0 := by
  let u := (nativeSL2 A.matrix).symm z
  obtain ⟨P⟩ := exists_ideal_approach hL hn
  let f := diskApproach P
  have h₀ : f 0 = rootChart A z := congrArg (toDisk UpperHalfPlane.I) P.start
  have h₁ : f 1 = toDisk UpperHalfPlane.I (P.endpoint : ℂ) :=
    congrArg (toDisk UpperHalfPlane.I) P.finish
  have hsign : u.re * (f 1).im < 0 := by
    rw [h₁]
    exact cayley_real_re_height_neg P.same_sign
  have hnorm : ‖f 1‖ = 1 := h₁.symm ▸ cayley_real_norm P.endpoint
  have hf (t : unitInterval) (ht : t ≠ 1) :
      ∃ v ∈ L.carrier, toDisk UpperHalfPlane.I v = f t := by
    obtain ⟨v, hv, he⟩ := P.on_line t ht
    exact ⟨v, hv, congrArg (toDisk UpperHalfPlane.I) he⟩
  have hTd : range f ⊆ closedBall 0 1 := by
    rintro _ ⟨t, rfl⟩
    by_cases ht : t = 1
    · subst t
      exact sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr hnorm)
    · obtain ⟨v, _, hv⟩ := hf t ht
      rw [← hv]
      exact ball_subset_closedBall (mem_ball_zero_iff.mpr (toDisk_lt _ _))
  have hTc : Disjoint (range f) (range B.cut) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t, rfl⟩ h
    by_cases ht : t = 1
    · subst t
      exact avoid_cut_at_endpoint B.crosscut hnorm (fun he => by rw [he, mul_zero] at hsign; exact (lt_irrefl _) hsign) h
    · obtain ⟨v, hv, he⟩ := hf t ht
      have hh : f t ∈ range (rootChart A ∘ G) := by
        rw [← B.trace_eq]
        exact ⟨h, he ▸ mem_ball_zero_iff.mpr (toDisk_lt _ _)⟩
      obtain ⟨s, hs⟩ := hh
      exact Set.disjoint_left.mp hd hv ⟨G s, mem_range_self s,
        R2EOctagonBelyiSide.CayleyRotation.toDisk_injective _ (hs.trans he.symm)⟩
  refine ⟨f 1, ?_, hsign⟩
  exact readout_at_rim B hz (isPreconnected_range f.continuous) hTd hTc
    ⟨0, h₀⟩ (mem_range_self 1) (mem_sphere_zero_iff_norm.mpr hnorm)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaIdealReadout
