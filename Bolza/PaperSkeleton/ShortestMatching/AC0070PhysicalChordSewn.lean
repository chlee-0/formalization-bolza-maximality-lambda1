/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordClearance
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSewn

open Set
open scoped UpperHalfPlane
open HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing
open ThetaFamily.Reflection (reflect)
open ThetaFamily.ReflectionNormal (reflect_fixed reflect_involutive)
open ThetaFamily.CuffCircle ThetaFamily.DoubleCuffCoverage ThetaFamily.DoubleCuffs
open ThetaFamily.DoubleDecomposition.PantsInterior
open ThinPartFanMeasure (spoke)
open AC0070PhysicalChordClearance
open AC0070PhysicalChordSegments (subsegments_of_seam_contact)

private theorem cuff_mem (H : RightAngledHexagon) {i : Fin 3} {p : Piece H}
    (hp : p.val ∈ H.side (cuffIndex i)) :
    left H p ∈ range (cuffParam H i) ∧ right H p ∈ range (cuffParam H i) := by
  rw [cuffParam_range, cuff_range_pieces]
  exact ⟨Or.inl ⟨p, hp, rfl⟩, Or.inr ⟨p, hp, rfl⟩⟩

private theorem time_mem (L : ℝ) (hL : 0 < L) (u : unitInterval) :
    L * (u : ℝ) ∈ Icc (0 : ℝ) L :=
  ⟨mul_nonneg hL.le u.property.1, mul_le_of_le_one_right hL.le u.property.2⟩

private theorem time_interior (L : ℝ) (hL : 0 < L) {u : unitInterval}
    (h₀ : u ≠ 0) (h₁ : u ≠ 1) : L * (u : ℝ) ∈ Ioo (0 : ℝ) L := by
  have hpos : 0 < (u : ℝ) :=
    lt_of_le_of_ne u.property.1 (fun h => h₀ (Subtype.ext h.symm))
  have hlt : (u : ℝ) < 1 :=
    lt_of_le_of_ne u.property.2 (fun h => h₁ (Subtype.ext h))
  exact ⟨mul_pos hL hpos, by simpa only [mul_one] using mul_lt_mul_of_pos_left hlt hL⟩

private theorem sewn_injective_of_upstream (S : StrictSpokeScore)
    (H : RightAngledHexagon) (i : Fin 3) (p q : Piece H)
    (hp : p.val ∈ H.side (cuffIndex i)) (hq : q.val ∈ H.side (cuffIndex (i + 1)))
    (F : ℝ → ℍ) (hF : Isometry F) {L s : ℝ} (hL : 0 < L)
    (h₀ : F 0 = p.val) (hw : F s ∈ H.side (seamIndex i))
    (c : Path (left H p) (right H q))
    (hlegs : ∀ u : unitInterval,
      (L * (u : ℝ) ≤ s → ∃ z : Piece H, z.val = F (L * u) ∧ c u = left H z) ∧
      (s < L * (u : ℝ) → ∃ z : Piece H, z.val =
        reflect (H.line (seamIndex i)) (F (L * u)) ∧ c u = right H z))
    (hclear : ∀ u : unitInterval, u ≠ 0 → u ≠ 1 → ∀ k, c u ∉ range (cuffParam H k)) :
    Function.Injective c := by
  let R := reflect (H.line (seamIndex i))
  have hparam : Function.Injective (fun u : unitInterval => L * (u : ℝ)) :=
    fun u v h => Subtype.ext (mul_left_cancel₀ hL.ne' h)
  have hmixed (u v : unitInterval) (hu : L * (u : ℝ) ≤ s) (hv : s < L * (v : ℝ)) :
      c u ≠ c v := by
    intro he
    have huv : L * (u : ℝ) < L * (v : ℝ) := hu.trans_lt hv
    by_cases hzero : u = 0
    · have hstart : c u ∈ range (cuffParam H i) := by rw [hzero, c.source]; exact (cuff_mem H hp).1
      have hv₀ : v ≠ 0 := by
        intro hv₀
        simp [hzero, hv₀] at huv
      by_cases hv₁ : v = 1
      · have hend : c v ∈ range (cuffParam H (i + 1)) := by
          rw [hv₁, c.target]
          exact (cuff_mem H hq).2
        exact disjoint_left.mp (cuffParam_disjoint H (by fin_cases i <;> decide +kernel))
          hstart (he.symm ▸ hend)
      · exact hclear v hv₀ hv₁ i (he ▸ hstart)
    · obtain ⟨z, hz, hz'⟩ := (hlegs u).1 hu
      obtain ⟨w, hw', hw''⟩ := (hlegs v).2 hv
      have heq := (left_eq_right_iff H z w).mp (hz'.symm.trans (he.trans hw''))
      have hzseam : z.val ∈ ⋃ k : Fin 3, H.side (seamIndex k) := heq.2
      obtain ⟨k, hk⟩ := mem_iUnion.mp hzseam
      have hk' : F (L * (u : ℝ)) ∈ H.side (seamIndex k) := hz ▸ hk
      have ht : 0 < L * (u : ℝ) :=
        mul_pos hL (lt_of_le_of_ne u.property.1 (fun h => hzero (Subtype.ext h.symm)))
      have hki : k = i := by
        by_contra hne
        exact first_leg_off_other_seams_of_upstream S H (Ne.symm hne) F hF
          (h₀.symm ▸ p.property) ht hu hw hk'
      subst k
      have hfix : R (F (L * (u : ℝ))) = F (L * (u : ℝ)) :=
        reflect_fixed _ (H.side_subset_line _ hk')
      have he' : F (L * (u : ℝ)) = R (F (L * (v : ℝ))) :=
        hz.symm.trans ((congrArg Subtype.val heq.1).trans hw')
      exact huv.ne (hF.injective (R.injective (hfix.trans he')))
  intro u v he
  by_cases hu : L * (u : ℝ) ≤ s <;> by_cases hv : L * (v : ℝ) ≤ s
  · obtain ⟨z, hz, hz'⟩ := (hlegs u).1 hu
    obtain ⟨w, hw', hw''⟩ := (hlegs v).1 hv
    have hzw := (left_isometry H).injective (hz'.symm.trans (he.trans hw''))
    exact hparam (hF.injective (hz.symm.trans ((congrArg Subtype.val hzw).trans hw')))
  · exact (hmixed u v hu (lt_of_not_ge hv) he).elim
  · exact (hmixed v u hv (lt_of_not_ge hu) he.symm).elim
  · obtain ⟨z, hz, hz'⟩ := (hlegs u).2 (lt_of_not_ge hu)
    obtain ⟨w, hw', hw''⟩ := (hlegs v).2 (lt_of_not_ge hv)
    have hzw := (right_isometry H).injective (hz'.symm.trans (he.trans hw''))
    exact hparam (hF.injective (R.injective (hz.symm.trans ((congrArg Subtype.val hzw).trans hw'))))

/-- Sew the two actual subsegments into one embedded pant path. The
arclength parameter at the seam is retained in the conclusion. -/
theorem exists_sewn_path_of_upstream (S : StrictSpokeScore)
    (H : RightAngledHexagon) (i : Fin 3) (p q : Piece H)
    (hp : p.val ∈ H.side (cuffIndex i)) (hq : q.val ∈ H.side (cuffIndex (i + 1)))
    (F : ℝ → ℍ) (hF : Isometry F) {L : ℝ} (hL : 0 < L)
    (h₀ : F 0 = p.val) (h₁ : F L = reflect (H.line (seamIndex i)) q.val)
    {w : ℍ} (hw : w ∈ H.side (seamIndex i))
    (hline : w ∈ spoke p.val (reflect (H.line (seamIndex i)) q.val)) :
    ∃ (s : ℝ) (c : Path (left H p) (right H q)),
      s ∈ Icc (0 : ℝ) L ∧ F s = w ∧ Function.Injective c ∧
      (∀ u : unitInterval, u ≠ 0 → u ≠ 1 → ∀ k, c u ∉ range (cuffParam H k)) ∧
      (∀ u : unitInterval,
        (L * (u : ℝ) ≤ s → ∃ z : Piece H, z.val = F (L * u) ∧ c u = left H z) ∧
        (s < L * (u : ℝ) → ∃ z : Piece H, z.val =
          reflect (H.line (seamIndex i)) (F (L * u)) ∧ c u = right H z)) := by
  obtain ⟨s, hs, hsw, hleft, hright⟩ := subsegments_of_seam_contact H i p q F hF hL.le h₀ h₁ hw hline
  let R := reflect (H.line (seamIndex i))
  let x (u : unitInterval) := L * (u : ℝ)
  let A (u : unitInterval) : Piece H :=
    ⟨F (min (x u) s), hleft _ ⟨le_min (time_mem L hL u).1 hs.1, min_le_right _ _⟩⟩
  let B (u : unitInterval) : Piece H :=
    ⟨R (F (max (x u) s)), hright _ ⟨le_max_right _ _, max_le (time_mem L hL u).2 hs.2⟩⟩
  have hx : Continuous x := continuous_const.mul continuous_subtypeVal
  have hA : Continuous A := (hF.continuous.comp (hx.min continuous_const)).subtype_mk _
  have hB : Continuous B := (R.continuous.comp
    (hF.continuous.comp (hx.max continuous_const))).subtype_mk _
  have hmatch (u : unitInterval) (hu : x u = s) : left H (A u) = right H (B u) := by
    have ha : (A u).val = w := by change F (min (x u) s) = _; rw [hu, min_self, hsw]
    have hb : (B u).val = w := by
      change R (F (max (x u) s)) = _
      rw [hu, max_self, hsw]
      exact reflect_fixed _ (H.side_subset_line _ hw)
    rw [show B u = A u from Subtype.ext (hb.trans ha.symm)]
    exact seam_identified H (A u) (mem_iUnion.mpr ⟨i, ha.symm ▸ hw⟩)
  let c : Path (left H p) (right H q) :=
    { toFun := fun u => if x u ≤ s then left H (A u) else right H (B u)
      continuous_toFun := continuous_if_le hx continuous_const
        ((left_isometry H).continuous.comp hA).continuousOn
        ((right_isometry H).continuous.comp hB).continuousOn hmatch
      source' := by
        have hx₀ : x 0 = 0 := by simp [x]
        have ha : A 0 = p := Subtype.ext
          (by change F (min (x 0) s) = _; rw [hx₀, min_eq_left hs.1, h₀])
        rw [if_pos (hx₀.symm ▸ hs.1), ha]
      target' := by
        have hx₁ : x 1 = L := by simp [x]
        have hb : B 1 = q := Subtype.ext (by
          change R (F (max (x 1) s)) = _
          rw [hx₁, max_eq_left hs.2, h₁]
          exact reflect_involutive _ q.val)
        split_ifs with he
        · exact (hmatch 1 (le_antisymm he (hx₁.symm ▸ hs.2))).trans (congrArg (right H) hb)
        · exact congrArg (right H) hb }
  have hlegs (u : unitInterval) :
      (x u ≤ s → ∃ z : Piece H, z.val = F (x u) ∧ c u = left H z) ∧
      (s < x u → ∃ z : Piece H, z.val = R (F (x u)) ∧ c u = right H z) := by
    constructor
    · intro hu
      exact ⟨A u, congrArg F (min_eq_left hu), if_pos hu⟩
    · intro hu
      exact ⟨B u, congrArg (R ∘ F) (max_eq_left hu.le), if_neg hu.not_ge⟩
  have hclear (u : unitInterval) (hu₀ : u ≠ 0) (hu₁ : u ≠ 1) (k : Fin 3) :
      c u ∉ range (cuffParam H k) := by
    have ht := time_interior L hL hu₀ hu₁
    have hsign := strict_cuffs_of_upstream S H i p q hp hq F hF hs h₀ h₁ (hsw.symm ▸ hw) ht
    by_cases hu : x u ≤ s
    · obtain ⟨z, hz, hcz⟩ := (hlegs u).1 hu
      have hstrict : z ∈ strictCuffs H := fun j => by rw [hz]; exact (hsign j).1 hu
      rw [hcz]
      exact fun hk => ((piece_mem_pantsOpen H false z).mpr hstrict) (mem_iUnion.mpr ⟨k, hk⟩)
    · obtain ⟨z, hz, hcz⟩ := (hlegs u).2 (lt_of_not_ge hu)
      have hstrict : z ∈ strictCuffs H := fun j => by rw [hz]; exact (hsign j).2 (le_of_not_ge hu)
      rw [hcz]
      exact fun hk => ((piece_mem_pantsOpen H true z).mpr hstrict) (mem_iUnion.mpr ⟨k, hk⟩)
  exact ⟨s, c, hs, hsw, sewn_injective_of_upstream S H i p q hp hq F hF hL h₀
    (hsw.symm ▸ hw) c hlegs hclear, hclear, hlegs⟩

end Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSewn
