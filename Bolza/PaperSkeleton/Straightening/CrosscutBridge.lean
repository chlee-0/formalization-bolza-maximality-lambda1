/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.CrosscutSeparation
public import Bolza.PaperSkeleton.Straightening.CrosscutAxisDisk
public import Bolza.PaperSkeleton.Straightening.CrosscutLift
public import Bolza.PaperSkeleton.Straightening.Stabilizer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.CrosscutBridge

open Set Metric Model ClosedGeodesics AxisTranslations Carriers Stabilizer
open CrosscutAxisDisk CrosscutSeparation CrosscutLift ThinPartCayleySchwarz
open scoped UpperHalfPlane Topology

variable {X : Surface} {g h : X.group}

private theorem neg_diameter (u : ℂ) :
    (fun r : ℝ => (-u) * (r : ℂ)) '' Ioo (-1 : ℝ) 1 =
      (fun r : ℝ => u * (r : ℂ)) '' Ioo (-1 : ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, by simp⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, by simp⟩

theorem crosscut_of_compactified {u : ℂ} (hu : ‖u‖ = 1) (A : C(unitInterval, ℂ))
    (h₀ : A 0 = -u) (h₁ : A 1 = u) (hi : InjOn A (Ioo (0 : unitInterval) 1))
    (hinside : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖A t‖ < 1) :
    Path.IsCrosscut (⟨A, h₀, h₁⟩ : Path (-u) u) (ball (0 : ℂ) 1) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hneq : -u ≠ u := by
    intro he
    have h : (2 : ℂ) * u = 0 := by
      calc
        _ = u + u := by ring
        _ = -u + u := congrArg (fun z => z + u) he.symm
        _ = 0 := neg_add_cancel u
    exact hu0 ((mul_eq_zero.mp h).resolve_left (by norm_num))
  have hmem (s : unitInterval) (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) : s ∈ Ioo (0 : unitInterval) 1 :=
    ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ s from s.property.1) hs₀.symm,
     lt_of_le_of_ne (show s ≤ (1 : unitInterval) from s.property.2) hs₁⟩
  have hend (s t : unitInterval) (hs : s = 0 ∨ s = 1) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) :
      A s ≠ A t := by
    have hn : ‖A s‖ = 1 := by
      rcases hs with rfl | rfl <;> simp [h₀, h₁, hu]
    intro he
    exact (hinside t ht₀ ht₁).ne (he ▸ hn)
  apply Path.isCrosscut_def.mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Function.Injective A
    intro s t he
    by_cases hs : s = 0 ∨ s = 1
    · by_cases ht : t = 0 ∨ t = 1
      · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
        · rfl
        · exact (hneq (h₀.symm.trans (he.trans h₁))).elim
        · exact (hneq (h₀.symm.trans (he.symm.trans h₁))).elim
        · rfl
      · exact (hend s t hs (fun h => ht (.inl h)) (fun h => ht (.inr h)) he).elim
    · by_cases ht : t = 0 ∨ t = 1
      · exact (hend t s ht (fun h => hs (.inl h)) (fun h => hs (.inr h)) he.symm).elim
      · exact hi (hmem s (fun h => hs (.inl h)) (fun h => hs (.inr h)))
          (hmem t (fun h => ht (.inl h)) (fun h => ht (.inr h))) he
  · rw [frontier_ball (0 : ℂ) one_ne_zero]
    exact mem_sphere_zero_iff_norm.mpr (by simp [hu])
  · rw [frontier_ball (0 : ℂ) one_ne_zero]
    exact mem_sphere_zero_iff_norm.mpr hu
  · intro t ht
    exact mem_ball_zero_iff.mpr (hinside t ht.1.ne' ht.2.ne)

/-- Crossing carriers force an intersection of the corresponding embedded equivariant lifts. -/
theorem not_crosses_of_disjoint_lifts (G K : C(ℝ, ℍ))
    (hG : ∀ t, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t))
    (hK : ∀ t, K (t + 1) = (h : ℍ ≃ᵢ ℍ) (K t))
    (hGi : g ≠ 1 → Function.Injective G) (hKi : h ≠ 1 → Function.Injective K)
    (hdis : Disjoint (range G) (range K)) : ¬ Crosses g h := by
  rintro ⟨hg, hh, hne, z, hzg, hzh⟩
  obtain ⟨a⟩ := axisData_nonempty X g hg
  obtain ⟨b⟩ := axisData_nonempty X h hh
  obtain ⟨u, A, hu, ha₀, ha₁, hda, hai, hA⟩ := compactified_lift_diameter a hzg G hG
  obtain ⟨v, B, hv, hb₀, hb₁, hdb, hbi, hB⟩ := compactified_lift_diameter b hzh K hK
  have hinj : Function.Injective (fun w : ℍ => toDisk z w) :=
    R2EOctagonBelyiSide.CayleyRotation.toDisk_injective z
  have hdn : (fun w : ℍ => toDisk z w) '' carrier g ≠
      (fun w : ℍ => toDisk z w) '' carrier h := fun he => hne (hinj.image_injective he)
  have hvu : v ≠ u := by
    intro hvu
    exact hdn (hda.trans ((hdb.trans (by rw [hvu])).symm))
  have hvn : v ≠ -u := by
    intro hvn
    exact hdn (hda.trans ((hdb.trans (by rw [hvn, neg_diameter])).symm))
  have hinA (s : unitInterval) (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) : ‖A s‖ < 1 := by
    obtain ⟨r, hr⟩ := hA s hs₀ hs₁
    rw [← hr]
    exact toDisk_lt z _
  have hinB (t : unitInterval) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) : ‖B t‖ < 1 := by
    obtain ⟨r, hr⟩ := hB t ht₀ ht₁
    rw [← hr]
    exact toDisk_lt z _
  let α : Path (-u) u := ⟨A, ha₀, ha₁⟩
  let β : Path (-v) v := ⟨B, hb₀, hb₁⟩
  have hα : α.IsCrosscut (ball (0 : ℂ) 1) := crosscut_of_compactified hu A ha₀ ha₁ (hai (hGi hg)) hinA
  have hβ : β.IsCrosscut (ball (0 : ℂ) 1) := crosscut_of_compactified hv B hb₀ hb₁ (hbi (hKi hh)) hinB
  obtain ⟨w, ⟨s, hs⟩, ⟨t, ht⟩⟩ := crosscuts_intersect α β hα hβ hu hv hvu hvn
  change A s = w at hs
  change B t = w at ht
  have hst := hs.trans ht.symm
  have hend (s t : unitInterval) (hs : s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1) :
      A s ≠ B t := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · rw [ha₀, hb₀]
      exact fun he => hvu (neg_injective he).symm
    · rw [ha₀, hb₁]
      exact fun he => hvn he.symm
    · rw [ha₁, hb₀]
      exact fun he => hvn (by simpa using congrArg Neg.neg he.symm)
    · rw [ha₁, hb₁]
      exact fun he => hvu he.symm
  have hnotA (hs : s = 0 ∨ s = 1) : False := by
    have hnorm : ‖A s‖ = 1 := by
      rcases hs with rfl | rfl <;> simp [ha₀, ha₁, hu]
    by_cases ht : t = 0 ∨ t = 1
    · exact hend s t hs ht hst
    · exact (hinB t (fun h => ht (.inl h)) (fun h => ht (.inr h))).ne (hst ▸ hnorm)
  have hnotB (ht : t = 0 ∨ t = 1) : False := by
    have hnorm : ‖B t‖ = 1 := by
      rcases ht with rfl | rfl <;> simp [hb₀, hb₁, hv]
    exact (hinA s (fun h => hnotA (.inl h)) (fun h => hnotA (.inr h))).ne (hst.symm ▸ hnorm)
  obtain ⟨r, hr⟩ := hA s (fun h => hnotA (.inl h)) (fun h => hnotA (.inr h))
  obtain ⟨q, hq⟩ := hB t (fun h => hnotB (.inl h)) (fun h => hnotB (.inr h))
  exact Set.disjoint_left.mp hdis (mem_range_self r) ⟨q, hinj (hq.trans (hst.symm.trans hr.symm))⟩

private def translate (k : X.group) (G : C(ℝ, ℍ)) : C(ℝ, ℍ) :=
  ⟨fun t => (k : ℍ ≃ᵢ ℍ) (G t), (k : ℍ ≃ᵢ ℍ).continuous.comp G.continuous⟩

private theorem translate_equivariant (k : X.group) (G : C(ℝ, ℍ))
    (hG : ∀ t, G (t + 1) = (g : ℍ ≃ᵢ ℍ) (G t)) (t : ℝ) :
    translate k G (t + 1) = ((k * g * k⁻¹ : X.group) : ℍ ≃ᵢ ℍ) (translate k G t) := by
  change (k : ℍ ≃ᵢ ℍ) (G (t + 1)) =
    ((k * g : X.group) : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ).symm ((k : ℍ ≃ᵢ ℍ) (G t)))
  rw [IsometryEquiv.symm_apply_apply, hG]
  rfl

/-- A deck representative of an embedded loop has no crossing conjugate. -/
theorem no_crossing_conjugate_of_embedded {x : X.carrier} (p : Path x x)
    (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) (hrep : Represents X g p) :
    ∀ k : X.group, ¬ Crosses g (k * g * k⁻¹) := by
  obtain ⟨G, hproj, hG⟩ := exists_equivariant_lift p hrep
  intro k
  by_cases hdis : Disjoint (range G) (range (translate k G))
  · have hi (hg : g ≠ 1) : Function.Injective G :=
      injective_equivariant_lift p hp hg G hproj hG
    refine not_crosses_of_disjoint_lifts G (translate k G) hG (translate_equivariant k G hG) hi ?_ hdis
    intro hn
    have hg : g ≠ 1 := by
      intro he
      apply hn
      simp [he]
    exact (k : ℍ ≃ᵢ ℍ).injective.comp (hi hg)
  · rw [Set.disjoint_left] at hdis
    push_neg at hdis
    obtain ⟨z, ⟨t, rfl⟩, s, he⟩ := hdis
    obtain ⟨n, hn⟩ := deck_eq_zpow_of_lift_eq p hp G hproj hG k he
    have hcarrier : (k : ℍ ≃ᵢ ℍ) '' carrier g = carrier g := by
      rw [hn]
      exact stabilizes_of_commutes ((Commute.refl g).zpow_left n)
    intro hc
    exact hc.2.2.1 ((carrier_conj k g).trans hcarrier).symm

/-- An essential embedded loop supplies the self-noncrossing deck class
required by the simple straightening criterion. -/
theorem exists_represents_no_crossing (X : Surface) {x : X.carrier} (p : Path x x)
    (he : ¬ p.Homotopic (Path.refl x)) (hp : InjOn p {t : unitInterval | (t : ℝ) < 1}) :
    ∃ g : X.group, Represents X g p ∧ ∀ k : X.group, ¬ Crosses g (k * g * k⁻¹) := by
  obtain ⟨g, _, hrep⟩ := exists_nonidentity_represents p he
  exact ⟨g, hrep, no_crossing_conjugate_of_embedded p hp hrep⟩

end Bolza.PaperSkeleton.Straightening.CrosscutBridge
