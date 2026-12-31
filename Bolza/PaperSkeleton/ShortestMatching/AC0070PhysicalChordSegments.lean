/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PeakTraceLemmasLineChord
import Bolza.HyperbolicPants.Gluing
import Bolza.ThetaFamily.ReflectionNormal

/-! The two closed legs of the developed segment. The seam contact
is the one supplied by the developed seam. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSegments

open Set
open scoped UpperHalfPlane
open HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing
open ThetaFamily.Reflection (reflect)
open ThetaFamily.ReflectionNormal (reflect_fixed reflect_involutive)
open ThinPartFanMeasure (spoke spoke_eq_range)
open PeakTraceLemmasLineChord (chord_eq_line_segment)

/-- The model spoke on a unit-speed line contains exactly the points
between its two arclength parameters. -/
theorem mem_spoke_iff_mem_interval (F : ℝ → ℍ) (hF : Isometry F) {s t u : ℝ}
    (hst : s ≤ t) : F u ∈ spoke (F s) (F t) ↔ u ∈ Icc s t := by
  rw [spoke_eq_range, chord_eq_line_segment F hF hst]
  exact ⟨fun ⟨v, hv, he⟩ => (hF.injective he) ▸ hv, fun hu => ⟨u, hu, rfl⟩⟩

/-- Split the given developed line at the actual seam contact. On the
second interval the reflection puts the segment in the second hexagon's
original coordinates. The intervals allow a contact at either endpoint. -/
theorem subsegments_of_seam_contact (H : RightAngledHexagon) (i : Fin 3)
    (p q : Piece H) (F : ℝ → ℍ) (hF : Isometry F) {L : ℝ}
    (hL : 0 ≤ L) (h₀ : F 0 = p.val) (h₁ : F L = reflect (H.line (seamIndex i)) q.val)
    {w : ℍ} (hw : w ∈ H.side (seamIndex i))
    (hline : w ∈ spoke p.val (reflect (H.line (seamIndex i)) q.val)) :
    ∃ s ∈ Icc (0 : ℝ) L, F s = w ∧
      (∀ v ∈ Icc (0 : ℝ) s, F v ∈ region H) ∧
      (∀ v ∈ Icc s L, reflect (H.line (seamIndex i)) (F v) ∈ region H) := by
  let R := reflect (H.line (seamIndex i))
  have h₁' : F L = R q.val := h₁
  change w ∈ spoke p.val (R q.val) at hline
  rw [← h₀, ← h₁', spoke_eq_range, chord_eq_line_segment F hF hL] at hline
  obtain ⟨s, hs, hsw⟩ := hline
  have hwR : R w = w := reflect_fixed _ (H.side_subset_line _ hw)
  have hwH : w ∈ region H := side_subset_region H _ hw
  refine ⟨s, hs, hsw, ?_, ?_⟩
  · intro v hv
    have h := (mem_spoke_iff_mem_interval F hF hs.1).mpr hv
    rw [h₀, hsw] at h
    exact spoke_subset_region H p.property hwH h
  · intro v hv
    have h := (mem_spoke_iff_mem_interval (R ∘ F) (R.isometry.comp hF) hs.2).mpr hv
    change R (F v) ∈ spoke (R (F s)) (R (F L)) at h
    rw [hsw, hwR, h₁', reflect_involutive _ q.val] at h
    exact spoke_subset_region H hwH q.property h

end Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordSegments
