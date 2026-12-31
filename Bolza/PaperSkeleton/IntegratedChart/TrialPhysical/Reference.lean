/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Pullback
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceOverlap
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.NextStep.PantsAssembly

/-! The odd trial vanishes on the three internal seams. The two signed
reference trials therefore define one function on the native folded pants. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Reference

open Set
open LengthMap (Frame HalfLengths bolza bolza_len dot rot rot_dot rot_smul seamCode)
open LengthMap.Program (ref)
open HyperbolicPants.Gluing (seamSet seams seamIndex)
open PaperSkeleton.Theta (Triple)
open KYFiniteReplay.Basic (Trial)
open TrialRows (basisJet)
open SquareValue (atSquare value sheetSign)
open ReferenceOverlap (onHex onHex_square)
open SurfaceTheta.DoubleTrial.NextStep.PantsAssembly (assemble assemble_piece)
open private seamFactor extension polynomialJet oddMode cuffData
  from Bolza.PaperSkeleton.IntegratedChart.TrialRows

private theorem factor_zero (s : TrialRows.Piece) (x : TrialRows.Plane) (j : Fin 3)
    (h : dot (bolza.n j) (bolza.Z s x) = bolza.τ) :
    seamFactor (LengthMap.Program.Z ref s x) = 0 := by
  obtain ⟨α, β, hr, hX⟩ := bolza.charts
  have hscaled (i : Fin 3) : LengthMap.Program.M bolza.len i =
      rot α β (bolza.frame.k • bolza.frame.n i) := by
    fin_cases i
    · simpa [LengthMap.Program.Z, HalfLengths.Z, Frame.tri, Frame.bary] using
        (hX none (0, 0)).2.2
    · convert (hX none (1, 0)).2.2 using 1 <;>
        simp [LengthMap.Program.Z, LengthMap.Program.X, HalfLengths.Z, Frame.tri, Frame.bary]
    · convert (hX none (1, 1)).2.2 using 1 <;>
        simp [LengthMap.Program.Z, LengthMap.Program.X, HalfLengths.Z, Frame.tri, Frame.bary]
  have hnd (i : Fin 3) : LengthMap.Program.n bolza.len i = rot α β (bolza.n i) := by
    have e := hscaled i
    rw [LengthMap.Program.M, bolza.prog_sig, bolza.prog_R2, rot_smul] at e
    change bolza.frame.k • LengthMap.Program.n bolza.len i =
      bolza.frame.k • rot α β (bolza.n i) at e
    have h' := congrArg (fun p : TrialRows.Plane => bolza.frame.k⁻¹ • p) e
    simpa only [smul_smul, inv_mul_cancel₀ bolza.frame.k_pos.ne', one_smul] using h'
  unfold seamFactor
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [← bolza_len, bolza.prog_sig, hnd, (hX s x).2.2, rot_dot hr, h, sub_self]

private theorem odd_on_seam (i j : Fin 3) (x : Frame.Squares)
    (hx : seamCode j (Frame.code x)) :
    match x with
    | .inl (k, r, v) => (basisJet (some k) (r, v) (.inr i)).1 = 0
    | .inr (r, v) => (basisJet none (r, v) (.inr i)).1 = 0 := by
  have hd := (bolza.seam_iff j x).mpr hx
  rcases x with ⟨k, r, v⟩ | ⟨r, v⟩
  · have hcore := factor_zero (some k) (r, v) j hd
    change (basisJet (some k) (r, v) (.inr i)).1 = 0
    by_cases hv : v = 1
    · subst v
      change seamFactor (LengthMap.Program.Z ref (some k) (r, 1)) = 0 at hcore
      simp [basisJet, oddMode, extension, polynomialJet, hcore]
    · have hrs : r = 0 ∨ r = 1 := by
        have hcode : Frame.code (.inl (k, r, v)) = .inr (k, r, v) := by
          simp [Frame.code, hv]
        rw [hcode] at hx
        change (j = k ∧ r = 0) ∨ (j = k + 1 ∧ r = 1) at hx
        exact hx.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
      rcases hrs with rfl | rfl
      · change seamFactor (LengthMap.Program.Z ref (some k) (0, v)) = 0 at hcore
        have hedge := factor_zero (some k) (0, 0) k (bolza.seam k 0).1
        simp [basisJet, oddMode, extension, polynomialJet, cuffData, hcore, hedge]
      · change seamFactor (LengthMap.Program.Z ref (some k) (1, v)) = 0 at hcore
        have hedge := factor_zero (some k) (1, 0) (k + 1) (bolza.seam k 0).2
        simp [basisJet, oddMode, extension, polynomialJet, cuffData, hcore, hedge]
  · have hcore := factor_zero none (r, v) j hd
    change (basisJet none (r, v) (.inr i)).1 = 0
    simp [basisJet, oddMode, extension, polynomialJet, hcore]

/-- The positive and reflected native hexagon trials agree exactly on each
labelled seam. -/
theorem onHex_seam (u : Triple) (z : Trial) :
    ∀ p ∈ seamSet bolza.native, onHex u z false p = onHex u z true p := by
  intro p hp
  obtain ⟨x, rfl⟩ := bolza.pointOf_surjective p
  change (bolza.pointOf x).val ∈ seams bolza.native at hp
  obtain ⟨j, hj⟩ := mem_iUnion.mp hp
  have hx := ((bolza.pointOf_side j x).2).mp hj
  simp only [onHex_square]
  have hOdd (i : Fin 3) := odd_on_seam i (j + 1) x hx
  cases x with
  | inl x =>
    obtain ⟨k, r, v⟩ := x
    simp [atSquare, value, hOdd]
  | inr x =>
    obtain ⟨r, v⟩ := x
    simp [atSquare, value, hOdd]

/-- The exact trial values are realized by one function on the reference pants. -/
theorem exists_reference (u : Triple) (z : Trial) :
    ∃ f, Pullback.Reference u z f := by
  refine ⟨assemble (onHex u z) (onHex_seam u z), fun b x => ?_⟩
  rw [assemble_piece, onHex_square]

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Reference

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Reference.onHex_seam
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Reference.exists_reference
