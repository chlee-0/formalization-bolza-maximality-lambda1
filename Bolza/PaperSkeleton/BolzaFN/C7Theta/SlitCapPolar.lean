/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitPolarOutside
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalCoverChart
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapRadial
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitRadialBand

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapPolar

open Set
open SlitPolarOutside (UnitDirection exterior polarChart polarChart_angle polarChart_gap)
open SlitLocalCoverChart (parameterDisk)
open SlitLocalCapChart (disk)
open SlitLocalCapFormula (radiusSq)
open SlitLocalRadicand (offset)
open SlitQuadraticCover (point)
open SlitQuadraticSegment (angle angle_normSq radius_mul_angle)
open SlitCapRadial (capGap point_mem_disk_iff)
open SlitRadialBand (band)

def outerBank (d : ℝ) : Set (parameterDisk d) := {w | 1 ≤ ‖w.val.val‖}

def bound (d : ℝ) (u : UnitDirection) : ℝ := capGap offset (radiusSq d) u.val

private def exteriorDisk (d : ℝ) : Set exterior :=
  {w | (point (offset : ℂ) w.val).1 ∈ disk d}

private def polarDisk (d : ℝ) : Set (UnitDirection × Ici (0 : ℝ)) :=
  {p | p.2.val ≤ bound d p.1}

private theorem exterior_norm_pos (w : exterior) : 0 < ‖w.val‖ :=
  zero_lt_one.trans_le w.property

private def bankToExterior (d : ℝ) : outerBank d ≃ₜ exteriorDisk d where
  toFun w := ⟨⟨w.val.val.val, w.property⟩, w.val.property⟩
  invFun w := ⟨⟨⟨w.val.val, norm_pos_iff.mp (exterior_norm_pos w.val)⟩, w.property⟩, w.val.property⟩
  left_inv w := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inv w := Subtype.ext (Subtype.ext rfl)
  continuous_toFun := by
    have h : Continuous (fun w : outerBank d => w.val.val.val) :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    exact (h.subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun w : exteriorDisk d => w.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact ((h.subtype_mk _).subtype_mk _).subtype_mk _

private theorem polar_mem_iff {d : ℝ} (hd : 0 < d) (h₁ : d < 1) (w : exterior) :
    polarChart w ∈ polarDisk d ↔ w ∈ exteriorDisk d := by
  have hne := norm_pos_iff.mp (exterior_norm_pos w)
  have h := point_mem_disk_iff hd h₁ w.property (angle_normSq hne)
  rw [radius_mul_angle hne] at h
  change (polarChart w).2.val ≤ capGap offset (radiusSq d) (polarChart w).1.val ↔ _
  rw [polarChart_gap, polarChart_angle]
  exact h.symm

private def exteriorToPolarDisk {d : ℝ} (hd : 0 < d) (h₁ : d < 1) :
    exteriorDisk d ≃ₜ polarDisk d := by
  have hs : polarChart '' exteriorDisk d = polarDisk d := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (polar_mem_iff hd h₁ w).mpr hw
    · intro hp
      have he : polarChart (polarChart.symm p) = p := polarChart.apply_symm_apply p
      have hp' := (congrArg (fun z : UnitDirection × Ici (0 : ℝ) => z ∈ polarDisk d) he).mpr hp
      exact ⟨polarChart.symm p, (polar_mem_iff hd h₁ _).mp hp', he⟩
  exact (polarChart.image _).trans (Homeomorph.setCongr hs)

private def polarDiskToBand (d : ℝ) : polarDisk d ≃ₜ band (fun _ => 0) (bound d) where
  toFun p := ⟨(p.val.1, p.val.2.val), p.val.2.property, p.property⟩
  invFun p := ⟨(p.val.1, ⟨p.val.2, p.property.1⟩), p.property.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Subtype.ext rfl
  right_inv p := by
    apply Subtype.ext
    rfl
  continuous_toFun := by
    have hp : Continuous (fun p : polarDisk d => p.val) := continuous_subtypeVal
    exact (hp.fst.prodMk (continuous_subtypeVal.comp hp.snd)).subtype_mk _
  continuous_invFun := by
    have hp : Continuous (fun p : band (fun _ => 0) (bound d) => p.val) := continuous_subtypeVal
    exact (hp.fst.prodMk (hp.snd.subtype_mk _)).subtype_mk _

/-- The exterior bank over a cap has the literal continuous radial
bound computed from the symmetric slit coordinate. -/
def outerBankChart {d : ℝ} (hd : 0 < d) (h₁ : d < 1) :
    outerBank d ≃ₜ band (fun _ => 0) (bound d) :=
  (bankToExterior d).trans ((exteriorToPolarDisk hd h₁).trans (polarDiskToBand d))

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapPolar
