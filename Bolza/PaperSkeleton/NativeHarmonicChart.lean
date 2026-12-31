/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.FamilyPorts.NativeMemberOrientation437
import Bolza.PaperSkeleton.LocalQualitative
import Bolza.PaperSkeleton.ThetaChart.Marking

/-! Select the chart representatives from the realized native family. The
moduli neighborhood property is supplied separately. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.NativeHarmonicChart

open Model Reference HarmonicModel Local LocalMaxTopComponents
open ThetaChart.Native (Field wpNorm_zero)
open ThetaChart.Marking (realized_of_family)
open FamilyPorts.NativeMemberOrientation437 (member_orientation)
open scoped Topology

/-- A realized member has the reference genus because the topological carrier is the same. -/
theorem member_has_genus (B : BolzaWitness) (gB : HasGenus (surface B) 2)
    {F : Field B} (M : RealizedMember B.geometry B.systoleInput F)
    (o : MemberOrientation B M) : HasGenus (memberSurface B M o) 2 := by
  intro Y _ e K hFinite hDim
  exact gB Y e K hFinite hDim

private def admittedSurface (B : BolzaWitness) (gB : HasGenus (surface B) 2)
    (family : FamilyRealization B.geometry B.systoleInput radius) (F : Field B)
    (hpos : 0 < wpNorm B F) (hrad : wpNorm B F ≤ radius) : GenusTwo :=
  let M := Classical.choice (realized_of_family B family F hpos hrad)
  let o := member_orientation B M
  ⟨memberSurface B M o, member_has_genus B gB M o⟩

set_option maxHeartbeats 1000000 in
/-- The selected surface uses the member's own metric and positive deck action.
At zero the surface is the reference Bolza metric. -/
def chart (B : BolzaWitness) (gB : HasGenus (surface B) 2)
    (family : FamilyRealization B.geometry B.systoleInput radius) : HarmonicChart B := by
  classical
  exact ⟨fun F => if h : 0 < wpNorm B F ∧ wpNorm B F ≤ radius then
    admittedSurface B gB family F h.1 h.2 else ⟨surface B, gB⟩⟩

theorem member_zero (B : BolzaWitness) (gB : HasGenus (surface B) 2)
    (family : FamilyRealization B.geometry B.systoleInput radius) :
    (chart B gB family).member 0 = ⟨surface B, gB⟩ := by
  classical
  have h : ¬ (0 < wpNorm B (0 : Field B) ∧ wpNorm B (0 : Field B) ≤ radius) := by
    rw [wpNorm_zero]
    simp
  simp only [chart, dite_eq_right h]

theorem exists_realized_member_eq (B : BolzaWitness) (gB : HasGenus (surface B) 2)
    (family : FamilyRealization B.geometry B.systoleInput radius) (F : Field B)
    (hpos : 0 < wpNorm B F) (hrad : wpNorm B F ≤ radius) :
    ∃ M : RealizedMember B.geometry B.systoleInput F,
      ((chart B gB family).member F).val = memberSurface B M (member_orientation B M) := by
  classical
  refine ⟨Classical.choice (realized_of_family B family F hpos hrad), ?_⟩
  simp only [chart, dite_eq_left (And.intro hpos hrad), admittedSurface]

theorem strict_local_of_lqual (B : BolzaWitness) (gB : HasGenus (surface B) 2)
    (family : FamilyRealization B.geometry B.systoleInput radius)
    [TopologicalSpace ModuliPoint]
    (comparison : LocalMaxTop.LQual B.geometry B.cover B.systoleInput)
    (image : ∀ r : ℝ, 0 < r → r ≤ radius →
      (moduliPoint ∘ (chart B gB family).member) '' {F | wpNorm B F < r} ∈
        𝓝 (moduliPoint ⟨surface B, gB⟩)) :
    StrictLocal ⟨surface B, gB⟩ := by
  refine LocalQualitative.strict_local_of_lqual B (chart B gB family) gB comparison
    (chartRadius := radius) (by norm_num [radius]) ?_ (congrArg moduliPoint
      (member_zero B gB family)) image
  intro F hpos hrad
  obtain ⟨M, hM⟩ := exists_realized_member_eq B gB family F hpos hrad.le
  let o := member_orientation B M
  have hMember : (chart B gB family).member F =
      ⟨memberSurface B M o, member_has_genus B gB M o⟩ := Subtype.ext hM
  exact ⟨M, member_orientation B M,
    member_of_same_moduli_point (congrArg moduliPoint hMember)⟩

#print axioms member_has_genus
#print axioms chart
#print axioms member_zero
#print axioms exists_realized_member_eq
#print axioms strict_local_of_lqual

end Bolza.PaperSkeleton.NativeHarmonicChart
