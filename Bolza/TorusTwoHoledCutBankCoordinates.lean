/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutSignedExtension
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutBankCoordinates

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open PaperSkeleton.BersDraft.CutTopologyTruncation (signedRadius)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands
open TorusTwoHoledCutClosedHalf TorusTwoHoledCutSignedExtension

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

def bankPoint (A : Collars c) (q : Fin n × Bool) (θ : UnitAddCircle) : X.carrier :=
  ambientChart A q.1 (signedRadius q.2, θ)

def cuffPoint (A : Collars c) (i : Fin n) (θ : UnitAddCircle) : X.carrier :=
  ambientChart A i (PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, θ)

theorem bankPoint_injective (A : Collars c) (q : Fin n × Bool) :
    Function.Injective (bankPoint A q) :=
  fun _ _ h => congrArg Prod.snd ((ambientChart_openEmbedding A q.1).injective h)

theorem bankPoint_continuous (A : Collars c) (q : Fin n × Bool) :
    Continuous (bankPoint A q) :=
  (ambientChart_openEmbedding A q.1).continuous.comp (continuous_const.prodMk continuous_id)

theorem bankPoint_eq_iff (A : Collars c) (p q : Fin n × Bool) (θ φ : UnitAddCircle) :
    bankPoint A p θ = bankPoint A q φ ↔ p = q ∧ θ = φ := by
  constructor
  · rintro h
    obtain ⟨i, b⟩ := p
    obtain ⟨j, d⟩ := q
    by_cases hij : i = j
    · subst j
      have he : (signedRadius b, θ) = (signedRadius d, φ) :=
        (ambientChart_openEmbedding A i).injective h
      have hb : b = d := by
        have hr := congrArg (fun z : Radial × UnitAddCircle => z.1.val) he
        cases b <;> cases d <;> first | rfl | norm_num [signedRadius] at hr
      exact ⟨Prod.ext rfl hb, congrArg Prod.snd he⟩
    · have hi : bankPoint A (i, b) θ ∈ A.tube i := (A.chart i _).property
      have hj : bankPoint A (j, d) φ ∈ A.tube j := (A.chart j _).property
      exact (disjoint_left.mp (A.disjointTube hij) hi (h.symm ▸ hj)).elim
  · rintro ⟨rfl, rfl⟩
    rfl

theorem banks_disjoint (A : Collars c) :
    Pairwise (fun p q : Fin n × Bool => Disjoint (bank A p) (bank A q)) := by
  intro p q hpq
  apply disjoint_left.mpr
  rintro x ⟨θ, hθ⟩ ⟨φ, hφ⟩
  exact hpq ((bankPoint_eq_iff A p q θ φ).mp (hθ.trans hφ.symm)).1

theorem bankPoint_not_clear (A : Collars c) (q : Fin n × Bool) (θ : UnitAddCircle) :
    bankPoint A q θ ∉ clearAt A 1 := by
  obtain ⟨i, b⟩ := q
  intro h
  have he := (chart_mem_clearAt_iff A 1 i (signedRadius b, θ)).mp h
  change (1 : ℝ) < |(signedRadius b).val| at he
  cases b <;> norm_num [signedRadius] at he

/-- At radius zero the original cuff point and the corresponding bank
point have the same angular coordinate. -/
theorem extendSigned_coordinates (A : Collars c) (i : Fin n) (b : Bool) (u : A.tube i)
    (hu : u.val ∈ range (c i).path) :
    ∃ θ : UnitAddCircle, u.val = cuffPoint A i θ ∧ extendSigned A i b u = bankPoint A (i, b) θ := by
  have hz := (radius_zero_iff A i u).mpr hu
  let θ := ((A.chart i).symm u).2
  have hr : PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center = ((A.chart i).symm u).1 :=
    Subtype.ext hz.symm
  have he : (PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, θ) = (A.chart i).symm u :=
    Prod.ext hr rfl
  refine ⟨θ, ?_, ?_⟩
  · exact ((congrArg (ambientChart A i) he).trans
      (congrArg Subtype.val ((A.chart i).apply_symm_apply u))).symm
  · exact closedHalf_at_zero A (i, b) _ θ (by change |radius A i u| = 0; rw [hz, abs_zero])

end Bolza.TorusTwoHoledCutBankCoordinates
