/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CollarCompressionImage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCoreCompression

open Set Topology Model Theta
open ThinPartFermi (Plane)
open MetricPants.ActualCollars MetricPants.EndComparison MetricPants.LiftedSides
open MetricPants.CutArcLift MetricPants.CutCollarLift MetricPants.CutClosedCollar MetricPants.CutCollarTails
open MetricPants.CompactCollarCore MetricPants.CollarCompressionMap MetricPants.CollarCompressionImage
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool} {z : ℍ}
variable {hz : X.val.projection z ∈ D.side b}

def planarCore (A : Collars D) (b : Bool) (e : D.side b ≃ₜ interior pantsRegion) (δ : Width) :
    Set Plane :=
  (fun x : D.side b => (e x).val) '' sideCore A b δ

def planarView (hz : X.val.projection z ∈ D.side b)
    (e : D.side b ≃ₜ interior pantsRegion) (x : CutInterior A b z) : Plane :=
  (e (view (A := A) hz x)).val

private def coreView (hz : X.val.projection z ∈ D.side b)
    (e : D.side b ≃ₜ interior pantsRegion) (δ : Width) (p : cutCore (A := A) hz δ) : Plane :=
  planarView (A := A) hz e ⟨p.val, cutCore_subset_interior (A := A) hz δ p.property⟩

private theorem coreView_range (e : D.side b ≃ₜ interior pantsRegion) (δ : Width) :
    range (coreView (A := A) hz e δ) = planarCore A b e δ := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    let x : CutInterior A b z := ⟨v.val, cutCore_subset_interior (A := A) hz δ v.property⟩
    exact ⟨view (A := A) hz x, (interior_mem_cutCore_iff hz δ x).mp v.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    let u := (view (A := A) hz).symm x
    let p : cutCore (A := A) hz δ := ⟨u.val, x, hx, rfl⟩
    have hu : (⟨p.val, cutCore_subset_interior (A := A) hz δ p.property⟩ : CutInterior A b z) = u :=
      Subtype.ext rfl
    have hview : view (A := A) hz u = x := (view (A := A) hz).apply_symm_apply x
    refine ⟨p, ?_⟩
    unfold coreView planarView
    rw [hu, hview]

private theorem coreView_closedEmbedding (e : D.side b ≃ₜ interior pantsRegion) (δ : Width) :
    IsClosedEmbedding (coreView (A := A) hz e δ) := by
  letI coreCompact : CompactSpace (cutCore (A := A) hz δ) :=
    isCompact_iff_compactSpace.mp (cutCore_compact (A := A) hz δ)
  let incl : cutCore (A := A) hz δ → CutInterior A b z :=
    fun p => ⟨p.val, cutCore_subset_interior (A := A) hz δ p.property⟩
  have hincl : Continuous incl := continuous_subtypeVal.subtype_mk _
  have hc : Continuous (coreView (A := A) hz e δ) :=
    continuous_subtypeVal.comp (e.continuous.comp ((view (A := A) hz).continuous.comp hincl))
  apply hc.isClosedEmbedding
  intro x y h
  have hv : e (view (A := A) hz (incl x)) = e (view (A := A) hz (incl y)) := Subtype.ext h
  have hi : incl x = incl y := (view (A := A) hz).injective (e.injective hv)
  have hval : x.val = y.val := congrArg (fun u : CutInterior A b z => u.val) hi
  exact Subtype.ext hval

/-- Carry the closed cut into the supplied planar chart by compressing
each signed collar while keeping its angular coordinate. -/
@[no_expose]
def planarCompression (T : ∀ q : Adjacent A b, InwardLift hz q)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion) :
    Cut A b z ≃ₜ planarCore A b e (halfWidth R) :=
  (compressHomeomorph T R hR).trans
    ((coreView_closedEmbedding (A := A) (hz := hz) e (halfWidth R)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (coreView_range (A := A) (hz := hz) e (halfWidth R))))

theorem planarCompression_apply (T : ∀ q : Adjacent A b, InwardLift hz q)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion) (p : Cut A b z) :
    ∃ hp : compress T R hR p ∈ CutInterior A b z,
      (planarCompression T R hR e p).val = planarView (A := A) hz e ⟨compress T R hR p, hp⟩ := by
  have hp := (compressHomeomorph T R hR p).property
  have hf := compressHomeomorph_apply_val T R hR p
  refine ⟨cutCore_subset_interior (A := A) hz (halfWidth R) (hf ▸ hp), ?_⟩
  have hi : (⟨(compressHomeomorph T R hR p).val,
      cutCore_subset_interior (A := A) hz (halfWidth R) hp⟩ : CutInterior A b z) =
        ⟨compress T R hR p, cutCore_subset_interior (A := A) hz (halfWidth R) (hf ▸ hp)⟩ :=
    Subtype.ext hf
  calc
    (planarCompression T R hR e p).val =
        coreView (A := A) hz e (halfWidth R) (compressHomeomorph T R hR p) := by
      simp only [planarCompression, Homeomorph.trans_apply, setCongr_apply_val,
        IsEmbedding.toHomeomorph_apply_coe]
    _ = _ := congrArg (planarView (A := A) hz e) hi

theorem planarCompression_collar (T : ∀ q : Adjacent A b, InwardLift hz q)
    (R : Width) (hR : R.val < A.width) (e : D.side b ≃ₜ interior pantsRegion)
    (q : Adjacent A b) (u : CollarCoord R) :
    ∃ hp : closedCollar (T q) hR (pushRadius R u.1, u.2) ∈ CutInterior A b z,
      (planarCompression T R hR e (closedCollar (T q) hR u)).val =
        planarView (A := A) hz e ⟨closedCollar (T q) hR (pushRadius R u.1, u.2), hp⟩ := by
  obtain ⟨hp, he⟩ := planarCompression_apply T R hR e (closedCollar (T q) hR u)
  have h := compress_collar T R hR q u
  refine ⟨h ▸ hp, he.trans ?_⟩
  exact congrArg (planarView (A := A) hz e) (Subtype.ext h)

end Bolza.PaperSkeleton.MetricPants.PlanarCoreCompression
