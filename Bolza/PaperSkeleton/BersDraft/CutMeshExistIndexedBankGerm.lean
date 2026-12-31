/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedDevelopedGraph
import Bolza.TorusTwoHoledCutClosedHalf
import Bolza.TorusTwoHoledCutBankCoordinates
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedBankGerm

open Set Filter Topology Model Geodesics ClosedGeodesicsLoops
open CutTopologyCellRegions CutTopologyPolygonInteriorDomain
open CutTopologyTruncation (signedRadius)
open CutMeshEqualityPantsNativeRefinement
open CutMeshExistIndexedSignedLift CutMeshExistIndexedDevelopedGraph
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutClosedPolygon TorusTwoHoledCutClosedLeaf TorusTwoHoledCutCompressionFormula
open TorusTwoHoledCutSignedExtension TorusTwoHoledCutClosedHalf TorusTwoHoledCutPolygonSigns
open TorusTwoHoledCutBankCoordinates (banks_disjoint)
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ} {A : Collars c}
variable {P : MarkedClipping c o} {F : Compression A} {d : ℕ}

private theorem extendSigned_at_zero_radius (A : Collars c) (i : Fin n) (b : Bool) (u : A.tube i)
    (hu : u.val ∈ range (c i).path) :
    extendSigned A i b u = (A.chart i (signedRadius b, ((A.chart i).symm u).2)).val := by
  exact closedHalf_at_zero A (i, b) _ _ (by
    change |radius A i u| = 0
    rw [(radius_zero_iff A i u).mpr hu, abs_zero])

private theorem extendSigned_sign_eq (A : Collars c) (i : Fin n) (u : A.tube i)
    (hu : u.val ∈ range (c i).path) {b₁ b₂ : Bool}
    (he : extendSigned A i b₁ u = extendSigned A i b₂ u) : b₁ = b₂ := by
  by_contra hne
  have hlabel : (i, b₁) ≠ (i, b₂) := fun h => hne (congrArg Prod.snd h)
  exact Set.disjoint_left.mp (banks_disjoint A hlabel) (extendSigned_mem_bank A i b₁ u hu)
    (he.symm ▸ extendSigned_mem_bank A i b₂ u hu)

/-- The actual signed compact cuff point has a native lift for the
corresponding signed chart. -/
theorem exists_indexedSigned_lift_of_bank (A : Collars c) (b : Fin n × Bool)
    {y : X.carrier} (hy : y ∈ bank A b) :
    ∃ z : indexedSignedDomain A b, X.projection z.val ∈ range (c b.1).path ∧
      indexedSignedChart A b z = y := by
  obtain ⟨θ, hθ⟩ := hy
  let p := A.chart b.1 (CutTopologyCuffCylinder.center, θ)
  have hp : p.val ∈ range (c b.1).path := (A.centerTrace b.1).le (mem_range_self θ)
  obtain ⟨z, hz⟩ := projection_surjective X p.val
  have hzC : X.projection z ∈ range (c b.1).path := hz.symm ▸ hp
  have hzT : X.projection z ∈ A.tube b.1 := hz.symm ▸ p.property
  have hz0 := (radius_zero_iff A b.1 ⟨X.projection z, hzT⟩).mpr hzC
  let w : indexedSignedDomain A b := ⟨z, hzT, by
    rw [hz0]
    cases h : b.2 <;> simp [CutTopologyHalfPatches.signedValue, h]⟩
  refine ⟨w, hzC, ?_⟩
  change extendSigned A b.1 b.2 (indexedTubePoint A b w) = y
  have he : indexedTubePoint A b w = p := Subtype.ext hz
  rw [he, extendSigned_at_zero_radius A b.1 b.2 p hp]
  change (A.chart b.1 (signedRadius b.2,
    ((A.chart b.1).symm (A.chart b.1 (CutTopologyCuffCylinder.center, θ))).2)).val = y
  rw [(A.chart b.1).symm_apply_apply]
  exact hθ

/-- A developed leaf through a signed indexed cuff contact has its
closed germ on that same side of the cuff. The graph equality fixes the
bank label even when both banks belong to one compact component. -/
theorem indexedGraph_signed_germ (G : ∀ R : regions P.axes o, ClosedPolygon F P R)
    (q : RefinedFace P d) (g : X.group) (b : Fin n × Bool) (z : indexedSignedDomain A b)
    (hz : X.projection z.val ∈ range (c b.1).path)
    (hg : (z.val, indexedSignedChart A b z) ∈ indexedGraph G q g) :
    ∀ᶠ u in 𝓝 z.val, u ∈ (g : ℍ ≃ᵢ ℍ) '' q.2.val.region → u ∈ indexedSignedDomain A b := by
  obtain ⟨w, hw⟩ := hg
  let e : ℍ ≃ᵢ ℍ := g
  have hwz : e w.val = z.val := congrArg Prod.fst hw
  let v := indexedTubePoint A b z
  let p := polygonPoint q ((leafChart q).symm w)
  have hpw : polygonProjection p = X.projection w.val := by
    change polygonProjection (polygonPoint q ((leafChart q).symm w)) = _
    rw [project_polygonPoint, (leafChart q).apply_symm_apply]
  have hpz : polygonProjection p = v.val :=
    hpw.trans ((projection_invariant X g w.val).symm.trans (congrArg X.projection hwz))
  obtain ⟨Q, hQi, hpQ⟩ := exists_signed_patch A b.1 P q.1.1 p (hpz.symm ▸ v.property)
  let t : Q.domain := ⟨p, hpQ⟩
  have hmap : (G q.1.1).map p = extendSigned A b.1 b.2 v := congrArg Prod.snd hw
  have htransport : extendSigned A Q.cuff Q.sign ⟨polygonProjection p, Q.inTube t⟩ =
      extendSigned A b.1 Q.sign v := by
    have he (i j : Fin n) (hij : i = j) (u : A.tube i) (v' : A.tube j) (h : u.val = v'.val) :
        extendSigned A i Q.sign u = extendSigned A j Q.sign v' := by
      subst j
      exact congrArg (extendSigned A i Q.sign) (Subtype.ext h)
    exact he _ _ hQi ⟨polygonProjection p, Q.inTube t⟩ v hpz
  have hsign : Q.sign = b.2 :=
    extendSigned_sign_eq A b.1 v hz (htransport.symm.trans (((G q.1.1).onPatch Q t).symm.trans hmap))
  have hlocal : ∀ᶠ u in 𝓝 w.val, u ∈ q.2.val.region → u ∈ indexedSignedDomain A b := by
    obtain ⟨O, hO, hQ⟩ := IsInducing.subtypeVal.isOpen_iff.mp Q.open_domain
    have hwp : coordinates w.val ∈ O := by
      have h : p ∈ Subtype.val ⁻¹' O := hQ.symm ▸ hpQ
      change coordinates ((leafChart q) ((leafChart q).symm w)).val ∈ O at h
      rwa [(leafChart q).apply_symm_apply] at h
    filter_upwards [(hO.preimage coordinates_continuous).mem_nhds hwp] with u hu huR
    let p' : Polygon P q.1.1 := ⟨coordinates u, leafCoordinates_mem q huR⟩
    have hp' : p' ∈ Q.domain := hQ ▸ (show p' ∈ Subtype.val ⁻¹' O from hu)
    have he' : polygonProjection p' = X.projection u :=
      congrArg X.projection (coordinates_injective (coordinates_polygonLift p'))
    have hQdom : u ∈ indexedSignedDomain A (Q.cuff, Q.sign) := by
      have h := Q.inTube ⟨p', hp'⟩
      refine ⟨he' ▸ h, ?_⟩
      have hc : (⟨X.projection u, he' ▸ h⟩ : A.tube Q.cuff) =
          ⟨polygonProjection p', h⟩ := Subtype.ext he'.symm
      rw [hc]
      exact Q.nonnegative ⟨p', hp'⟩
    have hlabel : (Q.cuff, Q.sign) = b := Prod.ext hQi hsign
    exact hlabel ▸ hQdom
  have hzw : e.symm z.val = w.val := (congrArg e.symm hwz).symm.trans (e.symm_apply_apply _)
  have hf : Tendsto e.symm (𝓝 z.val) (𝓝 w.val) := by
    rw [← hzw]
    exact e.symm.continuous.continuousAt
  filter_upwards [hf.eventually hlocal] with u hU hu
  obtain ⟨t', ht', rfl⟩ := hu
  have hT : e.symm (e t') ∈ q.2.val.region := by rwa [e.symm_apply_apply]
  have hB : e.symm (e t') ∈ indexedSignedDomain A b := hU hT
  rw [e.symm_apply_apply] at hB
  exact indexedSignedDomain_deck A b g t' hB

end Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedBankGerm
