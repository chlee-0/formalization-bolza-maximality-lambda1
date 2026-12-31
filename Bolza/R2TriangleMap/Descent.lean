/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.DiscReflection

/-! Descend a boundary-preserving disk coordinate through the actual sector gluing. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.Descent

open Metric Set Topology
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action (TriangleQuotient)
open Bolza.R2EOctagonBelyiSide.SectorDisk
open Bolza.R2EOctagonBelyiSide.SectorMirrorGluing (boundary sector_orbit_iff_mirror)
open Bolza.R2EOctagonBelyiSide.SectorQuotient (sectorProjection sectorProjection_quotient)
open Bolza.R2EOctagonBelyiSide.SectorReflection (mirror mirror_re mirror_im)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)
open Bolza.R2TriangleMap.DiscReflection
open Bolza.R2TriangleMap.HalfSector (ClosedDisk)

def sectorValue (e : ClosedDisk ≃ₜ ClosedDisk) (z : doubledSector) : OnePoint ℂ :=
  if 0 ≤ (z : ℍ).re then ((e (toDisk z) : ℂ) : OnePoint ℂ)
  else circleReflection ((e (toDisk z) : ℂ) : OnePoint ℂ)

theorem sectorValue_eq_on_circle (e : ClosedDisk ≃ₜ ClosedDisk) {z : doubledSector}
    (hz : (e (toDisk z) : ℂ) ∈ sphere (0 : ℂ) 1) :
    sectorValue e z = ((e (toDisk z) : ℂ) : OnePoint ℂ) := by
  unfold sectorValue
  split
  · rfl
  · exact circleReflection_fixes hz

theorem sectorValue_continuous (e : ClosedDisk ≃ₜ ClosedDisk)
    (he : ∀ w : ClosedDisk, (e w : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (w : ℂ) ∈ sphere (0 : ℂ) 1) : Continuous (sectorValue e) := by
  have hR : Continuous (fun z : doubledSector => (z : ℍ).re) :=
    UpperHalfPlane.continuous_re.comp continuous_subtypeVal
  have hc : Continuous (fun z : doubledSector => ((e (toDisk z) : ℂ) : OnePoint ℂ)) :=
    OnePoint.continuous_coe.comp (continuous_subtypeVal.comp (e.continuous.comp toDisk_continuous))
  exact Continuous.if_le hc (circleReflection.continuous.comp hc) continuous_const hR
    (fun z hz => (circleReflection_fixes ((he _).mpr ((toDisk_circle_iff z).mpr
      (Or.inl hz.symm)))).symm)

private theorem equal_disk_same_half {z w : doubledSector} (hd : toDisk z = toDisk w)
    (hs : (0 ≤ (z : ℍ).re) ↔ (0 ≤ (w : ℍ).re)) : z = w := by
  apply Subtype.ext
  rcases (toDisk_eq_iff z w).mp hd with hzw | hzw
  · exact hzw
  · have hR : (w : ℍ).re = -(z : ℍ).re := by rw [← hzw, mirror_re]
    have hz : (z : ℍ).re = 0 := by
      by_cases hp : 0 ≤ (z : ℍ).re
      · have hw := hs.mp hp
        rw [hR] at hw
        exact le_antisymm (neg_nonneg.mp hw) hp
      · have hw : 0 ≤ (w : ℍ).re := by rw [hR]; exact neg_nonneg.mpr (le_of_not_ge hp)
        exact (hp (hs.mpr hw)).elim
    have hm : mirror (z : ℍ) = (z : ℍ) :=
      UpperHalfPlane.ext_re_im (by rw [mirror_re, hz, neg_zero]) (mirror_im _)
    exact hm.symm.trans hzw

private theorem sectorProjection_eq_of_circle (e : ClosedDisk ≃ₜ ClosedDisk)
    (he : ∀ w : ClosedDisk, (e w : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (w : ℂ) ∈ sphere (0 : ℂ) 1) {z w : doubledSector} (hd : toDisk z = toDisk w)
    (hz : (e (toDisk z) : ℂ) ∈ sphere (0 : ℂ) 1) :
    sectorProjection z = sectorProjection w := by
  apply (sector_orbit_iff_mirror z.property w.property).mpr
  rcases (toDisk_eq_iff z w).mp hd with hzw | hzw
  · exact Or.inl hzw
  · rcases (toDisk_circle_iff z).mp ((he _).mp hz) with hR | hb
    · have hm : mirror (z : ℍ) = (z : ℍ) :=
        UpperHalfPlane.ext_re_im (by rw [mirror_re, hR, neg_zero]) (mirror_im _)
      exact Or.inl (hm.symm.trans hzw)
    · exact Or.inr ⟨hb, hzw⟩

theorem sectorValue_fibers (e : ClosedDisk ≃ₜ ClosedDisk)
    (he : ∀ w : ClosedDisk, (e w : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (w : ℂ) ∈ sphere (0 : ℂ) 1) (z w : doubledSector) :
    sectorValue e z = sectorValue e w ↔ sectorProjection z = sectorProjection w := by
  constructor
  · intro h
    by_cases hz : 0 ≤ (z : ℍ).re <;> by_cases hw : 0 ≤ (w : ℍ).re
    · simp only [sectorValue, if_pos hz, if_pos hw, OnePoint.coe_eq_coe] at h
      have hd := e.injective (Subtype.ext h)
      exact congrArg sectorProjection (equal_disk_same_half hd ⟨fun _ => hw, fun _ => hz⟩)
    · simp only [sectorValue, if_pos hz, if_neg hw] at h
      obtain ⟨hd, hc⟩ := (coe_eq_circleReflection_iff _ _).mp h
      have hc' : (e (toDisk z) : ℂ) ∈ sphere (0 : ℂ) 1 := by rw [hd]; exact hc
      exact sectorProjection_eq_of_circle e he (e.injective hd) hc'
    · simp only [sectorValue, if_neg hz, if_pos hw] at h
      obtain ⟨hd, hc⟩ := (coe_eq_circleReflection_iff _ _).mp h.symm
      exact sectorProjection_eq_of_circle e he (e.injective hd.symm) hc
    · simp only [sectorValue, if_neg hz, if_neg hw] at h
      have h' := OnePoint.coe_eq_coe.mp (circleReflection.injective h)
      have hd := e.injective (Subtype.ext h')
      exact congrArg sectorProjection (equal_disk_same_half hd
        ⟨fun hpos => (hz hpos).elim, fun hpos => (hw hpos).elim⟩)
  · intro h
    rcases (sector_orbit_iff_mirror z.property w.property).mp h with hzw | ⟨hb, hm⟩
    · exact congrArg (sectorValue e) (Subtype.ext hzw)
    · have hd := (toDisk_eq_iff z w).mpr (Or.inr hm)
      have hz := (he _).mpr ((toDisk_circle_iff z).mpr (Or.inr hb))
      have hw : (e (toDisk w) : ℂ) ∈ sphere (0 : ℂ) 1 := by rw [← hd]; exact hz
      rw [sectorValue_eq_on_circle e hz, sectorValue_eq_on_circle e hw, hd]

def quotientDiscMap (e : ClosedDisk ≃ₜ ClosedDisk)
    (he : ∀ w : ClosedDisk, (e w : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (w : ℂ) ∈ sphere (0 : ℂ) 1) : C(TriangleQuotient, OnePoint ℂ) :=
  sectorProjection_quotient.lift (f := ⟨sectorProjection, sectorProjection_quotient.continuous⟩)
    ⟨sectorValue e, sectorValue_continuous e he⟩
    (fun z w h => (sectorValue_fibers e he z w).mpr h)

theorem quotientDiscMap_projection (e : ClosedDisk ≃ₜ ClosedDisk)
    (he : ∀ w : ClosedDisk, (e w : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (w : ℂ) ∈ sphere (0 : ℂ) 1) (z : doubledSector) :
    quotientDiscMap e he (sectorProjection z) = sectorValue e z := by
  have hl := sectorProjection_quotient.lift_comp
    (f := ⟨sectorProjection, sectorProjection_quotient.continuous⟩)
    (⟨sectorValue e, sectorValue_continuous e he⟩ : C(doubledSector, OnePoint ℂ))
    (fun z w h => (sectorValue_fibers e he z w).mpr h)
  exact congrArg (fun f : C(doubledSector, OnePoint ℂ) => f z) hl

theorem quotientDiscMap_injective (e : ClosedDisk ≃ₜ ClosedDisk)
    (he : ∀ w : ClosedDisk, (e w : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (w : ℂ) ∈ sphere (0 : ℂ) 1) : Function.Injective (quotientDiscMap e he) := by
  intro x y h
  obtain ⟨z, rfl⟩ := sectorProjection_quotient.surjective x
  obtain ⟨w, rfl⟩ := sectorProjection_quotient.surjective y
  exact (sectorValue_fibers e he z w).mp (by simpa only [quotientDiscMap_projection] using h)

end Bolza.R2TriangleMap.Descent
