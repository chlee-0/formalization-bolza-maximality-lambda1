/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.PowerDisk

/-! The actual local quotient homeomorphism, including the marked value. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.FilledChart

open Topology Set Metric
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.LocalPower
open Bolza.R2EOctagonBelyiSide.PowerDisk
open Bolza.R2EOctagonBelyiSide.TriangleProper (triangleActionOnHalfPlane)

/-- The actual open neighborhood of the triangle orbit. -/
def orbitDisk (z : ℍ) (δ : ℝ) : Set TriangleQuotient := pTriangle '' upstairsDisk z δ

theorem orbitDisk_open (z : ℍ) (δ : ℝ) : IsOpen (orbitDisk z δ) :=
  pTriangle_isOpenQuotientMap.isOpenMap _ (upstairsDisk_open z δ)

theorem diskProjection_mapsTo (z : ℍ) (δ : ℝ) :
    MapsTo pTriangle (upstairsDisk z δ) (orbitDisk z δ) :=
  fun w hw => ⟨w, hw, rfl⟩

/-- Restriction of the actual quotient projection to the Cayley disk and its image. -/
def diskProjection (z : ℍ) (δ : ℝ) : C(upstairsDisk z δ, orbitDisk z δ) :=
  ⟨(diskProjection_mapsTo z δ).restrict pTriangle (upstairsDisk z δ) (orbitDisk z δ),
    Continuous.restrict (diskProjection_mapsTo z δ) pTriangle_isOpenQuotientMap.continuous⟩

theorem diskProjection_surjective (z : ℍ) (δ : ℝ) :
    Function.Surjective (diskProjection z δ) := by
  rintro ⟨y, w, hw, rfl⟩
  exact ⟨⟨w, hw⟩, rfl⟩

theorem diskProjection_quotient (z : ℍ) (δ : ℝ) :
    IsQuotientMap (diskProjection z δ) :=
  (pTriangle_isOpenQuotientMap.isOpenMap.mapsToRestrict (upstairsDisk_open z δ)
    (diskProjection_mapsTo z δ)).isQuotientMap (diskProjection z δ).continuous
    (diskProjection_surjective z δ)

/-- The equality relation that permits the local power coordinate to descend. -/
def PowerFibersOn (z : ℍ) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ w ∈ upstairsDisk z δ, ∀ v ∈ upstairsDisk z δ,
    pTriangle w = pTriangle v ↔ powerCoordinate z n w = powerCoordinate z n v

theorem powerDiskMap_factors (z : ℍ) (n : ℕ) (hn : 0 < n) (δ : ℝ)
    (h : PowerFibersOn z n δ) :
    Function.FactorsThrough (powerDiskMap z n hn δ) (diskProjection z δ) := by
  intro x y he
  apply Subtype.ext
  exact (h x x.property y y.property).mp (congrArg Subtype.val he)

/-- The filled power coordinate descended through the actual quotient map. -/
def orbitPower (z : ℍ) (n : ℕ) (hn : 0 < n) (δ : ℝ) (h : PowerFibersOn z n δ) :
    C(orbitDisk z δ, ball (0 : ℂ) (δ ^ n)) :=
  (diskProjection_quotient z δ).lift (powerDiskMap z n hn δ) (powerDiskMap_factors z n hn δ h)

@[simp] theorem orbitPower_projection (z : ℍ) (n : ℕ) (hn : 0 < n) (δ : ℝ)
    (h : PowerFibersOn z n δ) (w : upstairsDisk z δ) :
    orbitPower z n hn δ h (diskProjection z δ w) = powerDiskMap z n hn δ w := by
  have he := (diskProjection_quotient z δ).lift_comp
    (powerDiskMap z n hn δ) (powerDiskMap_factors z n hn δ h)
  exact congrArg (fun f : C(upstairsDisk z δ, ball (0 : ℂ) (δ ^ n)) => f w) he

theorem orbitPower_injective (z : ℍ) (n : ℕ) (hn : 0 < n) (δ : ℝ)
    (h : PowerFibersOn z n δ) : Function.Injective (orbitPower z n hn δ h) := by
  intro x y he
  obtain ⟨w, rfl⟩ := diskProjection_surjective z δ x
  obtain ⟨v, rfl⟩ := diskProjection_surjective z δ y
  simp only [orbitPower_projection] at he
  apply Subtype.ext
  exact (h w w.property v v.property).mpr (congrArg Subtype.val he)

theorem orbitPower_surjective (z : ℍ) (n : ℕ) (hn : 0 < n) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (h : PowerFibersOn z n δ) :
    Function.Surjective (orbitPower z n hn δ h) := by
  intro y
  obtain ⟨w, rfl⟩ := powerDiskMap_surjective z n hn hδ hδ1 y
  exact ⟨diskProjection z δ w, orbitPower_projection z n hn δ h w⟩

theorem orbitPower_open (z : ℍ) (n : ℕ) (hn : 0 < n) (δ : ℝ)
    (h : PowerFibersOn z n δ) : IsOpenMap (orbitPower z n hn δ h) := by
  apply IsOpenMap.of_comp (diskProjection z δ).continuous (diskProjection_surjective z δ)
  have he : (orbitPower z n hn δ h) ∘ (diskProjection z δ) = ⇑(powerDiskMap z n hn δ) :=
    funext (orbitPower_projection z n hn δ h)
  rw [he]
  exact powerDiskMap_open z n hn δ

/-- A local homeomorphism from the actual orbit disk to the filled power disk. -/
def filledPowerHomeomorph (z : ℍ) (n : ℕ) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (h : PowerFibersOn z n δ) : orbitDisk z δ ≃ₜ ball (0 : ℂ) (δ ^ n) :=
  (Equiv.ofBijective (orbitPower z n hn δ h)
    ⟨orbitPower_injective z n hn δ h, orbitPower_surjective z n hn hδ hδ1 h⟩)
    |>.toHomeomorphOfContinuousOpen (orbitPower z n hn δ h).continuous (orbitPower_open z n hn δ h)

/-- The filled orbifold chart with the exact powered Cayley expression upstairs. -/
theorem exists_filledPowerChart (z : ℍ) (g : triangleGroup) (n : ℕ) (hn : 0 < n)
    (horder : orderOf g = n) (hstab : MulAction.stabilizer triangleGroup z = Subgroup.zpowers g) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧
      ∃ e : orbitDisk z δ ≃ₜ ball (0 : ℂ) (δ ^ n),
        ∀ w : upstairsDisk z δ, (e (diskProjection z δ w) : ℂ) = powerCoordinate z n w := by
  obtain ⟨ρ, hρ, hlocal⟩ := exists_powerCoordinate_ball z g n hn horder hstab
  obtain ⟨δ, hδ, hδ1, hsub⟩ := exists_upstairsDisk_subset_ball z hρ
  have h : PowerFibersOn z n δ :=
    fun w hw v hv => hlocal w (hsub hw) v (hsub hv)
  refine ⟨δ, hδ, hδ1, filledPowerHomeomorph z n hn hδ hδ1 h, fun w => ?_⟩
  change (orbitPower z n hn δ h (diskProjection z δ w) : ℂ) = _
  rw [orbitPower_projection] <;> rfl

def powerDiskOpens (n : ℕ) (δ : ℝ) : TopologicalSpace.Opens ℂ :=
  ⟨ball 0 (δ ^ n), isOpen_ball⟩

theorem powerDiskOpens_nonempty (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Set.Nonempty (powerDiskOpens n δ : Set ℂ) := ⟨0, mem_ball_self (pow_pos hδ n)⟩

def powerDiskInclusion (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    OpenPartialHomeomorph (ball (0 : ℂ) (δ ^ n)) ℂ :=
  (powerDiskOpens n δ).openPartialHomeomorphSubtypeCoe (powerDiskOpens_nonempty n hδ).to_subtype

theorem powerDiskInclusion_source (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (powerDiskInclusion n hδ).source = univ :=
  rfl

theorem powerDiskInclusion_target (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (powerDiskInclusion n hδ).target = ball (0 : ℂ) (δ ^ n) :=
  TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target (powerDiskOpens n δ)
    (powerDiskOpens_nonempty n hδ).to_subtype

/-- View a filled power homeomorphism as a complex chart on the triangle quotient. -/
def toPowerPartialChart (z : ℍ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (e : orbitDisk z δ ≃ₜ ball (0 : ℂ) (δ ^ n)) :
    OpenPartialHomeomorph TriangleQuotient ℂ :=
  (e.toOpenPartialHomeomorph.trans (powerDiskInclusion n hδ)).lift_openEmbedding
    (orbitDisk_open z δ).isOpenEmbedding_subtypeVal

theorem toPowerPartialChart_source (z : ℍ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (e : orbitDisk z δ ≃ₜ ball (0 : ℂ) (δ ^ n)) :
    (toPowerPartialChart z n hδ e).source = orbitDisk z δ := by
  rw [toPowerPartialChart, OpenPartialHomeomorph.lift_openEmbedding_source,
    OpenPartialHomeomorph.trans_source, powerDiskInclusion_source, Set.preimage_univ,
    Set.inter_univ, Homeomorph.toOpenPartialHomeomorph_source]
  exact Subtype.coe_image_univ _

theorem toPowerPartialChart_target (z : ℍ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (e : orbitDisk z δ ≃ₜ ball (0 : ℂ) (δ ^ n)) :
    (toPowerPartialChart z n hδ e).target = ball (0 : ℂ) (δ ^ n) := by
  rw [toPowerPartialChart, OpenPartialHomeomorph.lift_openEmbedding_target,
    OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
    Set.preimage_univ, Set.inter_univ, powerDiskInclusion_target]

theorem toPowerPartialChart_apply (z : ℍ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (e : orbitDisk z δ ≃ₜ ball (0 : ℂ) (δ ^ n)) (x : orbitDisk z δ) :
    toPowerPartialChart z n hδ e (x : TriangleQuotient) = (e x : ℂ) := by
  rw [toPowerPartialChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
    OpenPartialHomeomorph.trans_apply] <;> rfl

/-- A chart whose domain and range are open and whose quotient expression includes the center. -/
theorem exists_filledPowerPartialChart (z : ℍ) (g : triangleGroup) (n : ℕ) (hn : 0 < n)
    (horder : orderOf g = n) (hstab : MulAction.stabilizer triangleGroup z = Subgroup.zpowers g) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ e : OpenPartialHomeomorph TriangleQuotient ℂ,
      e.source = orbitDisk z δ ∧ e.target = ball 0 (δ ^ n) ∧
        ∀ w ∈ upstairsDisk z δ, e (pTriangle w) = powerCoordinate z n w := by
  obtain ⟨δ, hδ, hδ1, e, he⟩ := exists_filledPowerChart z g n hn horder hstab
  refine ⟨δ, hδ, hδ1, toPowerPartialChart z n hδ e, toPowerPartialChart_source z n hδ e,
    toPowerPartialChart_target z n hδ e, fun w hw => ?_⟩
  exact (toPowerPartialChart_apply z n hδ e (diskProjection z δ ⟨w, hw⟩)).trans (he ⟨w, hw⟩)

end Bolza.R2EOctagonBelyiSide.FilledChart
