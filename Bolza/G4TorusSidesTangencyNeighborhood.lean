/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesIsolatedTangency
import all Bolza.G4TorusSidesIsolatedTangency
import all Bolza.G4TorusSidesNativeCrosscut
import Bolza.G4TorusSidesHalfDiskDetour

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesTangencyNeighborhood

open Set Metric Topology TauCeti PaperSkeleton.Model
open G4TorusSidesCrosscutRim G4TorusSidesNativeCrosscut
open G4TorusSidesOneSidedTraceDisk G4TorusSidesHalfDiskDetour
open G4TorusSidesSupportedContacts G4TorusSidesIsolatedTangency

/-- Expose the support of the one-contact deletion so that the moving
trace agrees with the original near every surviving contact. -/
theorem exists_supported_tangency_removal {X : Surface} {K L : Set X.carrier} {z : X.carrier}
    (hz : z ∈ K ∩ L) (hfinite : (K ∩ L).Finite) (htan : OneSidedContact K L z) :
    ∃ (A : Set X.carrier) (_ : Disk ≃ₜ A) (F : X.carrier ≃ₜ X.carrier),
      IsClosed A ∧ Disjoint A ((K ∩ L) \ {z}) ∧ (∀ w ∉ A, F w = w) ∧
      F '' K ∩ L = (K ∩ L) \ {z} := by
  obtain ⟨W, f, a, b, ℓ, c, n, hW, hzW, hf, hfB, ha, hb, hab, h₀, h₁, hn, htrace, hside⟩ := htan
  let O := ((K ∩ L) \ {z})ᶜ
  have hfO : ((K ∩ L) \ {z}).Finite := hfinite.subset sdiff_subset
  have hzO : z ∈ O := fun h => h.2 (mem_singleton z)
  obtain ⟨A, D, a', b', u, hu, hAO, _, hDz, htrace', hℓa, hℓb, hL⟩ :=
    exists_one_sided_trace_disk hW hzW hz.1 hfO.isClosed.isOpen_compl hzO f hf hfB
      ha hb hab htrace ℓ c h₀ h₁ hside
  have ha'b' : a' ≠ b' :=
    fun he => zero_ne_one (hu.injective (u.source.trans (he.trans u.target.symm)))
  obtain ⟨_, ha', hb', _⟩ := Path.isCrosscut_def.mp hu
  rw [frontier_ball (0 : ℂ) one_ne_zero] at ha' hb'
  obtain ⟨m, hm, hℓm⟩ := exists_positive_disk_point ℓ hn
  obtain ⟨v, hv, hℓv⟩ := exists_crosscut_on_open_side zero_lt_one ha' hb' ha'b' hm ℓ hℓa hℓb hℓm
  obtain ⟨F, hF, hfix⟩ := exists_supported_crosscut_replacement D u v hu hv
  have hzA : z ∈ A := by
    rw [← hDz]
    exact (D ⟨0, mem_closedBall_self zero_le_one⟩).property
  have hcontact (w : X.carrier) (hw : w ∈ K ∩ L) (hwA : w ∈ A) : w = z := by
    by_contra hne
    exact hAO hwA ⟨hw, fun he => hne (mem_singleton_iff.mp he)⟩
  have hrim (w : Disk) (hw : w.val ∈ Rim) (hwK : (D w).val ∈ K) :
      (D w).val ∉ L := by
    intro hwL
    exact rim_point_ne_center D w hw
      ((hcontact (D w).val ⟨hwK, hwL⟩ (D w).property).trans hDz.symm)
  have hclear : Disjoint (F '' (K ∩ A)) L := by
    apply disjoint_left.mpr
    rintro _ ⟨w, hw, rfl⟩ hwL
    have hwK := hw.1
    rw [htrace'] at hw
    obtain ⟨t, ht⟩ := hw
    let vD : Disk := ⟨v t, cut_subset_disk hv (mem_range_self t)⟩
    let uD : Disk := ⟨u t, cut_subset_disk hu (mem_range_self t)⟩
    have he : F w = (D vD).val := (congrArg F ht).symm.trans (hF t)
    have hvL : (D vD).val ∈ L := by
      rw [← he]
      exact hwL
    have hvK (heq : v t = u t) : (D vD).val ∈ K := by
      have hDuv : vD = uD := Subtype.ext heq
      rw [hDuv, show (D uD).val = w from ht]
      exact hwK
    by_cases ht₀ : t = 0
    · exact hrim vD (by change v t ∈ Rim; rwa [ht₀, v.source])
        (hvK (by rw [ht₀, v.source, u.source])) hvL
    by_cases ht₁ : t = 1
    · exact hrim vD (by change v t ∈ Rim; rwa [ht₁, v.target])
        (hvK (by rw [ht₁, v.target, u.target])) hvL
    have htI : t ∈ Ioo (0 : unitInterval) 1 :=
      ⟨lt_of_le_of_ne t.property.1 (fun h => ht₀ h.symm), lt_of_le_of_ne t.property.2 ht₁⟩
    exact (not_le_of_gt (hℓv t htI)) (hL vD hvL)
  refine ⟨A, D, F, disk_subset_closed D, disjoint_left.mpr (fun _ hw => hAO hw), hfix, ?_⟩
  rw [intersection_after_local_move F hfix hclear]
  ext w
  constructor
  · rintro ⟨hw, hwA⟩
    refine ⟨hw, fun hwz => hwA ?_⟩
    rw [mem_singleton_iff.mp hwz]
    exact hzA
  · rintro ⟨hw, hwz⟩
    exact ⟨hw, fun hwA => hwz (mem_singleton_iff.mpr (hcontact w hw hwA))⟩

end Bolza.G4TorusSidesTangencyNeighborhood
