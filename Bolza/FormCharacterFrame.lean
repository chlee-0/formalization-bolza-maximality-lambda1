/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.FormPolarAlignment
public import Bolza.T3NativeCharacterIdentity

/-! Form-level character frame from covariant trials.

Setting of `FormTrialProjection`/`FormPolarAlignment`: forms D, M on ONE real vector
space, both symmetric, M ≥ 0; an M-orthonormal frame `E : Fin 3 → V` with the weak
identity `D (E i) x = Λ M (E i) x` for EVERY x; M-orthonormal trials with
`s = ∑ M (rem (trial i)) (rem (trial i)) < 1`. Linear maps R on V (the four changes)
preserve M and map each `E i` into the span of E.

* (a) `proj_comm`: `proj (R x) = R (proj x)`.
* (b) `proj_law`: a scalar law `R (trial i) = c i • trial j` passes to `w = proj ∘ trial`.
* (c) `gram_scalar`: if `RX (trial i) = turnX i i • trial i`, `RZ (trial i) = turnZ i i •
  trial i` and `RC (trial i) = trial (cyc i)`, the Gram matrix of w is `g • 1` with
  `g = 1 - s/3` (signs: pairs (0,1),(1,2) by turnX, (0,2) by turnZ; diagonal by cyc).
* (d) `character_frame`: `F i = (√g)⁻¹ • w i` is M-orthonormal, satisfies the weak
  identity, lies in span E, is mean-zero when E is, obeys every law that the trials obey,
  and `∑ M (F i - trial i) = 3(1-√g)² + s ≤ s + s²`.

This step is the proof of the Bolza gap theorem (`P_F` intertwines the trial span with F)
and the fact that projection and the positive inverse square root preserve covariance in
the uniform quartic budget. No spectral theorem or square-root uniqueness is used. The
native action R (invariance, span preservation) and the trial covariance laws are
hypotheses here; their native instantiation is separate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.FormCharacterFrame
open Matrix Bolza.FormTrialProjection Bolza.FormPolarAlignment

section Span
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (E : Fin 3 → V)

/-- An element of the span of an M-orthonormal frame equals its projection. -/
theorem span_eq_proj (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (x : V) (hx : x ∈ Submodule.span ℝ (Set.range E)) : proj M E x = x := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  simp only [proj, map_sum, map_smul, smul_eq_mul, hON]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp [mul_ite]

theorem proj_mem (x : V) : proj M E x ∈ Submodule.span ℝ (Set.range E) :=
  Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- (a) An M-preserving map that keeps the span of E commutes with the projection. -/
theorem proj_comm (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (R : V →ₗ[ℝ] V) (hRM : ∀ u v, M (R u) (R v) = M u v)
    (hRspan : ∀ i, R (E i) ∈ Submodule.span ℝ (Set.range E)) (x : V) :
    proj M E (R x) = R (proj M E x) := by
  -- a i j = M (E j) (R (E i)) and R (E i) = ∑ j, a i j • E j
  set a : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => M (E j) (R (E i)) with ha
  have hexp : ∀ i, R (E i) = ∑ j, a i j • E j := by
    intro i
    conv_lhs => rw [← span_eq_proj M E hON (R (E i)) (hRspan i)]
    rfl
  have horth : a * aᵀ = 1 := by
    ext i k
    have h := hRM (E i) (E k)
    rw [hON, hexp i, hexp k] at h
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      hON, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have horth' : aᵀ * a = 1 := mul_eq_one_comm.mp horth
  -- E j = ∑ i, a i j • R (E i)
  have hinv : ∀ j, E j = ∑ i, a i j • R (E i) := by
    intro j
    simp only [hexp, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ k, (∑ i, a i j * a i k) = if j = k then 1 else 0 := by
      intro k
      have := congrFun (congrFun horth' j) k
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
    simp_rw [← Finset.sum_smul, this, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hcoef : ∀ j, M (E j) (R x) = ∑ i, a i j * M (E i) x := by
    intro j
    rw [hinv j]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hRM]
  simp only [proj, map_sum, map_smul, hcoef, hexp, Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring_nf

/-- (b) Scalar laws pass from the trials to their projections. -/
theorem proj_law (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (R : V →ₗ[ℝ] V) (hRM : ∀ u v, M (R u) (R v) = M u v)
    (hRspan : ∀ i, R (E i) ∈ Submodule.span ℝ (Set.range E))
    (trial : Fin 3 → V) (c : Fin 3 → ℝ) (σ : Fin 3 → Fin 3)
    (hlaw : ∀ i, R (trial i) = c i • trial (σ i)) (i : Fin 3) :
    R (proj M E (trial i)) = c i • proj M E (trial (σ i)) := by
  rw [← proj_comm M E hON R hRM hRspan, hlaw, proj]
  simp only [proj, map_smul, smul_eq_mul, Finset.smul_sum, smul_smul]

end Span

section Gram
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (E : Fin 3 → V)

/-- (c) Covariance under the two half turns and the cycle makes the projected Gram scalar. -/
theorem gram_scalar (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hMs : ∀ x y, M x y = M y x)
    (RX RZ RC : V →ₗ[ℝ] V)
    (hXM : ∀ u v, M (RX u) (RX v) = M u v) (hZM : ∀ u v, M (RZ u) (RZ v) = M u v)
    (hCM : ∀ u v, M (RC u) (RC v) = M u v)
    (hXs : ∀ i, RX (E i) ∈ Submodule.span ℝ (Set.range E))
    (hZs : ∀ i, RZ (E i) ∈ Submodule.span ℝ (Set.range E))
    (hCs : ∀ i, RC (E i) ∈ Submodule.span ℝ (Set.range E))
    (trial : Fin 3 → V) (htON : ∀ i j, M (trial i) (trial j) = if i = j then 1 else 0)
    (hX : ∀ i, RX (trial i) = Octahedral.turnX i i • trial i)
    (hZ : ∀ i, RZ (trial i) = Octahedral.turnZ i i • trial i)
    (hC : ∀ i, RC (trial i) = trial (T3NativeCharacterIdentity.cyc i)) :
    gramM M (fun j => proj M E (trial j)) =
      (1 - (∑ i, M (rem M E (trial i)) (rem M E (trial i))) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  set w := fun j => proj M E (trial j)
  have lX : ∀ i, RX (w i) = Octahedral.turnX i i • w i := fun i =>
    proj_law M E hON RX hXM hXs trial _ id hX i
  have lZ : ∀ i, RZ (w i) = Octahedral.turnZ i i • w i := fun i =>
    proj_law M E hON RZ hZM hZs trial _ id hZ i
  have lC : ∀ i, RC (w i) = w (T3NativeCharacterIdentity.cyc i) := by
    intro i
    have h := proj_law M E hON RC hCM hCs trial (fun _ => 1) T3NativeCharacterIdentity.cyc
      (fun i => by rw [hC, one_smul]) i
    rwa [one_smul] at h
  -- off-diagonal entries vanish
  have offX : ∀ i j, Octahedral.turnX i i * Octahedral.turnX j j = -1 → M (w i) (w j) = 0 := by
    intro i j hij
    have h := hXM (w i) (w j)
    rw [lX, lX] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have h2 : (Octahedral.turnX i i * Octahedral.turnX j j) * M (w i) (w j) = M (w i) (w j) := by
      linear_combination h
    rw [hij] at h2
    linarith
  have offZ : ∀ i j, Octahedral.turnZ i i * Octahedral.turnZ j j = -1 → M (w i) (w j) = 0 := by
    intro i j hij
    have h := hZM (w i) (w j)
    rw [lZ, lZ] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have h2 : (Octahedral.turnZ i i * Octahedral.turnZ j j) * M (w i) (w j) = M (w i) (w j) := by
      linear_combination h
    rw [hij] at h2
    linarith
  have p01 : M (w 0) (w 1) = 0 := offX 0 1 (by simp [Octahedral.turnX])
  have p10 : M (w 1) (w 0) = 0 := offX 1 0 (by simp [Octahedral.turnX])
  have p12 : M (w 1) (w 2) = 0 := offX 1 2 (by simp [Octahedral.turnX])
  have p21 : M (w 2) (w 1) = 0 := offX 2 1 (by simp [Octahedral.turnX])
  have p02 : M (w 0) (w 2) = 0 := offZ 0 2 (by simp [Octahedral.turnZ])
  have p20 : M (w 2) (w 0) = 0 := offZ 2 0 (by simp [Octahedral.turnZ])
  have hoff : ∀ i j, i ≠ j → M (w i) (w j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact p01 | exact p10 | exact p12 | exact p21 | exact p02 | exact p20
  -- diagonal entries are equal
  have hdiag : ∀ i, M (w (T3NativeCharacterIdentity.cyc i)) (w (T3NativeCharacterIdentity.cyc i)) =
      M (w i) (w i) := by
    intro i
    rw [← lC, hCM]
  have d02 : M (w 2) (w 2) = M (w 0) (w 0) := hdiag 0
  have d10 : M (w 0) (w 0) = M (w 1) (w 1) := hdiag 1
  -- trace via gram_split
  have hsplit := gram_split M E hON hMs trial htON
  have htr := congrArg Matrix.trace hsplit
  have hdiag_s : ∀ i, M (w i) (w i) = 1 - M (rem M E (trial i)) (rem M E (trial i)) := by
    intro i
    have := congrFun (congrFun hsplit i) i
    simpa [gramM, w] using this
  have hg : ∀ i, M (w i) (w i) = 1 - (∑ k, M (rem M E (trial k)) (rem M E (trial k))) / 3 := by
    have h0 := hdiag_s 0
    have h1 := hdiag_s 1
    have h2 := hdiag_s 2
    intro i
    simp only [Fin.sum_univ_three]
    fin_cases i <;> simp <;> linarith
  ext i j
  simp only [gramM, of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp [hg i, w]
  · simp [hij, hoff i j hij, w]

end Gram

section Frame
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (D M : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (E : Fin 3 → V)

theorem sqrt_defect (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    3 * (1 - Real.sqrt (1 - s / 3)) ^ 2 ≤ s ^ 2 := by
  have hg0 : 0 ≤ 1 - s / 3 := by linarith
  have hg1 : 1 - s / 3 ≤ 1 := by linarith
  have hsq : 1 - s / 3 ≤ Real.sqrt (1 - s / 3) := by
    rw [Real.le_sqrt hg0 hg0]
    nlinarith
  have hle1 : Real.sqrt (1 - s / 3) ≤ 1 := Real.sqrt_le_one.mpr hg1
  have h : 0 ≤ 1 - Real.sqrt (1 - s / 3) := by linarith
  have h' : 1 - Real.sqrt (1 - s / 3) ≤ s / 3 := by linarith
  have := mul_le_mul h' h' h (by linarith)
  nlinarith

/-- (d) The scaled projected trials form the character frame. -/
theorem character_frame (hON : ∀ i j, M (E i) (E j) = if i = j then 1 else 0)
    (hMs : ∀ x y, M x y = M y x) (hMpos : ∀ x, 0 ≤ M x x)
    (Λ : ℝ) (heig : ∀ i w, D (E i) w = Λ * M (E i) w)
    (one : V) (hone : ∀ i, M one (E i) = 0)
    (RX RZ RC : V →ₗ[ℝ] V)
    (hXM : ∀ u v, M (RX u) (RX v) = M u v) (hZM : ∀ u v, M (RZ u) (RZ v) = M u v)
    (hCM : ∀ u v, M (RC u) (RC v) = M u v)
    (hXs : ∀ i, RX (E i) ∈ Submodule.span ℝ (Set.range E))
    (hZs : ∀ i, RZ (E i) ∈ Submodule.span ℝ (Set.range E))
    (hCs : ∀ i, RC (E i) ∈ Submodule.span ℝ (Set.range E))
    (trial : Fin 3 → V) (htON : ∀ i j, M (trial i) (trial j) = if i = j then 1 else 0)
    (hX : ∀ i, RX (trial i) = Octahedral.turnX i i • trial i)
    (hZ : ∀ i, RZ (trial i) = Octahedral.turnZ i i • trial i)
    (hC : ∀ i, RC (trial i) = trial (T3NativeCharacterIdentity.cyc i))
    (hs1 : ∑ i, M (rem M E (trial i)) (rem M E (trial i)) < 1) :
    let s := ∑ i, M (rem M E (trial i)) (rem M E (trial i))
    let F : Fin 3 → V := fun i => (Real.sqrt (1 - s / 3))⁻¹ • proj M E (trial i)
    (∀ i j, M (F i) (F j) = if i = j then 1 else 0) ∧
    (∀ i x, D (F i) x = Λ * M (F i) x) ∧
    (∀ i, F i ∈ Submodule.span ℝ (Set.range E)) ∧
    (∀ i, M one (F i) = 0) ∧
    (∀ (R : V →ₗ[ℝ] V), (∀ u v, M (R u) (R v) = M u v) →
      (∀ i, R (E i) ∈ Submodule.span ℝ (Set.range E)) →
      ∀ (c : Fin 3 → ℝ) (σ : Fin 3 → Fin 3), (∀ i, R (trial i) = c i • trial (σ i)) →
      ∀ i, R (F i) = c i • F (σ i)) ∧
    ∑ i, M (F i - trial i) (F i - trial i) = 3 * (1 - Real.sqrt (1 - s / 3)) ^ 2 + s ∧
    ∑ i, M (F i - trial i) (F i - trial i) ≤ s + s ^ 2 := by
  intro s F
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => hMpos _
  set g := 1 - s / 3 with hgdef
  have hgpos : 0 < g := by simp only [hgdef]; linarith
  have hsg : 0 < Real.sqrt g := Real.sqrt_pos.mpr hgpos
  set k := (Real.sqrt g)⁻¹
  have hks : k * Real.sqrt g = 1 := inv_mul_cancel₀ hsg.ne'
  have hkg : k * k * g = 1 := by
    rw [← Real.mul_self_sqrt hgpos.le]
    calc k * k * (Real.sqrt g * Real.sqrt g) = (k * Real.sqrt g) * (k * Real.sqrt g) := by ring
      _ = 1 := by rw [hks]; ring
  have hG := gram_scalar M E hON hMs RX RZ RC hXM hZM hCM hXs hZs hCs trial htON hX hZ hC
  have hwent : ∀ i j, M (proj M E (trial i)) (proj M E (trial j)) =
      if i = j then g else 0 := by
    intro i j
    have := congrFun (congrFun hG i) j
    simp only [gramM, of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    rw [this]
    split_ifs <;> simp [g, s]
  have hFF : ∀ i j, M (F i) (F j) = if i = j then 1 else 0 := by
    intro i j
    simp only [F, map_smul, LinearMap.smul_apply, smul_eq_mul, hwent]
    split_ifs
    · linear_combination hkg
    · ring
  have hDw : ∀ i x, D (proj M E (trial i)) x = Λ * M (proj M E (trial i)) x := by
    intro i x
    rw [form_proj_left, form_proj_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [heig]; ring
  refine ⟨hFF, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    simp only [F, map_smul, LinearMap.smul_apply, smul_eq_mul, hDw]
    ring
  · intro i
    exact Submodule.smul_mem _ _ (proj_mem M E _)
  · intro i
    simp only [F, map_smul, smul_eq_mul]
    rw [hMs one (proj M E (trial i)), form_proj_left M E M]
    simp [hMs (E _) one, hone]
  · intro R hRM hRs c σ hlaw i
    simp only [F, map_smul, proj_law M E hON R hRM hRs trial c σ hlaw i]
    exact smul_comm _ _ _
  · -- distance identity and bound
    have hR : ∀ a b, M (proj M E (trial a)) (rem M E (trial b)) = 0 := fun a b =>
      form_proj_rem M E M (fun k w => M_E_rem M E hON hMs k w) _ _
    have hdist : ∀ i, M (F i - trial i) (F i - trial i) =
        (1 - Real.sqrt g) ^ 2 + M (rem M E (trial i)) (rem M E (trial i)) := by
      intro i
      have hdec : F i - trial i = (k - 1) • proj M E (trial i) - rem M E (trial i) := by
        conv_lhs => rw [← proj_add_rem M E (trial i)]
        simp only [F, sub_smul, one_smul]
        abel
      rw [hdec]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hR, hMs (rem M E (trial i)) (proj M E (trial i)), hwent, ite_true, sub_zero, mul_zero,
        zero_sub]
      have hkm : (k - 1) * Real.sqrt g = 1 - Real.sqrt g := by rw [sub_mul, hks, one_mul]
      have hk1 : (k - 1) * ((k - 1) * g) = (1 - Real.sqrt g) ^ 2 := by
        have hsq : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hgpos.le
        linear_combination (-(k - 1) ^ 2) * hsq +
          ((k - 1) * Real.sqrt g + (1 - Real.sqrt g)) * hkm
      linear_combination hk1
    have hsum : ∑ i, M (F i - trial i) (F i - trial i) = 3 * (1 - Real.sqrt g) ^ 2 + s := by
      simp only [hdist, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    refine ⟨hsum, ?_⟩
    rw [hsum]
    have := sqrt_defect s hs0 hs1
    linarith

end Frame

end Bolza.FormCharacterFrame

run_cmd do
  for n in [``Bolza.FormCharacterFrame.span_eq_proj,
      ``Bolza.FormCharacterFrame.proj_mem,
      ``Bolza.FormCharacterFrame.proj_comm,
      ``Bolza.FormCharacterFrame.proj_law,
      ``Bolza.FormCharacterFrame.gram_scalar,
      ``Bolza.FormCharacterFrame.sqrt_defect,
      ``Bolza.FormCharacterFrame.character_frame] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.FormCharacterFrame.span_eq_proj
#print axioms Bolza.FormCharacterFrame.proj_mem
#print axioms Bolza.FormCharacterFrame.proj_comm
#print axioms Bolza.FormCharacterFrame.proj_law
#print axioms Bolza.FormCharacterFrame.gram_scalar
#print axioms Bolza.FormCharacterFrame.sqrt_defect
#print axioms Bolza.FormCharacterFrame.character_frame
