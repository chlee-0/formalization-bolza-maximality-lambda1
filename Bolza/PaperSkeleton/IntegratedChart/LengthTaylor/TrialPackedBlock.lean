/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.TrialPackedModel
/-! Node majorants of degree two for the trial rows: the shared models, the rows of one block, and the comparison with a stored table. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Model (Nm Nf Qn tΦ tφ tU)
variable {ξ : Fin 3 → ℝ}

/-! ## One trapezoid -/

/-- `2 √(y (T - y)) / (T (T - 1))` -/
noncomputable def jcR (Y T : ℝ) : ℝ := 2 * (1 / (T - 1) * (Y * (T - Y) * (1 / √(Y * (T - Y)))) * (1 / T))
/-- meaning of the models of one trapezoid; `g` stands for `a/2` -/
structure Tr.ok4 (ξ : Fin 3 → ℝ) (R : Tr) (Y T t0 g : ℝ) : Prop where
  mu : M ξ 4 R.W.1 (1 / (T - 1) * (Y - 1))
  mx4 : M ξ 4 R.W.2.1 (4 * ((1 - 1 / T) * ((1 - 1 / T) * (1 / (T - 1))) * Y))
  mhTT : M ξ 4 R.W.2.2.1 (1 / (T - 1) * (T - Y) * (1 / T * (1 / T)))
  mhY : M ξ 4 R.W.2.2.2 (1 / (T - 1) * Y)
  mE0 : M ξ 4 R.E.1 (2 * ym Y T - 2 * zz Y T)
  mE1 : M ξ 4 R.E.2.1 (4 * (zz Y T * (1 / T)))
  mE2 : M ξ 4 R.E.2.2 (-2 * (zz Y T * (1 / T) * (1 / T)))
  mK0 : M ξ 4 R.K.1 ((1 - 1 / T) * (2 * ym Y T - 2 * zz Y T))
  mK1 : M ξ 4 R.K.2.1 ((1 - 1 / T) * (4 * (zz Y T * (1 / T))))
  mK2 : M ξ 4 R.K.2.2 ((1 - 1 / T) * (-2 * (zz Y T * (1 / T) * (1 / T))))
  mytm : M ξ 4 R.b.1 (ym Y T)
  mbb : M ξ 4 R.b.2.1 (zz Y T * (1 - 1 / T))
  mtY : M ξ 4 R.b.2.2.1 (T * (1 / √(Y * (T - Y))) / 2 * Y)
  mcon : M ξ 4 R.b.2.2.2.1 (T * (1 / √(Y * (T - Y))) / 2 * (T - Y) * (1 / T * (1 / T)))
  myk : M ξ 4 R.b.2.2.2.2 (T * (1 / √(Y * (T - Y))) / 2 * Y * ((T - Y) * ((1 - 1 / T) * ((1 - 1 / T) * (1 / (T - 1))))))
  mt0 : M ξ 4 R.t.1 t0
  mta : M ξ 4 R.t.2 (t0 * g)
theorem trPre4_ok (hξ : ∀ i, |ξ i| ≤ 1) {L : Bl} {T Y t0 g : ℝ} {mY mt ml : Mo} (hL : L.ok ξ T) (hY : M ξ 5 mY Y) (ht : M ξ 5 mt t0) (hg : M ξ 5 ml g) {c : Tr → Mo → Bool} (hc : trPre4 L mY mt ml c = true) :
    ∃ (R : Tr) (j : Mo), c R j = true ∧ M ξ 4 j (jcR Y T) ∧ R.ok4 ξ Y T t0 g ∧ 0 < Y * (T - Y) := by
  simp only [trPre4, fT5, fM_eq] at hc
  have Ty := hL.mT.sub hξ hY
  obtain ⟨_, hc, P⟩ := mn_ok hξ hY Ty hc
  obtain ⟨_, hc, im, pos⟩ := isqn_ok hξ (.inr rfl) P hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ hY hL.mT hc
  obtain ⟨_, hc, ytm⟩ := mn_ok hξ a im hc
  obtain ⟨_, hc, hT⟩ := mn_ok hξ hL.mh2 Ty hc
  obtain ⟨_, hc, z⟩ := mn_ok hξ ytm hT hc
  obtain ⟨_, hc, z1⟩ := mn_ok hξ z hL.miT hc
  obtain ⟨_, hc, z2⟩ := mn_ok hξ z1 hL.miT hc
  obtain ⟨_, hc, E0⟩ := n0_ok hξ ((ytm.sm1 hξ 2).sub hξ (z.sm1 hξ 2)) hc
  have E1 := z1.sm1 hξ 4
  have E2 := z2.sm1 hξ (-2)
  obtain ⟨_, hc, K0⟩ := mn_ok hξ hL.mka E0 hc
  obtain ⟨_, hc, K1⟩ := mn_ok hξ hL.mka E1 hc
  obtain ⟨_, hc, K2⟩ := mn_ok hξ hL.mka E2 hc
  obtain ⟨_, hc, bb⟩ := mn_ok hξ z hL.mka hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ hL.mT im hc
  obtain ⟨_, hc, tm⟩ := half_ok hξ a hc
  obtain ⟨_, hc, tY⟩ := mn_ok hξ tm hY hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ tm Ty hc
  obtain ⟨_, hc, i2⟩ := mn_ok hξ hL.miT hL.miT hc
  obtain ⟨_, hc, con⟩ := mn_ok hξ a i2 hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ Ty hL.mk2 hc
  obtain ⟨_, hc, yk⟩ := mn_ok hξ tY a hc
  obtain ⟨_, hc, u⟩ := mn_ok hξ hL.mh2 (hY.add (m1_ok 5)) hc
  obtain ⟨_, hc, hTT⟩ := mn_ok hξ hT i2 hc
  obtain ⟨_, hc, hY'⟩ := mn_ok hξ hL.mh2 hY hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ hL.mk2 hY hc
  have x4 := a.sm1 hξ 4
  obtain ⟨_, hc, ta⟩ := mn_ok hξ ht hg hc
  obtain ⟨_, hc, m⟩ := mn_ok hξ P im hc
  obtain ⟨_, hc, m⟩ := mn_ok hξ hL.mh2 m hc
  obtain ⟨_, hc, m⟩ := mn_ok hξ m hL.miT hc
  refine ⟨_, _, hc, ((m.sm1 hξ 2).tr4 hξ).sc ?_, ⟨(u.tr4 hξ).sc ?_, (x4.tr4 hξ).sc ?_, hTT.tr4 hξ, hY'.tr4 hξ, (E0.tr4 hξ).sc ?_, (E1.tr4 hξ).sc ?_, (E2.tr4 hξ).sc ?_, (K0.tr4 hξ).sc ?_, (K1.tr4 hξ).sc ?_,
    (K2.tr4 hξ).sc ?_, ytm.tr4 hξ, bb.tr4 hξ, tY.tr4 hξ, con.tr4 hξ, yk.tr4 hξ, ht.tr4 hξ, ta.tr4 hξ⟩, pos⟩
  all_goals (try simp only [zz, ym, jcR]); push_cast; ring


/-- the lists `Y`, `X`, `J` of a trapezoid row -/
noncomputable def rYl (Y T t0 g u : ℝ) : List ℝ :=
  [rC0 t0 g u * (2 * ym Y T - 2 * zz Y T), rC0 t0 g u * (4 * (zz Y T * (1 / T))), rC0 t0 g u * (-2 * (zz Y T * (1 / T) * (1 / T))),
   (1 - 1 / T) * (2 * ym Y T - 2 * zz Y T), (1 - 1 / T) * (4 * (zz Y T * (1 / T))), (1 - 1 / T) * (-2 * (zz Y T * (1 / T) * (1 / T)))]
noncomputable def rXl (Y T t0 r u : ℝ) : List ℝ := [-ym Y T * rE T t0 r u, -(zz Y T * (1 - 1 / T)) * rF t0 r u, -(zz Y T * (1 - 1 / T)) * rF t0 r u * (1 / T)]
theorem rX_split (Y T t0 g r u : ℝ) : rX Y T t0 g r u = rYl Y T t0 g u ++ rXl Y T t0 r u := rfl
/-- `(C₁₁, C₁₂, C₂₂, J)` at a node of a trapezoid row -/
noncomputable def trCv (Y T t0 g r u : ℝ) (p : Nw) : ℝ × ℝ × ℝ × ℝ :=
  tr4C (rW Y T t0 r u) (rYl Y T t0 g u) (rXl Y T t0 r u) [rC0 t0 g u, 1 - 1 / T] [rC0 t0 g u * jcR Y T, (1 - 1 / T) * jcR Y T] (rB Y T t0 r u) p

/-- **Result of a list of nodes `n`**: node models with the nodewise statement, and enclosures of their sums. -/
def Res (ξ : Fin 3 → ℝ) (a : Ac) (n : List ((ℝ × ℝ × ℝ × ℝ) × Nf)) : Prop :=
  ∃ l : List Qn, l.map Prod.fst = n ∧ (∀ q ∈ l, q.2.ok q.1.1 ∧ 0 ≤ q.1.2.W) ∧ a.ok ξ (2 ^ 40) (tΦ l) (tφ l) (tU l)
theorem w0 {nd : List Nt} {nv : List (Nw × Nf)} (hn : List.Forall₂ (fun d q => Nt.ok d q.1 q.2) nd nv) : ∀ q ∈ nv, 0 ≤ q.2.W := by
  induction hn with
  | nil => simp
  | cons a _ ih => exact List.forall_mem_cons.2 ⟨a.W0, ih⟩
theorem rowR_ok (hξ : ∀ i, |ξ i| ≤ 1) {step : Nt → Ac → (Ac → Bool) → Bool} {C : Nw → ℝ × ℝ × ℝ × ℝ} (hs : StepOk ξ step C) {nd : List Nt} {nv : List (Nw × Nf)} (hn : List.Forall₂ (fun d q => Nt.ok d q.1 q.2) nd nv)
    {c : Ac → Bool} (hc : rowS step nd c = true) : ∃ a : Ac, c a = true ∧ Res ξ a (nv.map fun q => (C q.1, q.2)) := by
  obtain ⟨a, l, e, h, k, r⟩ := rowS_ok hξ hs hn hc
  refine ⟨a, e, l.map fun q => ((C q.1.1, q.1.2), q.2), by rw [← h]; simp [Function.comp_def], ?_, r.cg (fun i k => ?_) (fun k => ?_) ?_⟩
  · intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    refine ⟨k p hp, w0 hn p.1 ?_⟩; rw [← h]; exact List.mem_map_of_mem hp
  · simp [sΦ, tΦ, Function.comp_def]
  · simp [sφ, tφ, Function.comp_def]
  · simp [sU, tU, Function.comp_def]

theorem trR4_ok (hξ : ∀ i, |ξ i| ≤ 1) (i : Fin 3) {cc rd r : ℤ} {ka iT jc : Mo} {R : Tr} {T Y t0 g l r' : ℝ} (hk : M ξ 4 ka (1 - 1 / T)) (hi : M ξ 4 iT (1 / T)) (hj : M ξ 4 jc (jcR Y T)) (hR : R.ok4 ξ Y T t0 g)
    (h : |2 ^ 40 * l - (cc + rd * ξ i)| ≤ 1) (l0 : |l| ≤ 4) (hr : |2 ^ 40 * r' - r| ≤ 1) (h0 : 0 ≤ r') (h1 : r' ≤ 1) {nd : List Nt} {nv : List (Nw × Nf)} (hn : List.Forall₂ (fun d q => Nt.ok d q.1 q.2) nd nv) {c : Ac → Bool} (hc : trR4 i cc rd ka iT jc R r nd c = true) :
    ∃ s, c s = true ∧ Res ξ s (nv.map fun q => (trCv Y T t0 g r' (l * (2 * r' - 1) / 4) q.1, q.2)) := by
  simp only [trR4, fM_eq, fZ_eq] at hc
  have hρ : |(2 : ℝ) ^ 40 * (2 * r' - 1) - ((2 * r - 2 ^ 40 : ℤ) : ℝ)| ≤ 4 := by push_cast; rw [abs_le] at *; constructor <;> linarith [hr.1, hr.2]
  have hrr : |(2 : ℝ) ^ 40 * (r' * (1 - r')) - ((r * (2 ^ 40 - r) / 2 ^ 40 : ℤ) : ℝ)| ≤ 4 := by
    have a := fl (r * (2 ^ 40 - r)) (d := 2 ^ 40) (by positivity)
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at a
    generalize r * (2 ^ 40 - r) / 2 ^ 40 = A at a ⊢
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at a
    have c1 : |(2 ^ 40 * r' - r) * (1 - 2 * r')| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀' hr (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)
    have c2 : |(2 ^ 40 * r' - r) * (2 ^ 40 * r' - r)| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀' hr (abs_nonneg _) hr
    rw [show (2 : ℝ) ^ 40 * (r' * (1 - r')) - A = ((r : ℝ) * (2 ^ 40 - r) / 2 ^ 40 - A) + (2 ^ 40 * r' - r) * (1 - 2 * r') + (2 ^ 40 * r' - r) * (2 ^ 40 * r' - r) / 2 ^ 40 by ring]
    rw [abs_le] at *; constructor <;> linarith [a.1, a.2, c1.1, c1.2, c2.1, c2.2]
  obtain ⟨ch, sh, hc, hch, hsh⟩ := hyp_ok hξ (D := 4) (by norm_num) i (near_mid (hξ i) h hr h0 h1 l0) hc
  generalize l * (2 * r' - 1) / 4 = u at *
  obtain ⟨_, hc, ic, -⟩ := invn4_ok hξ hch hc
  obtain ⟨_, hc, th⟩ := mn_ok hξ hsh ic hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ th th hc
  have q := (p1_ok (ξ := ξ) 4).sub hξ a
  obtain ⟨_, hc, p⟩ := mn_ok hξ hR.mt0 th hc
  obtain ⟨_, hc, c0⟩ := mn_ok hξ hR.mta q hc
  obtain ⟨_, hc, e⟩ := combs_ok hξ p hk hρ hc
  have f := (cM_ok (ξ := ξ) 4 hρ).sub hξ p
  obtain ⟨_, hc, ee⟩ := mn_ok hξ e e hc
  obtain ⟨_, hc, ff⟩ := mn_ok hξ f f hc
  obtain ⟨_, hc, a1⟩ := mn_ok hξ hR.mtY ee hc
  obtain ⟨_, hc, a2⟩ := mn_ok hξ hR.myk ff hc
  have b22 := (a1.add hR.mcon).sub hξ a2
  obtain ⟨_, hc, ba⟩ := mn_ok hξ (hR.mytm.neg hξ) e hc
  obtain ⟨_, hc, bb⟩ := mn_ok hξ (hR.mbb.neg hξ) f hc
  obtain ⟨_, hc, bc⟩ := mn_ok hξ bb hi hc
  obtain ⟨_, hc, c1⟩ := mn_ok hξ c0 hR.mE0 hc
  obtain ⟨_, hc, c2⟩ := mn_ok hξ c0 hR.mE1 hc
  obtain ⟨_, hc, c3⟩ := mn_ok hξ c0 hR.mE2 hc
  obtain ⟨_, hc, W0⟩ := mn_ok hξ hR.mu q hc
  obtain ⟨_, hc, W1⟩ := comb_ok hξ hi hR.mx4 hrr hc
  obtain ⟨_, hc, a3⟩ := mn_ok hξ hR.mhY ee hc
  have C := hR.mhTT.add a3
  obtain ⟨_, hc, j0⟩ := mn_ok hξ c0 hj hc
  obtain ⟨_, hc, j1⟩ := mn_ok hξ hk hj hc
  exact rowR_ok hξ (trStep_ok hξ (W := rW Y T t0 r' u) (Y := rYl Y T t0 g u) (X := rXl Y T t0 r' u) (C := [rC0 t0 g u, 1 - 1 / T]) (J := [rC0 t0 g u * jcR Y T, (1 - 1 / T) * jcR Y T]) (b := rB Y T t0 r' u)
    (.cons W0 (.cons W1 (.cons C .nil))) (.cons c1 (.cons c2 (.cons c3 (.cons hR.mK0 (.cons hR.mK1 (.cons hR.mK2 .nil)))))) (.cons ba (.cons bb (.cons bc .nil))) (.cons c0 (.cons hk .nil)) (.cons j0 (.cons j1 .nil)) b22) hn hc

/-! ## The triangle -/

noncomputable def tYl (T δ x0 x1 x2 : ℝ) : List ℝ :=
  let g0 := gR δ x0 x1 x2; let g2 := gR δ x2 x0 x1; let κ := 2 * δ * k2R T
  [2 * δ * x0, 2 * δ * x2, 2 * δ * x1, κ * g0 * g0, κ * g0 * g2, κ * g2 * g2]
noncomputable def tXl (T δ x0 x1 x2 : ℝ) : List ℝ :=
  let g0 := gR δ x0 x1 x2; let g1 := gR δ x1 x2 x0; let g2 := gR δ x2 x0 x1; let s := g0 + g2; let S := g0 + g2 + g1; let κ := 2 * δ * k2R T
  [2 * δ * x0, 2 * δ * x2, 2 * δ * x1, κ * g0 * s, κ * g2 * s, κ * g0 * S, κ * g2 * S]
noncomputable def tZl (T δ x0 x1 x2 : ℝ) : List ℝ :=
  let g0 := gR δ x0 x1 x2; let g1 := gR δ x1 x2 x0; let g2 := gR δ x2 x0 x1; let s := g0 + g2; let S := g0 + g2 + g1; let κ := 2 * δ * k2R T
  [2 * δ * x1, κ * s * s, κ * s * S, κ * S * S]
noncomputable def tKj (T δ x0 x1 x2 : ℝ) : ℝ := k2R T * (gR δ x0 x1 x2 + gR δ x2 x0 x1 + gR δ x1 x2 x0)
/-- `(C₁₁, C₁₂, C₂₂, J)` at a node of the triangle -/
noncomputable def tgCv (T δ x0 x1 x2 : ℝ) (p : Nw) : ℝ × ℝ × ℝ × ℝ := tg4C (tW T x0 x1 x2) (tYl T δ x0 x1 x2) (tXl T δ x0 x1 x2) (tZl T δ x0 x1 x2) (tKj T δ x0 x1 x2) p
theorem fL5_ok (hξ : ∀ i, |ξ i| ≤ 1) {p f} (h : List.Forall₂ (M ξ 5) p f) {c : List Mo → Bool} (hc : fL5 p c = true) : ∃ q, c q = true ∧ M4 ξ q f := by
  induction h generalizing c with
  | nil => exact ⟨[], hc, .nil⟩
  | cons a _ ih => simp only [fL5, fT5, fM_eq] at hc; obtain ⟨q, hc, m⟩ := ih hc; exact ⟨_, hc, .cons (a.tr4 hξ) m⟩
theorem tgPre4_ok (hξ : ∀ i, |ξ i| ≤ 1) {L : Bl} {T δ Y0 Y1 Y2 : ℝ} {iD y0 y1 y2 : Mo} (hL : L.ok ξ T) (hD : M ξ 5 iD δ) (h0 : M ξ 5 y0 Y0) (h1 : M ξ 5 y1 Y1) (h2 : M ξ 5 y2 Y2) {c : List Mo → List Mo → List Mo → List Mo → Mo → Bool}
    (hc : tgPre4 L iD y0 y1 y2 c = true) : ∃ W Y X Z k, c W Y X Z k = true ∧ M4 ξ W (tW T (4 * Y0) (4 * Y1) (4 * Y2)) ∧ M4 ξ Y (tYl T δ (4 * Y0) (4 * Y1) (4 * Y2)) ∧ M4 ξ X (tXl T δ (4 * Y0) (4 * Y1) (4 * Y2)) ∧
      M4 ξ Z (tZl T δ (4 * Y0) (4 * Y1) (4 * Y2)) ∧ M ξ 4 k (tKj T δ (4 * Y0) (4 * Y1) (4 * Y2)) := by
  simp only [tgPre4, fT5, fM_eq] at hc
  have x0 := h0.sm1 hξ 4; have x1 := h1.sm1 hξ 4; have x2 := h2.sm1 hξ 4
  obtain ⟨_, hc, hd⟩ := half_ok hξ hD hc
  have td := hD.sm1 hξ 2
  obtain ⟨_, hc, a⟩ := mn_ok hξ x0 ((x1.add x2).sub hξ x0) hc
  obtain ⟨_, hc, g0⟩ := mn_ok hξ a hd hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ x1 ((x2.add x0).sub hξ x1) hc
  obtain ⟨_, hc, g1⟩ := mn_ok hξ a hd hc
  obtain ⟨_, hc, a⟩ := mn_ok hξ x2 ((x0.add x1).sub hξ x2) hc
  obtain ⟨_, hc, g2⟩ := mn_ok hξ a hd hc
  obtain ⟨_, hc, ik⟩ := mn_ok hξ td hL.mk2 hc
  have g02 := g0.add g2
  have g3 := g02.add g1
  obtain ⟨_, hc, X0⟩ := mn_ok hξ td x0 hc
  obtain ⟨_, hc, X2⟩ := mn_ok hξ td x2 hc
  obtain ⟨_, hc, X1⟩ := mn_ok hξ td x1 hc
  obtain ⟨_, hc, u0⟩ := mn_ok hξ ik g0 hc
  obtain ⟨_, hc, u2⟩ := mn_ok hξ ik g2 hc
  obtain ⟨_, hc, u02⟩ := mn_ok hξ ik g02 hc
  obtain ⟨_, hc, u3⟩ := mn_ok hξ ik g3 hc
  obtain ⟨_, hc, A00⟩ := mn_ok hξ u0 g0 hc
  obtain ⟨_, hc, A02⟩ := mn_ok hξ u0 g2 hc
  obtain ⟨_, hc, A22⟩ := mn_ok hξ u2 g2 hc
  obtain ⟨_, hc, H0⟩ := mn_ok hξ u0 g02 hc
  obtain ⟨_, hc, H2⟩ := mn_ok hξ u2 g02 hc
  obtain ⟨_, hc, I0⟩ := mn_ok hξ u0 g3 hc
  obtain ⟨_, hc, I2⟩ := mn_ok hξ u2 g3 hc
  obtain ⟨_, hc, J0⟩ := mn_ok hξ u02 g02 hc
  obtain ⟨_, hc, J1⟩ := mn_ok hξ u02 g3 hc
  obtain ⟨_, hc, J2⟩ := mn_ok hξ u3 g3 hc
  obtain ⟨_, hc, k0⟩ := mn_ok hξ hL.mk2 x0 hc
  obtain ⟨_, hc, k2⟩ := mn_ok hξ hL.mk2 x2 hc
  obtain ⟨_, hc, k1⟩ := mn_ok hξ hL.mk2 x1 hc
  obtain ⟨_, hc, kj⟩ := mn_ok hξ hL.mk2 g3 hc
  obtain ⟨W, hc, w⟩ := fL5_ok hξ (.cons hL.miT (.cons k0 (.cons k2 (.cons k1 .nil)))) hc
  obtain ⟨Y, hc, y⟩ := fL5_ok hξ (.cons X0 (.cons X2 (.cons X1 (.cons A00 (.cons A02 (.cons A22 .nil)))))) hc
  obtain ⟨X, hc, x⟩ := fL5_ok hξ (.cons X0 (.cons X2 (.cons X1 (.cons H0 (.cons H2 (.cons I0 (.cons I2 .nil))))))) hc
  obtain ⟨Z, hc, z⟩ := fL5_ok hξ (.cons X1 (.cons J0 (.cons J1 (.cons J2 .nil)))) hc
  exact ⟨W, Y, X, Z, _, hc, w, y, x, z, kj.tr4 hξ⟩

/-! ## Literals -/

theorem eqLL_ok : ∀ {a b : List (List Mo)}, eqLL a b = true → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    rw [eqLL] at h
    cases e : eqMs x y with
    | true => rw [e, Bool.cond_true] at h; rw [eqMs_ok e, eqLL_ok h]
    | false => rw [e, Bool.cond_false] at h; exact absurd h (by simp)
  | [], _ :: _, h => by simp [eqLL] at h
  | _ :: _, [], h => by simp [eqLL] at h
theorem eqAc_ok {a b : Ac} (h : eqAc a b = true) : a = b := by
  obtain ⟨P, Q, m, U⟩ := a; obtain ⟨P', Q', m', U'⟩ := b
  simp only [eqAc, Bool.cond_eq_ite, Bool.if_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [eqLL_ok h1, eqLL_ok h2, eqMs_ok h3, Nat.eq_of_beq_eq_true h4]

/-! ## Sums of rows -/

def adL : List Mo → List Mo → List Mo | p :: a, q :: b => p.add q :: adL a b | _, _ => []
def adLL : List (List Mo) → List (List Mo) → List (List Mo) | p :: a, q :: b => adL p q :: adLL a b | _, _ => []
def Ac.ad (a b : Ac) : Ac := ⟨adLL a.P b.P, adLL a.Q b.Q, adL a.h b.h, a.U + b.U⟩
def sumAc : List Ac → Ac | [] => ac0 | a :: l => a.ad (sumAc l)
theorem adL_ok {σ : ℝ} {φ ψ : ℕ → ℝ} {a b : List Mo} {js : List ℕ} (h : List.Forall₂ (fun o k => S2 ξ σ o (φ k)) a js) (h' : List.Forall₂ (fun o k => S2 ξ σ o (ψ k)) b js) : List.Forall₂ (fun o k => S2 ξ σ o (φ k + ψ k)) (adL a b) js := by
  induction h generalizing b with
  | nil => cases h'; exact .nil
  | cons u _ ih => cases h' with | cons v vs => exact .cons (u.add v) (ih vs)
theorem adLL_ok {σ : ℝ} {Φ Ψ : ℕ → ℕ → ℝ} {K : ℕ → List ℕ} {a b : List (List Mo)} {is : List ℕ} (h : Blk ξ σ K is a Φ) (h' : Blk ξ σ K is b Ψ) : Blk ξ σ K is (adLL a b) (fun i k => Φ i k + Ψ i k) := by
  unfold Blk at *
  induction h generalizing b with
  | nil => cases h'; exact .nil
  | cons u _ ih => cases h' with | cons v vs => exact .cons (adL_ok u v) (ih vs)
theorem Res.ad {a b : Ac} {n n'} (h : Res ξ a n) (h' : Res ξ b n') : Res ξ (a.ad b) (n ++ n') := by
  obtain ⟨l, e, k, r⟩ := h; obtain ⟨l', e', k', r'⟩ := h'
  refine ⟨l ++ l', by rw [List.map_append, e, e'], fun q hq => (List.mem_append.1 hq).elim (k q) (k' q), Ac.ok.cg ⟨adLL_ok r.P r'.P, adLL_ok r.Q r'.Q, adL_ok r.h r'.h, (add_le_add r.U r'.U).trans (le_of_eq ?_)⟩ (fun i k => ?_) (fun k => ?_) ?_⟩
  · simp only [Ac.ad]; push_cast; ring
  · simp [tΦ]
  · simp [tφ]
  · simp [tU]
theorem Res.nil : Res ξ ac0 [] := by
  have z : S2 ξ (2 ^ 40) z3 0 := z3_ok _
  refine ⟨[], rfl, by simp, ⟨?_, ?_, ?_, by simp [ac0, tU]⟩⟩
  · simp only [tΦ, List.map_nil, List.sum_nil, Blk, ac0, ev5, Kev, List.range, List.range.loop, List.forall₂_cons, List.forall₂_nil_left_iff, z, and_self, and_true]
  · simp only [tΦ, List.map_nil, List.sum_nil, Blk, ac0, od3, Kod, List.range', List.forall₂_cons, List.forall₂_nil_left_iff, z, and_self, and_true]
  · simp only [tφ, List.map_nil, List.sum_nil, ac0, ev5, List.forall₂_cons, List.forall₂_nil_left_iff, z, and_self, and_true]
theorem sumAc_ok {S : List Ac} {n : List (List ((ℝ × ℝ × ℝ × ℝ) × Nf))} (h : List.Forall₂ (Res ξ) S n) : Res ξ (sumAc S) n.flatten := by
  induction h with
  | nil => exact Res.nil
  | cons a _ ih => exact a.ad ih

/-! ## The four pieces -/

/-- a table of trapezoid rows and its real nodes -/
def TabT (tT : List (ℤ × List Nt)) (tR : List (ℝ × List (Nw × Nf))) : Prop := List.Forall₂ (fun a b => |(2 : ℝ) ^ 40 * b.1 - (a.1 : ℝ)| ≤ 1 ∧ 0 ≤ b.1 ∧ b.1 ≤ 1 ∧ List.Forall₂ (fun d q => Nt.ok d q.1 q.2) a.2 b.2) tT tR
def TabG (gT : List (List Nt)) (gR : List (List (Nw × Nf))) : Prop := List.Forall₂ (List.Forall₂ (fun d q => Nt.ok d q.1 q.2)) gT gR
/-- values at the nodes of one trapezoid; `l` = half-length -/
noncomputable def trN (T l : ℝ) (tR : List (ℝ × List (Nw × Nf))) : List (List ((ℝ × ℝ × ℝ × ℝ) × Nf)) :=
  tR.map fun b => b.2.map fun q => (trCv (ch4 l) T (th4 l) (l / 4) b.1 (l * (2 * b.1 - 1) / 4) q.1, q.2)
noncomputable def tgN (T δ x0 x1 x2 : ℝ) (gR : List (List (Nw × Nf))) : List (List ((ℝ × ℝ × ℝ × ℝ) × Nf)) := gR.map fun b => b.map fun q => (tgCv T δ x0 x1 x2 q.1, q.2)
structure TrC4 (i : Fin 3) (cc rd : ℤ) (L : Bl) (y t : Mo) (tT : List (ℤ × List Nt)) (S : List Ac) : Prop where
  R : ∃ (R : Tr) (j : Mo), trPre4 L y t (linM 5 i cc rd) (fun R' j' => eqMs (j' :: R'.l) (j :: R.l)) = true ∧ List.Forall₂ (fun a s => trR4 i cc rd (L.ka.tr 5) (L.iT.tr 5) j R a.1 a.2 (fun p => eqAc p s) = true) tT S
theorem TrC4.ok (hξ : ∀ i, |ξ i| ≤ 1) {i : Fin 3} {cc rd : ℤ} {L : Bl} {y t : Mo} {tT : List (ℤ × List Nt)} {S : List Ac} (h : TrC4 i cc rd L y t tT S) {T l : ℝ} (hL : L.ok ξ T) (hy : M ξ 5 y (ch4 l)) (ht : M ξ 5 t (th4 l))
    (hl : Ne cc rd (ξ i) l) (l0 : |l| ≤ 4) {tR} (hT : TabT tT tR) : List.Forall₂ (Res ξ) S (trN T l tR) := by
  obtain ⟨R, j, h1, h2⟩ := h
  obtain ⟨R', j', e, hj, r, -⟩ := trPre4_ok hξ hL hy ht (linM_ok (by norm_num) i (quarter (hξ i) hl)) h1
  have e2 := eqMs_ok e
  rw [List.cons.injEq] at e2
  obtain ⟨e3, e4⟩ := e2
  obtain rfl := e3
  obtain rfl := Tr.inj e4
  clear h1 e e4
  induction h2 generalizing tR with
  | nil => cases hT; exact .nil
  | @cons a s tT S u _ ih =>
    cases hT with
    | cons v vs =>
      obtain ⟨p, e, m⟩ := trR4_ok hξ i (hL.mka.tr4 hξ) (hL.miT.tr4 hξ) hj r hl l0 v.1 v.2.1 v.2.2.1 v.2.2.2 u
      obtain rfl := eqAc_ok e
      exact .cons m (ih vs)
structure TgC4 (L : Bl) (iD y0 y1 y2 : Mo) (gT : List (List Nt)) (S : List Ac) : Prop where
  W : ∃ (W Y X Z : List Mo) (k : Mo), tgPre4 L iD y0 y1 y2 (fun W' Y' X' Z' k' => eqLL [W', Y', X', Z', [k']] [W, Y, X, Z, [k]]) = true ∧ List.Forall₂ (fun a s => rowS (tgStep W Y X Z k) a (fun p => eqAc p s) = true) gT S
theorem TgC4.ok (hξ : ∀ i, |ξ i| ≤ 1) {L : Bl} {iD y0 y1 y2 : Mo} {gT : List (List Nt)} {S : List Ac} (h : TgC4 L iD y0 y1 y2 gT S) {T δ Y0 Y1 Y2 : ℝ} (hL : L.ok ξ T) (hD : M ξ 5 iD δ) (h0 : M ξ 5 y0 Y0) (h1 : M ξ 5 y1 Y1) (h2 : M ξ 5 y2 Y2)
    {gR} (hT : TabG gT gR) : List.Forall₂ (Res ξ) S (tgN T δ (4 * Y0) (4 * Y1) (4 * Y2) gR) := by
  obtain ⟨W, Y, X, Z, k, e0, r⟩ := h
  obtain ⟨W', Y', X', Z', k', e, w, y, x, z, kj⟩ := tgPre4_ok hξ hL hD h0 h1 h2 e0
  have e := eqLL_ok e
  simp only [List.cons.injEq, and_true] at e; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  clear e0
  unfold TabG at hT
  induction r generalizing gR with
  | nil => cases hT; exact .nil
  | @cons a s tT S u _ ih =>
    cases hT with
    | cons v vs =>
      obtain ⟨p, e, m⟩ := rowR_ok hξ (tgStep_ok hξ w y x z kj) v u
      obtain rfl := eqAc_ok e
      exact .cons m (ih vs)
/-- all nodes of one length: three trapezoids and the triangle -/
noncomputable def allN (l : Fin 3 → ℝ) (tR : Fin 3 → List (ℝ × List (Nw × Nf))) (gR : List (List (Nw × Nf))) : List ((ℝ × ℝ × ℝ × ℝ) × Nf) :=
  let Y := fun i => ch4 (l i); let T := tY (Y 0) (Y 1) (Y 2)
  (trN T (l 0) (tR 0) ++ (trN T (l 1) (tR 1) ++ (trN T (l 2) (tR 2) ++ tgN T (1 / √(dY (Y 0) (Y 1) (Y 2))) (4 * Y 0) (4 * Y 1) (4 * Y 2) gR))).flatten
theorem f2app {α β : Type*} {R : α → β → Prop} {a a' : List α} {b b' : List β} (h : List.Forall₂ R a b) (h' : List.Forall₂ R a' b') : List.Forall₂ R (a ++ a') (b ++ b') := by
  induction h with
  | nil => exact h'
  | cons u _ ih => exact .cons u ih
/-- **The sums of one block.** All premises except the two table premises are kernel computations. -/
theorem trial_sums (hξ : ∀ i, |ξ i| ≤ 1) {c : Fin 3 → ℤ} {rd : ℤ} {l : Fin 3 → ℝ} (hl : ∀ i, Ne (c i) rd (ξ i) (l i)) (l0 : ∀ i, |l i| ≤ 4) {L : Bl} {iD y0 y1 y2 t0 t1 t2 : Mo} {tT0 tT1 tT2 gT} {S0 S1 S2 Sg : List Ac} {tR gR} (hT0 : TabT tT0 (tR 0)) (hT1 : TabT tT1 (tR 1)) (hT2 : TabT tT2 (tR 2)) (hG : TabG gT gR)
    (h1 : pre 5 (c 0) (c 1) (c 2) rd (fun L' iD' y' t' => bif eqMs L'.l L.l then eqMs [iD', y'.1, y'.2.1, y'.2.2, t'.1, t'.2.1, t'.2.2] [iD, y0, y1, y2, t0, t1, t2] else false) = true)
    (a0 : TrC4 0 (c 0) rd L y0 t0 tT0 S0) (a1 : TrC4 1 (c 1) rd L y1 t1 tT1 S1) (a2 : TrC4 2 (c 2) rd L y2 t2 tT2 S2) (ag : TgC4 L iD y0 y1 y2 gT Sg) :
    Res ξ (sumAc (S0 ++ (S1 ++ (S2 ++ Sg)))) (allN l tR gR) := by
  obtain ⟨L', iD', y', t', e, hL, hD, ⟨Y0, Y1, Y2⟩, ⟨T0, T1, T2⟩, -⟩ := pre_ok hξ (hl 0) (hl 1) (hl 2) h1
  cases e1 : eqMs L'.l L.l with
  | false => rw [e1, Bool.cond_false] at e; exact absurd e (by simp)
  | true =>
    rw [e1, Bool.cond_true] at e; obtain rfl := Bl.inj (eqMs_ok e1); have e := eqMs_ok e
    simp only [List.cons.injEq, and_true] at e; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    exact sumAc_ok (f2app (a0.ok hξ hL Y0 T0 (hl 0) (l0 0) hT0) (f2app (a1.ok hξ hL Y1 T1 (hl 1) (l0 1) hT1) (f2app (a2.ok hξ hL Y2 T2 (hl 2) (l0 2) hT2) (ag.ok hξ hL hD Y0 Y1 Y2 hG))))

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.trial_sums
