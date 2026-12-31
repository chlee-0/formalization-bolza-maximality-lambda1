/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.FormPullback

/-! Composition of `FormPullback.Change` data (for the composite antipodal change).

* `comp g1 g2`: map `g2.map ∘ g1.map`, phase `twist g1.anti (g2.phase ∘ g1.map) · g1.phase`,
  orientation `xor g1.anti g2.anti`; the unit law holds a.e. (measure preservation of g1).
* `covector_comp`, `beltrami_comp`: the covector and Beltrami actions of the composition are
  the iterated actions, exactly.
* `covector_congr_ae`, `law_comp`: a.e. covector laws `d (R u) =ᵐ g.covector (d u)` compose
  along `R1 ∘ R2`.
* `beltrami_smul`, `beltrami_comp_sign`: signed Beltrami laws compose with product signs.

Generic; no surface input. The composite antipodal change gA = negation ∘ reciprocal ∘
reflection is assembled from the accepted generator and reflection changes. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ChangeComp
open Complex MeasureTheory
open scoped ComplexConjugate
open Bolza.FormPullback

variable {X : Type*} [MeasurableSpace X] {vol : Measure X}

theorem twist_mul (b : Bool) (z w : ℂ) : twist b (z * w) = twist b z * twist b w := by
  cases b <;> simp [twist]

theorem twist_twist (b c : Bool) (z : ℂ) : twist b (twist c z) = twist (xor b c) z := by
  cases b <;> cases c <;> simp [twist]

theorem twist_conj (b : Bool) (z : ℂ) : twist b (conj z) = conj (twist b z) := by
  cases b <;> simp [twist]

theorem twist_conj_sq (b : Bool) (z : ℂ) : twist b (conj z ^ 2) = conj (twist b z) ^ 2 := by
  cases b <;> simp [twist]

theorem normSq_twist (b : Bool) (z : ℂ) : normSq (twist b z) = normSq z := by
  cases b <;> simp [twist]

/-- Composition: first `g1`, then `g2` on the image (`map = g2.map ∘ g1.map`). -/
def comp (g1 g2 : Change vol) : Change vol where
  map := g1.map.trans g2.map
  preserving := g2.preserving.comp g1.preserving
  phase := fun x => twist g1.anti (g2.phase (g1.map x)) * g1.phase x
  unit := by
    have h2 : ∀ᵐ x ∂vol, normSq (g2.phase (g1.map x)) = 1 :=
      g1.preserving.quasiMeasurePreserving.ae g2.unit
    filter_upwards [h2, g1.unit] with x hx h1
    rw [map_mul, normSq_twist, hx, h1, one_mul]
  anti := xor g1.anti g2.anti

theorem comp_map (g1 g2 : Change vol) (x : X) : (comp g1 g2).map x = g2.map (g1.map x) := rfl

theorem comp_anti (g1 g2 : Change vol) : (comp g1 g2).anti = xor g1.anti g2.anti := rfl

/-- The covector action of the composition is the iterated action. -/
theorem covector_comp (g1 g2 : Change vol) (a : X → ℂ) :
    (comp g1 g2).covector a = g1.covector (g2.covector a) := by
  funext x
  simp only [Change.covector, comp, MeasurableEquiv.trans_apply]
  rw [twist_mul, twist_twist]
  ring

/-- The Beltrami action of the composition is the iterated action. -/
theorem beltrami_comp (g1 g2 : Change vol) (mu : X → ℂ) :
    (comp g1 g2).beltrami mu = g1.beltrami (g2.beltrami mu) := by
  funext x
  simp only [Change.beltrami, comp, MeasurableEquiv.trans_apply]
  rw [twist_mul, twist_twist, map_mul, mul_pow, twist_conj_sq]
  ring

/-- `covector` respects a.e. equality (the map preserves the measure). -/
theorem covector_congr_ae (g : Change vol) (a b : X → ℂ) (h : a =ᵐ[vol] b) :
    g.covector a =ᵐ[vol] g.covector b := by
  have h' : (fun x => a (g.map x)) =ᵐ[vol] fun x => b (g.map x) :=
    g.preserving.quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [h'] with x hx
  simp only [Change.covector, hx]

/-- a.e. covector laws compose along the composition of the two actions. -/
theorem law_comp {V : Type*} (d : V → X → ℂ) (R1 R2 : V → V) (g1 g2 : Change vol)
    (h1 : ∀ u, d (R1 u) =ᵐ[vol] g1.covector (d u))
    (h2 : ∀ u, d (R2 u) =ᵐ[vol] g2.covector (d u)) (u : V) :
    d (R1 (R2 u)) =ᵐ[vol] (comp g1 g2).covector (d u) := by
  rw [covector_comp]
  exact (h1 (R2 u)).trans (covector_congr_ae g1 _ _ (h2 u))

theorem twist_real (b : Bool) (r : ℝ) : twist b (r : ℂ) = r := by
  cases b <;> simp [twist]

/-- `beltrami` commutes with real scalars. -/
theorem beltrami_smul (g : Change vol) (r : ℝ) (mu : X → ℂ) :
    g.beltrami ((r : ℂ) • mu) = (r : ℂ) • g.beltrami mu := by
  funext x
  simp only [Change.beltrami, Pi.smul_apply, smul_eq_mul, twist_mul, twist_real]
  ring

/-- Signed Beltrami laws compose: signs multiply. -/
theorem beltrami_comp_sign (g1 g2 : Change vol) (mu : X → ℂ) (s1 s2 : ℝ)
    (h1 : g1.beltrami mu = (s1 : ℂ) • mu) (h2 : g2.beltrami mu = (s2 : ℂ) • mu) :
    (comp g1 g2).beltrami mu = ((s2 * s1 : ℝ) : ℂ) • mu := by
  rw [beltrami_comp, h2, beltrami_smul, h1, smul_smul]
  push_cast
  ring_nf

end Bolza.ChangeComp

run_cmd do
  for n in [``Bolza.ChangeComp.twist_mul,
      ``Bolza.ChangeComp.twist_twist,
      ``Bolza.ChangeComp.twist_conj_sq,
      ``Bolza.ChangeComp.normSq_twist,
      ``Bolza.ChangeComp.comp_map,
      ``Bolza.ChangeComp.comp_anti,
      ``Bolza.ChangeComp.covector_comp,
      ``Bolza.ChangeComp.beltrami_comp,
      ``Bolza.ChangeComp.covector_congr_ae,
      ``Bolza.ChangeComp.law_comp,
      ``Bolza.ChangeComp.beltrami_smul,
      ``Bolza.ChangeComp.beltrami_comp_sign] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.ChangeComp.twist_mul
#print axioms Bolza.ChangeComp.twist_twist
#print axioms Bolza.ChangeComp.twist_conj_sq
#print axioms Bolza.ChangeComp.normSq_twist
#print axioms Bolza.ChangeComp.comp_map
#print axioms Bolza.ChangeComp.comp_anti
#print axioms Bolza.ChangeComp.covector_comp
#print axioms Bolza.ChangeComp.beltrami_comp
#print axioms Bolza.ChangeComp.covector_congr_ae
#print axioms Bolza.ChangeComp.law_comp
#print axioms Bolza.ChangeComp.beltrami_smul
#print axioms Bolza.ChangeComp.beltrami_comp_sign
