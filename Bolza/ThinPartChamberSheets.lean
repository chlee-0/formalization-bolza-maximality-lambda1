/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartChamberTopology
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartChamberSheets
open Set Topology Complex
open scoped ContDiff
local notation "D" => ThinPartChamberTopology.domain

/-- Five separate logarithms avoid any assumption on the argument of their product. -/
def root (z : ℂ) : ℂ :=
  exp (log z / 2) * exp (log (z-1) / 2) * exp (log (z+1) / 2) *
    exp (log (z-I) / 2) * exp (log (z+I) / 2)

theorem factor_slit (z : ℂ) (hz : z∈D) :
    z∈slitPlane ∧ z-1∈slitPlane ∧ z+1∈slitPlane ∧
      z-I∈slitPlane ∧ z+I∈slitPlane := by
  have hy : 0<z.im := hz.1
  have hx : 0<z.re := lt_trans hy hz.2.1
  simp only [mem_slitPlane_iff,sub_im,add_im,one_im,sub_zero,add_zero,sub_re,
    add_re,I_re,sub_zero,add_zero]
  exact ⟨Or.inr hy.ne',Or.inr hy.ne',Or.inr hy.ne',Or.inl hx,Or.inl hx⟩

theorem exp_half_square (z : ℂ) (hz : z∈slitPlane) :
    exp (log z / 2)^2=z := by
  rw [pow_two,← exp_add]
  have he : log z / 2+log z / 2=log z := by ring
  rw [he,exp_log (slitPlane_ne_zero hz)]

theorem root_nonzero (z : ℂ) : root z≠0 := by
  simp [root,exp_ne_zero]

theorem root_square (z : ℂ) (hz : z∈D) : (root z)^2=z^5-z := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := factor_slit z hz
  simp only [root,mul_pow,exp_half_square _ h0,exp_half_square _ h1,
    exp_half_square _ h2,exp_half_square _ h3,exp_half_square _ h4]
  linear_combination -z*(z^2-1)*(I_sq)

theorem polynomial_nonzero (z : ℂ) (hz : z∈D) : z^5-z≠0 := by
  rw [← root_square z hz]
  exact pow_ne_zero _ (root_nonzero z)

theorem root_analytic (z : ℂ) (hz : z∈D) : ContDiffAt ℂ ω root z := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := factor_slit z hz
  have a0 := (contDiffAt_log (n := ω) h0).div_const (2 : ℂ)
  have a1 := ((contDiffAt_log (n := ω) h1).comp z (contDiffAt_id.sub contDiffAt_const)).div_const (2 : ℂ)
  have a2 := ((contDiffAt_log (n := ω) h2).comp z (contDiffAt_id.add contDiffAt_const)).div_const (2 : ℂ)
  have a3 := ((contDiffAt_log (n := ω) h3).comp z (contDiffAt_id.sub contDiffAt_const)).div_const (2 : ℂ)
  have a4 := ((contDiffAt_log (n := ω) h4).comp z (contDiffAt_id.add contDiffAt_const)).div_const (2 : ℂ)
  exact ((((contDiff_exp.contDiffAt.comp z a0).mul
    (contDiff_exp.contDiffAt.comp z a1)).mul
    (contDiff_exp.contDiffAt.comp z a2)).mul
    (contDiff_exp.contDiffAt.comp z a3)).mul (contDiff_exp.contDiffAt.comp z a4)

/-- The literal affine Bolza equation, with its inherited topology. This definition
does not install a compact-curve atlas or a hyperbolic metric. -/
def Affine : Type := {p : ℂ × ℂ // p.2^2=p.1^5-p.1}
instance affineTopology : TopologicalSpace Affine := inferInstanceAs (TopologicalSpace {p : ℂ × ℂ // p.2^2=p.1^5-p.1})

def value (i : Bool) (z : ℂ) : ℂ := if i then -root z else root z

theorem value_square (i : Bool) (z : ℂ) (hz : z∈D) : (value i z)^2=z^5-z := by
  cases i <;> simp [value,root_square z hz]

theorem value_nonzero (i : Bool) (z : ℂ) : value i z≠0 := by
  cases i <;> simpa [value] using root_nonzero z

theorem value_analytic (i : Bool) (z : ℂ) (hz : z∈D) : ContDiffAt ℂ ω (value i) z := by
  cases i
  · exact root_analytic z hz
  · exact (root_analytic z hz).neg

def source (i : Bool) : Set Affine :=
  {p | p.val.1∈D ∧ p.val.2+value i p.val.1≠0}

theorem sheet_identity (i : Bool) (p : Affine) (hp : p∈source i) :
    p.val.2=value i p.val.1 := by
  have hs := value_square i p.val.1 hp.1
  have he : (p.val.2-value i p.val.1)*(p.val.2+value i p.val.1)=0 := by
    linear_combination p.property-hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp.2)

theorem source_open (i : Bool) : IsOpen (source i) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hx : {q : Affine | q.val.1∈D}∈𝓝 p :=
    (ThinPartChamberTopology.domain_open.preimage
      (continuous_fst.comp continuous_subtypeVal)).mem_nhds hp.1
  have hf : ContinuousAt (fun q : Affine => q.val.1) p :=
    (continuous_fst.comp continuous_subtypeVal).continuousAt
  have hc : ContinuousAt (fun q : Affine => q.val.2+value i q.val.1) p :=
    (continuous_snd.comp continuous_subtypeVal).continuousAt.add
      ((value_analytic i _ hp.1).continuousAt.comp (f := fun q : Affine => q.val.1)
        hf)
  exact Filter.inter_mem hx (hc.eventually (isOpen_compl_singleton.mem_nhds hp.2))

/-- Total inverse-chart extension; only its values on D enter any chart law. -/
def parameter (i : Bool) (z : ℂ) : Affine := by
  classical
  exact if hz : z∈D then ⟨(z,value i z),value_square i z hz⟩ else ⟨(0,0),by norm_num⟩

theorem parameter_val (i : Bool) (z : ℂ) (hz : z∈D) :
    (parameter i z).val=(z,value i z) := by simp [parameter,hz]

theorem parameter_source (i : Bool) (z : ℂ) (hz : z∈D) : parameter i z∈source i := by
  change (parameter i z).val.1∈D ∧ _
  rw [parameter_val i z hz]
  refine ⟨hz,?_⟩
  have he : value i z+value i z=2*value i z := by ring
  rw [he]
  exact mul_ne_zero (by norm_num) (value_nonzero i z)

theorem parameter_analytic (i : Bool) (z : ℂ) (hz : z∈D) :
    ContDiffAt ℂ ω (fun w => (parameter i w).val) z := by
  apply (contDiffAt_id.prodMk (value_analytic i z hz)).congr_of_eventuallyEq
  filter_upwards [ThinPartChamberTopology.domain_open.mem_nhds hz] with w hw
  exact parameter_val i w hw

theorem parameter_continuous (i : Bool) : ContinuousOn (parameter i) D := by
  intro z hz
  exact tendsto_subtype_rng.mpr (parameter_analytic i z hz).continuousAt.continuousWithinAt

/-- Two genuine open graph charts over the entire explicit chamber. -/
def chart (i : Bool) : OpenPartialHomeomorph Affine ℂ where
  toFun p := p.val.1
  invFun := parameter i
  source := source i
  target := D
  map_source' := by intro p hp; exact hp.1
  map_target' := by intro z hz; exact parameter_source i z hz
  left_inv' := by
    intro p hp
    apply Subtype.ext
    rw [parameter_val i _ hp.1]
    exact Prod.ext rfl (sheet_identity i p hp).symm
  right_inv' := by
    intro z hz
    exact congrArg Prod.fst (parameter_val i z hz)
  open_source := source_open i
  open_target := ThinPartChamberTopology.domain_open
  continuousOn_toFun := (continuous_fst.comp continuous_subtypeVal).continuousOn
  continuousOn_invFun := parameter_continuous i

theorem chart_target (i : Bool) : (chart i).target=D := rfl

theorem chart_coordinate (i : Bool) (p : Affine) : chart i p=p.val.1 := rfl

theorem chart_inverse (i : Bool) (z : ℂ) (hz : z∈D) :
    ((chart i).symm z).val=(z,value i z) := parameter_val i z hz

theorem sources_disjoint : Disjoint (chart false).source (chart true).source := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have a := sheet_identity false p hp
  have b := sheet_identity true p hq
  have he : root p.val.1=0 := by
    have hab : root p.val.1= -root p.val.1 := a.symm.trans b
    linear_combination hab/2
  exact root_nonzero _ he

theorem sources_cover (p : Affine) :
    p.val.1∈D ↔ p∈(chart false).source ∨ p∈(chart true).source := by
  constructor
  · intro hp
    by_cases he : p.val.2+root p.val.1=0
    · right
      refine ⟨hp,?_⟩
      change p.val.2+-root p.val.1≠0
      intro hn
      have hr : root p.val.1=0 := by linear_combination (he-hn)/2
      exact root_nonzero _ hr
    · exact Or.inl ⟨hp,he⟩
  · rintro (hp|hp) <;> exact hp.1

theorem sheet_pairwise : Pairwise (fun i j : Bool => Disjoint (chart i).source (chart j).source) := by
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact sources_disjoint
  · exact sources_disjoint.symm
  · exact (hij rfl).elim

theorem fiber_bijective (z : ℂ) (hz : z∈D) :
    Function.Bijective (fun i : Bool =>
      (⟨(chart i).symm z,congrArg Prod.fst (chart_inverse i z hz)⟩ : {p : Affine // p.val.1=z})) := by
  constructor
  · intro i j he
    by_contra hn
    have hval : (chart i).symm z=(chart j).symm z := congrArg Subtype.val he
    exact Set.disjoint_left.mp (sheet_pairwise hn) ((chart i).map_target hz)
      (hval ▸ (chart j).map_target hz)
  · intro p
    have hpt : p.val.val.1∈D := by rw [p.property]; exact hz
    obtain hp|hp := (sources_cover p.val).mp hpt
    · refine ⟨false,Subtype.ext ?_⟩
      change (chart false).symm z=p.val
      exact (congrArg (chart false).symm p.property).symm.trans ((chart false).left_inv hp)
    · refine ⟨true,Subtype.ext ?_⟩
      change (chart true).symm z=p.val
      exact (congrArg (chart true).symm p.property).symm.trans ((chart true).left_inv hp)

theorem fiber_card (z : ℂ) (hz : z∈D) : Nat.card {p : Affine // p.val.1=z}=2 := by
  have he := Nat.card_congr (Equiv.ofBijective _ (fiber_bijective z hz))
  simpa using he.symm

/-- A genuine point of each sheet, lying over the previously checked interior point. -/
theorem interior_sheets : ∀ i : Bool,
    parameter i (⟨1/4,1/8⟩ : ℂ)∈(chart i).source := by
  intro i
  exact parameter_source i _ ThinPartChamberTopology.interior_model

/-- The exact real-plane targets used by the original finite-sheet budget interface. -/
def realSheets (i : Fin 2) : OpenPartialHomeomorph Affine ThinPartFermi.Plane :=
  ThinPartRealModel.chart (chart (i==1))

theorem real_sheet_target (i : Fin 2) :
    (realSheets i).target=ThinPartRealModel.coordinates '' D :=
  ThinPartRealModel.chart_target _

theorem real_sheet_source (i : Fin 2) : (realSheets i).source=(chart (i==1)).source :=
  ThinPartRealModel.chart_source _

theorem real_sheet_coordinate (i : Fin 2) (p : Affine) :
    realSheets i p=ThinPartRealModel.coordinates p.val.1 := rfl

theorem real_sheet_coverage (p : Affine)
    (hp : ThinPartRealModel.coordinates p.val.1∈ThinPartRealModel.coordinates '' D) :
    ∃ i : Fin 2,p∈(realSheets i).source := by
  have hx : p.val.1∈D := by
    obtain ⟨z,hz,he⟩ := hp
    exact ThinPartRealModel.coordinates.injective he ▸ hz
  obtain h0|h1 := (sources_cover p).mp hx
  · exact ⟨0,by simpa [real_sheet_source] using h0⟩
  · exact ⟨1,by simpa [real_sheet_source] using h1⟩

theorem real_sheets_disjoint :
    Pairwise (fun i j : Fin 2 => Disjoint (realSheets i).source (realSheets j).source) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simpa [real_sheet_source] using sources_disjoint
  · simpa [real_sheet_source] using sources_disjoint.symm
  · exact (hij rfl).elim

end Bolza.ThinPartChamberSheets
