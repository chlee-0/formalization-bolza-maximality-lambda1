/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartEdgePrimitive

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartTriangleSquare
open Topology Set MeasureTheory
open scoped UpperHalfPlane ENNReal Matrix
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartCellRadial ThinPartFanTriangles ThinPartFanMeasure

/-- Actual parameter square and the measurable part with the collapsed edge removed. -/
def square : Set Plane := Icc (0,0) (1,1)
def puncturedSquare : Set Plane := Ioc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

/-- Literal coordinate square map to the actual endpoint triangle. -/
def chart (x p q : ℍ) (t : Plane) : Plane :=
  (1-t.1) • coordinates x+t.1 • ((1-t.2) • coordinates p+t.2 • coordinates q)

def determinant (x p q : ℍ) : ℝ :=
  ((coordinates p).1-(coordinates x).1)*((coordinates q).2-(coordinates x).2)-
    ((coordinates p).2-(coordinates x).2)*((coordinates q).1-(coordinates x).1)

theorem chart_displacement (x p q : ℍ) (t : Plane) :
    chart x p q t=coordinates x+t.1 •
      ((1-t.2) • (coordinates p-coordinates x)+t.2 • (coordinates q-coordinates x)) := by
  apply Prod.ext <;> dsimp [chart] <;> ring

theorem square_compact : IsCompact square := by
  exact isCompact_Icc

theorem punctured_subset_square : puncturedSquare ⊆ square := by
  rintro t ⟨hr,hs⟩
  exact ⟨⟨hr.1.le,hs.1⟩,⟨hr.2,hs.2⟩⟩

theorem chart_continuous (x p q : ℍ) : Continuous (chart x p q) :=
  ((continuous_const.sub continuous_fst).smul continuous_const).add
    (continuous_fst.smul (((continuous_const.sub continuous_snd).smul continuous_const).add
      (continuous_snd.smul continuous_const)))

/-- Actual positivity follows from nested interpolation of actual upper-half-plane points. -/
theorem chart_domain (x p q : ℍ) (t : Plane) (ht : t∈square) :
    (chart x p q t).1^2<(chart x p q t).2 := by
  have hh := coordinates_domain (interpolate x
    (interpolate p q t.2 ht.1.2 ht.2.2) t.1 ht.1.1 ht.2.1)
  simpa only [coordinates_interpolate,chart] using hh

def point (x p q : ℍ) (t : square) : ℍ := fromCoordinates (chart x p q t) (chart_domain x p q t t.property)

theorem point_coordinates (x p q : ℍ) (t : square) : coordinates (point x p q t)=chart x p q t :=
  coordinates_from _ _

theorem point_continuous (x p q : ℍ) : Continuous (point x p q) := by
  exact coordinateHomeomorph.symm.continuous.comp
    (((chart_continuous x p q).comp continuous_subtypeVal).subtype_mk
      (fun t => chart_domain x p q t t.property))

theorem point_range (x p q : ℍ) : range (point x p q)=triangle x p q := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    apply (triangle_nested x p q _).mp
    refine ⟨interpolate p q t.1.2 t.property.1.2 t.property.2.2,
      ⟨t.1.2,t.property.1.2,t.property.2.2,coordinates_interpolate _ _ _ _ _⟩,
      t.1.1,t.property.1.1,t.property.2.1,?_⟩
    rw [point_coordinates,coordinates_interpolate]
    rfl
  · intro hz
    obtain ⟨w,hw,r,hr,hr',hz⟩ := (triangle_nested x p q z).mpr hz
    obtain ⟨s,hs,hs',hw⟩ := hw
    refine ⟨⟨(r,s),⟨⟨hr,hs⟩,⟨hr',hs'⟩⟩⟩,coordinates_injective ?_⟩
    rw [point_coordinates]
    dsimp only [chart]
    rw [← hw]
    exact hz.symm

/-- Every actual barycentric triangle is compact, independently of a compact quotient. -/
theorem triangle_compact (x p q : ℍ) : IsCompact (triangle x p q) := by
  letI : CompactSpace square := isCompact_iff_compactSpace.mp square_compact
  rw [← point_range x p q]
  exact isCompact_range (point_continuous x p q)

/-- The square map written in the actual real and imaginary coordinates. -/
def realMap (x p q : ℍ) (t : Plane) : Plane :=
  ((chart x p q t).1,Real.sqrt ((chart x p q t).2-(chart x p q t).1^2))

theorem realMap_continuous (x p q : ℍ) : Continuous (realMap x p q) :=
  (chart_continuous x p q).fst.prodMk (Real.continuous_sqrt.comp
    ((chart_continuous x p q).snd.sub ((chart_continuous x p q).fst.pow 2)))

theorem realMap_height (x p q : ℍ) (t : Plane) (ht : t∈square) : 0<(realMap x p q t).2 :=
  Real.sqrt_pos.mpr (sub_pos.mpr (chart_domain x p q t ht))

theorem realMap_coordinates (x p q : ℍ) (t : Plane) (ht : t∈square) :
    ((realMap x p q t).1,(realMap x p q t).1^2+(realMap x p q t).2^2)=chart x p q t := by
  apply Prod.ext
  · rfl
  · dsimp only [realMap]
    rw [Real.sq_sqrt (sub_pos.mpr (chart_domain x p q t ht)).le]
    ring

/-- The only possible loss of injectivity is the collapsed edge, excluded by r>0. -/
theorem chart_injOn (x p q : ℍ) (hd : determinant x p q≠0) : InjOn (chart x p q) puncturedSquare := by
  rintro t ht u hu he
  let U := coordinates p-coordinates x
  let V := coordinates q-coordinates x
  let A := t.1*(1-t.2)-u.1*(1-u.2)
  let B := t.1*t.2-u.1*u.2
  rw [chart_displacement,chart_displacement] at he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change (coordinates x).1+t.1*((1-t.2)*U.1+t.2*V.1)=
    (coordinates x).1+u.1*((1-u.2)*U.1+u.2*V.1) at h1
  change (coordinates x).2+t.1*((1-t.2)*U.2+t.2*V.2)=
    (coordinates x).2+u.1*((1-u.2)*U.2+u.2*V.2) at h2
  have hA1 : A*U.1+B*V.1=0 := by dsimp [A,B]; linear_combination h1
  have hA2 : A*U.2+B*V.2=0 := by dsimp [A,B]; linear_combination h2
  have hd' : U.1*V.2-U.2*V.1≠0 := hd
  have hAz : A*(U.1*V.2-U.2*V.1)=0 := by linear_combination V.2*hA1-V.1*hA2
  have hBz : B*(U.1*V.2-U.2*V.1)=0 := by linear_combination U.1*hA2-U.2*hA1
  have hA := (mul_eq_zero.mp hAz).resolve_right hd'
  have hB := (mul_eq_zero.mp hBz).resolve_right hd'
  have hr : t.1=u.1 := by dsimp [A,B] at hA hB; nlinarith
  have hs : t.2=u.2 := by
    have hh : t.1*(t.2-u.2)=0 := by dsimp [B] at hB; rw [← hr] at hB; nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ne_of_gt ht.1.1))
  exact Prod.ext hr hs

theorem realMap_injOn (x p q : ℍ) (hd : determinant x p q≠0) : InjOn (realMap x p q) puncturedSquare := by
  intro t ht u hu he
  apply chart_injOn x p q hd ht hu
  have hh := congrArg (fun z : Plane => (z.1,z.1^2+z.2^2)) he
  rwa [realMap_coordinates x p q t (punctured_subset_square ht),
    realMap_coordinates x p q u (punctured_subset_square hu)] at hh

theorem chart_edges (x p q : ℍ) (r s : ℝ) :
    chart x p q (0,s)=coordinates x ∧
      chart x p q (1,s)=(1-s) • coordinates p+s • coordinates q ∧
      chart x p q (r,0)=(1-r) • coordinates x+r • coordinates p ∧
      chart x p q (r,1)=(1-r) • coordinates x+r • coordinates q := by
  simp [chart]

def chartMatrix (x p q : ℍ) (t : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1-t.2)*((coordinates p).1-(coordinates x).1)+t.2*((coordinates q).1-(coordinates x).1),
      t.1*((coordinates q).1-(coordinates p).1);
     (1-t.2)*((coordinates p).2-(coordinates x).2)+t.2*((coordinates q).2-(coordinates x).2),
      t.1*((coordinates q).2-(coordinates p).2)]

def chartDifferential (x p q : ℍ) (t : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (chartMatrix x p q t)).toContinuousLinearMap

theorem chartDifferential_apply (x p q : ℍ) (t v : Plane) :
    chartDifferential x p q t v=
      ((chartMatrix x p q t) 0 0*v.1+(chartMatrix x p q t) 0 1*v.2,
       (chartMatrix x p q t) 1 0*v.1+(chartMatrix x p q t) 1 1*v.2) := by
  exact Matrix.toLin_finTwoProd_apply _ _ _ _ v

/-- This is the actual global Frechet derivative of the polynomial square map. -/
theorem chart_hasFDerivAt (x p q : ℍ) (t : Plane) :
    HasFDerivAt (chart x p q) (chartDifferential x p q t) t := by
  have hr := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := t)
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := t)
  have h1 := (hr.mul ((((hasFDerivAt_const (1:ℝ) t).sub hs).mul_const
    ((coordinates p).1-(coordinates x).1)).add (hs.mul_const ((coordinates q).1-(coordinates x).1)))).const_add (coordinates x).1
  have h2 := (hr.mul ((((hasFDerivAt_const (1:ℝ) t).sub hs).mul_const
    ((coordinates p).2-(coordinates x).2)).add (hs.mul_const ((coordinates q).2-(coordinates x).2)))).const_add (coordinates x).2
  convert h1.prodMk h2 using 1
  · funext u
    rw [chart_displacement]
    rfl
  · apply ContinuousLinearMap.ext
    intro v
    rw [chartDifferential_apply]
    apply Prod.ext <;>
      simp [chartMatrix,IsAddApply.add_apply,IsSMulApply.smul_apply,smul_eq_mul] <;> ring

theorem chart_determinant (x p q : ℍ) (t : Plane) :
    LinearMap.det (chartDifferential x p q t).toLinearMap=t.1*determinant x p q := by
  change LinearMap.det (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (chartMatrix x p q t))=_
  rw [LinearMap.det_toLin]
  simp only [chartMatrix,Matrix.det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  dsimp [determinant]
  ring

/-- The original-coordinate derivative includes the actual positive-height square root. -/
def realMatrix (x p q : ℍ) (t : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  let J := chartMatrix x p q t
  let y := (realMap x p q t).2
  !![J 0 0,J 0 1;
     (J 1 0-2*(chart x p q t).1*J 0 0)/(2*y),
     (J 1 1-2*(chart x p q t).1*J 0 1)/(2*y)]

def realDifferential (x p q : ℍ) (t : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (realMatrix x p q t)).toContinuousLinearMap

theorem realDifferential_apply (x p q : ℍ) (t v : Plane) :
    realDifferential x p q t v=
      ((realMatrix x p q t) 0 0*v.1+(realMatrix x p q t) 0 1*v.2,
       (realMatrix x p q t) 1 0*v.1+(realMatrix x p q t) 1 1*v.2) := by
  exact Matrix.toLin_finTwoProd_apply _ _ _ _ v

/-- Full derivatives at every closed-square point use actual positive height, including boundary points. -/
theorem realMap_hasFDerivAt (x p q : ℍ) (t : Plane) (ht : t∈square) :
    HasFDerivAt (realMap x p q) (realDifferential x p q t) t := by
  have hc := chart_hasFDerivAt x p q t
  have hh := (hc.snd.sub (hc.fst.pow 2)).sqrt (ne_of_gt (sub_pos.mpr (chart_domain x p q t ht)))
  convert hc.fst.prodMk hh using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    rw [realDifferential_apply]
    apply Prod.ext <;>
      simp [realMatrix,realMap,chartDifferential_apply,IsAddApply.add_apply,
        IsSMulApply.smul_apply,smul_eq_mul] <;>
      field_simp [ne_of_gt (realMap_height x p q t ht),
        ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (chart_domain x p q t ht)))] <;> ring

theorem real_determinant (x p q : ℍ) (t : Plane) (ht : t∈square) :
    LinearMap.det (realDifferential x p q t).toLinearMap=
      t.1*determinant x p q/(2*(realMap x p q t).2) := by
  change LinearMap.det (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (realMatrix x p q t))=_
  rw [LinearMap.det_toLin]
  have hJ : (chartMatrix x p q t) 0 0*(chartMatrix x p q t) 1 1-
      (chartMatrix x p q t) 0 1*(chartMatrix x p q t) 1 0=t.1*determinant x p q := by
    simp only [chartMatrix,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
    dsimp [determinant]
    ring
  calc
    (realMatrix x p q t).det=
        ((chartMatrix x p q t) 0 0*(chartMatrix x p q t) 1 1-
          (chartMatrix x p q t) 0 1*(chartMatrix x p q t) 1 0)/(2*(realMap x p q t).2) := by
      simp only [realMatrix,Matrix.det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
      field_simp [ne_of_gt (realMap_height x p q t ht)]
      ring
    _ = _ := by rw [hJ]

/-- The actual Jacobian times original inverse-height-squared density; orientation is retained by absolute value. -/
theorem weighted_determinant (x p q : ℍ) (t : Plane) (ht : t∈square) :
    |LinearMap.det (realDifferential x p q t).toLinearMap| * (1/(realMap x p q t).2^2)=
      |t.1*determinant x p q|/(2*(realMap x p q t).2^3) := by
  rw [real_determinant x p q t ht,abs_div,abs_of_pos (mul_pos (by norm_num) (realMap_height x p q t ht))]
  field_simp [ne_of_gt (realMap_height x p q t ht)]

end Bolza.ThinPartTriangleSquare
