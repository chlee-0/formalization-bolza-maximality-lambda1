/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Engine
/-! Node majorants of degree two for the trial rows `P`, `H`, `U`: the program that the kernel evaluates.

At a node the engine computes models of degree four for the cofactors `C₁₁, C₁₂, C₂₂` and the density `J`. `cut` keeps the parts of degree at most two and
gives the sum of the rest as an error `e`. Then `C⁺ = Ĉ + diag (e₁₁ + e₁₂, e₂₂ + e₁₂)`, `J⁻ = Ĵ - e_J`. `entsP` adds the node to the entries of `P`, `meanP` to `H`.
No Mathlib import. -/
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

def inv4 (e : Nat) (p : Mo) (c : Mo → Bool) : Bool :=
  fN (2 ^ (e + 40) / (hd p.a).toNat) fun q => bif Nat.beq q 0 then false else fZs [2 ^ 160, -2 ^ 120, 2 ^ 80, -2 ^ 40, 1] fun co => fNs (co.map Int.natAbs) fun ca => ser e co ca 1 q q p c
def isq4 (e : Nat) (p : Mo) (c : Mo → Bool) : Bool :=
  fN (2 ^ (e + 80) / (hd p.a).toNat) fun X => newton X 7 (2 ^ (Nat.log2 X / 2 + 1)) fun q => bif Nat.beq q 0 then false else fN (q * q) fun qq =>
  fZs [128 * 2 ^ 160, -64 * 2 ^ 120, 48 * 2 ^ 80, -40 * 2 ^ 40, 35] fun co => fNs (co.map Int.natAbs) fun ca => ser (e + 40) co ca 32 qq q p c
def invn4 (p : Mo) (c : Mo → Bool) : Bool := inv4 40 p fun q => norm 160 q c
def isqn4 (p : Mo) (c : Mo → Bool) : Bool := isq4 40 p fun q => norm 167 q c
def fT5 (p : Mo) (c : Mo → Bool) : Bool := fM (p.tr 5) c
def z5 : Mo := ⟨[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], 0⟩
def z3 : Mo := ⟨[0, 0, 0], [0, 0, 0], 0⟩
def ln (t : List Int) (p : List Mo) (c : Mo → Bool) : Bool := norm 40 (lin t p z5) c

/-- value, `∂_r`, `∂_v` of one basis function at a node, scale `2^60` -/
structure T3 where
  f : Int
  x : Int
  y : Int
/-- a node: weights of `1 - |Z|²` (`w`), of `C₂₂` (`y`), of `C₁₂` (`x`), of `C₁₁` (`z`, triangle only), scale `2^40`; weight `W` of the rule, scale `2^60`, error up to `2^21` (the literal rule gives the weights with an error of about `2^-37`); five even and three odd functions -/
structure Nt where
  w : List Int
  y : List Int
  x : List Int
  z : List Int
  W : Int
  g : List T3
  o : List T3
/-- entries `(i, j)`, `j ≤ i`, of the even and of the odd block, means of the even functions, and `Σ W e_J` in units `2^-100` -/
structure Ac where
  P : List (List Mo)
  Q : List (List Mo)
  h : List Mo
  U : Nat
def cut (p : Mo) (c : Mo → Nat → Bool) : Bool := fM ⟨p.a.take 3, p.n.take 3, 0⟩ fun q => fN (sumN (p.n.drop 3) + p.r) fun e => c q e
/-- `F, X, Y`: the function `i` times the weight, scale `2^60`, `F` also times `-Λ` -/
def entP (F X Y : Int) (A B C J : Mo) : List T3 → List Mo → (List Mo → Bool) → Bool
  | t :: g, o :: os, c =>
    fZ (X * t.x / 2 ^ 80) fun s => fZ ((X * t.y + Y * t.x) / 2 ^ 80) fun s' => fZ (Y * t.y / 2 ^ 80) fun u => fZ (F * t.f / 2 ^ 80) fun v =>
    fM ((((o.add (A.sm s 34)).add (B.sm s' 66)).add (C.sm u 34)).add (J.sm v 124)) fun o => entP F X Y A B C J g os fun r => c (o :: r)
  | _, _, c => c []
def entsP (w : Int) (A B C J : Mo) (g : List T3) : List T3 → List (List Mo) → (List (List Mo) → Bool) → Bool
  | t :: gs, o :: os, c =>
    fZ (-383818 * (w * t.f) / (100000 * 2 ^ 60)) fun F => fZ (w * t.x / 2 ^ 60) fun X => fZ (w * t.y / 2 ^ 60) fun Y =>
    entP F X Y A B C J g o fun o => entsP w A B C J g gs os fun r => c (o :: r)
  | _, _, c => c []
def meanP (w : Int) (J : Mo) : List T3 → List Mo → (List Mo → Bool) → Bool
  | t :: g, o :: os, c => fZ (w * t.f / 2 ^ 80) fun s => fM (o.add (J.sm s 10)) fun o => meanP w J g os fun r => c (o :: r)
  | _, _, c => c []
/-- one node: `iw = 1/√(1-|Z|²)` and the numerators of the four functions -/
def fin4 (nd : Nt) (iw n11 n12 n22 nj : Mo) (acc : Ac) (c : Ac → Bool) : Bool :=
  mn n11 iw fun a => mn n12 iw fun b => mn n22 iw fun d => mn iw iw fun i2 => mn nj i2 fun j => mn j iw fun j =>
  cut a fun a e1 => cut b fun b e2 => cut d fun d e3 => cut j fun j e4 =>
  fM (a.add (cM 2 (Int.ofNat (e1 + e2)) 0)) fun a => fM (d.add (cM 2 (Int.ofNat (e3 + e2)) 0)) fun d => fM (j.add (cM 2 (-Int.ofNat e4) 0)) fun j =>
  entsP nd.W a b d j nd.g nd.g acc.P fun P => entsP nd.W a b d j nd.o nd.o acc.Q fun Q => meanP nd.W j nd.g acc.h fun h =>
  fN (acc.U + e4 * (nd.W.toNat + 2097152)) fun U => c ⟨P, Q, h, U⟩
def trStep (Wm Ym Xm cm jm : List Mo) (b22 : Mo) (nd : Nt) (acc : Ac) (c : Ac → Bool) : Bool :=
  ln nd.w cm fun ct => invn4 ct fun ic => ln nd.w Wm fun w => isqn4 w fun iw => ln nd.y Ym fun n22 => ln nd.x Xm fun n12 => mn b22 ic fun n11 => ln nd.w jm fun nj => fin4 nd iw n11 n12 n22 nj acc c
def tgStep (Wm Ym Xm Zm : List Mo) (kj : Mo) (nd : Nt) (acc : Ac) (c : Ac → Bool) : Bool :=
  ln nd.w Wm fun w => isqn4 w fun iw => ln nd.y Ym fun n22 => ln nd.x Xm fun n12 => ln nd.z Zm fun n11 => fin4 nd iw n11 n12 n22 kj acc c
def nodes (step : Nt → Ac → (Ac → Bool) → Bool) : List Nt → Ac → (Ac → Bool) → Bool
  | [], acc, c => c acc
  | nd :: l, acc, c => step nd acc fun acc => nodes step l acc c
def ac0 : Ac := ⟨[[z3], [z3, z3], [z3, z3, z3], [z3, z3, z3, z3], [z3, z3, z3, z3, z3]], [[z3], [z3, z3], [z3, z3, z3]], [z3, z3, z3, z3, z3], 0⟩
def nmL : List Mo → (List Mo → Bool) → Bool | [], c => c [] | p :: l, c => norm 40 p fun q => nmL l fun m => c (q :: m)
def nmLL : List (List Mo) → (List (List Mo) → Bool) → Bool | [], c => c [] | p :: l, c => nmL p fun q => nmLL l fun m => c (q :: m)
/-- the sums of one row of nodes with scale `2^40` -/
def rowS (step : Nt → Ac → (Ac → Bool) → Bool) (nd : List Nt) (c : Ac → Bool) : Bool :=
  nodes step nd ac0 fun a => nmLL a.P fun P => nmLL a.Q fun Q => nmL a.h fun h => c ⟨P, Q, h, a.U⟩

/-- models of one trapezoid with parts up to degree four; `jc = 2 √(y (T - y)) / (T (T - 1))` -/
def trPre4 (L : Bl) (Y t0 lin : Mo) (c : Tr → Mo → Bool) : Bool :=
  fM (L.T.sub Y) fun Ty => mn Y Ty fun P => isqn 5 P fun im => mn Y L.T fun a => mn a im fun ytm => mn L.h2 Ty fun hT => mn ytm hT fun z => mn z L.iT fun z1 => mn z1 L.iT fun z2 =>
  norm 0 ((ytm.sm 2 0).sub (z.sm 2 0)) fun E0 => fM (z1.sm 4 0) fun E1 => fM (z2.sm (-2) 0) fun E2 =>
  mn L.ka E0 fun K0 => mn L.ka E1 fun K1 => mn L.ka E2 fun K2 => mn z L.ka fun bb => mn L.T im fun a => norm 40 (a.sm (2 ^ 39) 0) fun tm => mn tm Y fun tY => mn tm Ty fun a => mn L.iT L.iT fun i2 => mn a i2 fun con =>
  mn Ty L.k2 fun a => mn tY a fun yk => mn L.h2 (Y.add (cM 5 (-2 ^ 40) 0)) fun u => mn hT i2 fun hTT => mn L.h2 Y fun hY => mn L.k2 Y fun a => fM (a.sm 4 0) fun x4 => mn t0 lin fun ta =>
  mn P im fun m => mn L.h2 m fun a => mn a L.iT fun a => fT5 (a.sm 2 0) fun jc =>
  fT5 u fun u => fT5 x4 fun x4 => fT5 hTT fun hTT => fT5 hY fun hY => fT5 E0 fun E0 => fT5 E1 fun E1 => fT5 E2 fun E2 => fT5 K0 fun K0 => fT5 K1 fun K1 => fT5 K2 fun K2 =>
  fT5 ytm fun ytm => fT5 bb fun bb => fT5 tY fun tY => fT5 con fun con => fT5 yk fun yk => fT5 t0 fun t0 => fT5 ta fun ta =>
  c ⟨(u, x4, hTT, hY), (E0, E1, E2), (K0, K1, K2), (ytm, bb, tY, con, yk), (t0, ta)⟩ jc
/-- one row of one trapezoid; `ka`, `iT` of length 5 -/
def trR4 (i : Nat) (cc rd : Int) (ka iT jc : Mo) (R : Tr) (r : Int) (nd : List Nt) (c : Ac → Bool) : Bool :=
    hyp 4 i (cc * (2 * r - 2 ^ 40) / 2 ^ 42) (rd * (2 * r - 2 ^ 40) / 2 ^ 42) fun ch sh => invn4 ch fun ic => mn sh ic fun th => mn th th fun a => fM ((cM 4 (2 ^ 40) 0).sub a) fun q =>
    mn R.t.1 th fun p => mn R.t.2 q fun c0 => fZ (2 * r - 2 ^ 40) fun rho => norm 40 ((p.sm (2 ^ 40) 0).sub (ka.sm rho 4)) fun e => fM ((cM 4 rho 4).sub p) fun f => mn e e fun ee => mn f f fun ff =>
    mn R.b.2.2.1 ee fun a => mn R.b.2.2.2.2 ff fun a' => fM ((a.add R.b.2.2.2.1).sub a') fun b22 => mn (neg R.b.1) e fun ba => mn (neg R.b.2.1) f fun bb => mn bb iT fun bc =>
    mn c0 R.E.1 fun c1 => mn c0 R.E.2.1 fun c2 => mn c0 R.E.2.2 fun c3 => mn R.W.1 q fun W0 => norm 40 ((iT.sm (2 ^ 40) 0).add (R.W.2.1.sm (r * (2 ^ 40 - r) / 2 ^ 40) 4)) fun W1 => mn R.W.2.2.2 ee fun a => fM (R.W.2.2.1.add a) fun C =>
    mn c0 jc fun j0 => mn ka jc fun j1 =>
    rowS (trStep [W0, W1, C] [c1, c2, c3, R.K.1, R.K.2.1, R.K.2.2] [ba, bb, bc] [c0, ka] [j0, j1] b22) nd c
def fL5 : List Mo → (List Mo → Bool) → Bool | [], c => c [] | p :: l, c => fT5 p fun q => fL5 l fun m => c (q :: m)
/-- lists of the triangle: `1 - |Z|²`, `C₂₂`, `C₁₂`, `C₁₁`, and `kj = k² (g₀ + g₂ + g₁)` -/
def tgPre4 (L : Bl) (iD : Mo) (y0 y1 y2 : Mo) (c : List Mo → List Mo → List Mo → List Mo → Mo → Bool) : Bool :=
  fM (y0.sm 4 0) fun x0 => fM (y1.sm 4 0) fun x1 => fM (y2.sm 4 0) fun x2 =>
  norm 40 (iD.sm (2 ^ 39) 0) fun hd => fM (iD.sm 2 0) fun td =>
  mn x0 ((x1.add x2).sub x0) fun a => mn a hd fun g0 => mn x1 ((x2.add x0).sub x1) fun a => mn a hd fun g1 => mn x2 ((x0.add x1).sub x2) fun a => mn a hd fun g2 =>
  mn td L.k2 fun ik => fM (g0.add g2) fun g02 => fM (g02.add g1) fun g3 => mn td x0 fun X0 => mn td x2 fun X2 => mn td x1 fun X1 =>
  mn ik g0 fun u0 => mn ik g2 fun u2 => mn ik g02 fun u02 => mn ik g3 fun u3 =>
  mn u0 g0 fun A00 => mn u0 g2 fun A02 => mn u2 g2 fun A22 => mn u0 g02 fun H0 => mn u2 g02 fun H2 => mn u0 g3 fun I0 => mn u2 g3 fun I2 => mn u02 g02 fun J0 => mn u02 g3 fun J1 => mn u3 g3 fun J2 =>
  mn L.k2 x0 fun k0 => mn L.k2 x2 fun k2 => mn L.k2 x1 fun k1 => mn L.k2 g3 fun kj =>
  fL5 [L.iT, k0, k2, k1] fun W => fL5 [X0, X2, X1, A00, A02, A22] fun Y => fL5 [X0, X2, X1, H0, H2, I0, I2] fun X => fL5 [X1, J0, J1, J2] fun Z => fT5 kj fun kj => c W Y X Z kj
def eqLL : List (List Mo) → List (List Mo) → Bool | [], [] => true | x :: a, y :: b => bif eqMs x y then eqLL a b else false | _, _ => false
def eqAc (a b : Ac) : Bool := bif eqLL a.P b.P then bif eqLL a.Q b.Q then bif eqMs a.h b.h then Nat.beq a.U b.U else false else false else false

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
