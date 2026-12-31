/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
/-! Taylor models with packed integer coefficients: the program that the kernel evaluates.

A model of degree `D` in three variables `ξ`, `|ξ_i| ≤ 1`, has one integer for each homogeneous part (slot width 512 bits), a bound `n` for the sum of the
absolute coefficients of each part, and one remainder `r`. All functions are in continuation form: a failed check gives `false`. `fN`, `fZ` force the kernel
to evaluate a number before the next step. No Mathlib import. -/
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

abbrev W : Nat := 512
@[irreducible] def B : Nat := 2 ^ 512
@[irreducible] def H : Nat := 2 ^ 511
/-- strict evaluation in the kernel -/
def fN0 (n : Nat) (c : Nat → Bool) : Bool := c n
@[implemented_by fN0] def fN (n : Nat) (c : Nat → Bool) : Bool := Nat.rec (c 0) (fun m _ => c (Nat.succ m)) n
def fZ (z : Int) (c : Int → Bool) : Bool := match z with | .ofNat n => fN n fun m => c (.ofNat m) | .negSucc n => fN n fun m => c (.negSucc m)
def fNs : List Nat → (List Nat → Bool) → Bool | [], c => c [] | x :: l, c => fN x fun y => fNs l fun m => c (y :: m)
def fZs : List Int → (List Int → Bool) → Bool | [], c => c [] | x :: l, c => fZ x fun y => fZs l fun m => c (y :: m)
structure Mo where
  a : List Int
  n : List Nat
  r : Nat
def fM (p : Mo) (c : Mo → Bool) : Bool := fZs p.a fun a => fNs p.n fun n => fN p.r fun r => c ⟨a, n, r⟩
def sumN : List Nat → Nat | [] => 0 | x :: l => Nat.add x (sumN l)
def addZ : List Int → List Int → List Int | x :: a, y :: b => Int.add x y :: addZ a b | _, _ => []
def addN : List Nat → List Nat → List Nat | x :: a, y :: b => Nat.add x y :: addN a b | _, _ => []
def smZ (t : Int) : List Int → List Int | [] => [] | x :: l => Int.mul t x :: smZ t l
def smN (t : Nat) : List Nat → List Nat | [] => [] | x :: l => Nat.mul t x :: smN t l
def lmZ : List Int → List Int → List Int | x :: a, y :: b => Int.mul x y :: addZ (smZ x b) (lmZ a (y :: b)) | _, _ => []
def lmN : List Nat → List Nat → List Nat | x :: a, y :: b => Nat.mul x y :: addN (smN x b) (lmN a (y :: b)) | _, _ => []
namespace Mo
def add (p q : Mo) : Mo := ⟨addZ p.a q.a, addN p.n q.n, p.r + q.r⟩
def sm (t : Int) (e : Nat) (p : Mo) : Mo := ⟨smZ t p.a, smN t.natAbs p.n, t.natAbs * p.r + e * (sumN p.n + p.r)⟩
def sub (p q : Mo) : Mo := add p (sm (-1) 0 q)
def tr (d : Nat) (p : Mo) : Mo := ⟨p.a.take d, p.n.take d, p.r + sumN (p.n.drop d)⟩
def mul (p q : Mo) : Mo :=
  let m := lmN p.n q.n
  let N := sumN p.n; let N' := sumN q.n
  ⟨lmZ p.a q.a, m, (N * N' - sumN m) + N * q.r + N' * p.r + p.r * q.r⟩
end Mo
def pos : Nat → List Nat
  | 0 => [0] | 1 => [0, 1, 8] | 2 => [0, 1, 2, 8, 9, 16] | 3 => [0, 1, 2, 3, 8, 9, 10, 16, 17, 24]
  | 4 => [0, 1, 2, 3, 4, 8, 9, 10, 11, 16, 17, 18, 24, 25, 32] | _ => [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 16, 17, 18, 19, 24, 25, 26, 32, 33, 40]
def off : List Nat → Nat | [] => 0 | p :: l => Nat.add (Nat.shiftLeft H (Nat.mul 512 p)) (off l)
def dist (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)
/-- read the digits of `A` at the slots, divide each by `2^k` -/
def dg (k h A : Nat) : List Nat → Nat → Nat → (Nat → Nat → Bool) → Bool
  | [], o, n, c => c o n
  | p :: l, o, n, c => fN (Nat.shiftRight (Nat.mod (Nat.shiftRight A (Nat.mul 512 p)) B) k) fun d =>
      fN (Nat.add o (Nat.shiftLeft d (Nat.mul 512 p))) fun o' => fN (Nat.add n (dist d h)) fun n' => dg k h A l o' n' c
def off' (h : Nat) : List Nat → Nat | [] => 0 | p :: l => Nat.add (Nat.shiftLeft h (Nat.mul 512 p)) (off' h l)
def nl (k : Nat) : Nat → List Int → List Nat → (List Int → List Nat → Bool) → Bool
  | j, x :: a, m :: n, c => bif Nat.ble (Nat.succ m) H then
      fN (Int.toNat (Int.add x (Int.ofNat (off (pos j))))) fun A => dg k (2 ^ (511 - k)) A (pos j) 0 0 fun o t =>
        fZ (Int.sub (Int.ofNat o) (Int.ofNat (off' (2 ^ (511 - k)) (pos j)))) fun o => nl k (Nat.succ j) a n fun a' n' => c (o :: a') (t :: n') else false
  | _, _, _, c => c [] []
def norm (k : Nat) (p : Mo) (c : Mo → Bool) : Bool :=
  bif Nat.ble p.a.length 6 then nl k 0 p.a p.n fun a n => fN (Nat.shiftRight p.r k + 57) fun r => c ⟨a, n, r⟩ else false
def s : Nat := 2 ^ 40
def mn (p q : Mo) (c : Mo → Bool) : Bool := norm 40 (p.mul q) c
def ceilDiv' (a b : Nat) : Nat := (a + b - 1) / b
def newton (X : Nat) : Nat → Nat → (Nat → Bool) → Bool | 0, x, c => c x | n + 1, x, c => fN (Nat.shiftRight (x + X / x) 1) fun y => newton X n y c
/-- sum of the series from degree `i` on, for `h = x/s`; the lists start in degree `i`; `px`, `pn` is the power `x^i` -/
def serC (x : List Int) (n : List Nat) : List Int → List Int → List Nat → (List Int → List Nat → Bool) → Bool
  | [], _, _, c => c [] []
  | t :: co, px, pn, c => fZs (lmZ px.dropLast x) fun qx => fNs (lmN pn.dropLast n) fun qn => serC x n co qx qn fun A M =>
      fZs (addZ (smZ t px) (0 :: A)) fun A => fNs (addN (smN t.natAbs pn) (0 :: M)) fun M => c A M
/-- absolute majorant `Σ t_i Q^i` -/
def maj (Q : Nat) : List Nat → Nat | [] => 0 | t :: co => t + Q * maj Q co
def zZ : List Int → List Int | [] => [] | _ :: l => 0 :: zZ l
def zN : List Int → List Nat | [] => [] | _ :: l => 0 :: zN l
/-- `cc f = 1 + h`; `co` = coefficients times `den s^(D-i)`, `ca` their absolute values, `lead` a bound of the next one times `den` -/
def ser (k : Nat) (co : List Int) (ca : List Nat) (lead cc c0 : Nat) (p : Mo) (c : Mo → Bool) : Bool :=
  norm k (p.sm (Int.ofNat cc) 0) fun h => match h.a, h.n with
  | a0 :: x, _ :: n => fN (h.r + (Int.sub a0 (Int.ofNat s)).natAbs) fun e => fN (sumN n + e) fun Q => bif Nat.ble (Nat.succ Q) s then
      serC x n co (1 :: zZ x) (1 :: zN x) fun A M =>
      fN (maj Q ca - sumN M + ceilDiv' (lead * Q ^ ca.length) (s - Q)) fun r => fM (Mo.sm (Int.ofNat c0) 0 ⟨A, M, r⟩) c else false
  | _, _ => false
def hd : List Int → Int | [] => 0 | x :: _ => x
def isqC (D : Nat) : List Int := bif Nat.beq D 3 then [16*2^120, -8*2^80, 6*2^40, -5] else [256*2^200, -128*2^160, 96*2^120, -80*2^80, 70*2^40, -63]
def invC (D : Nat) : List Int := bif Nat.beq D 3 then [2^120, -2^80, 2^40, -1] else [2^200, -2^160, 2^120, -2^80, 2^40, -1]
/-- `1/√p`, `p` of scale `2^e`; result scale `2^(40(D+1)+4)` (`D=3`), `2^(40(D+1)+8)` (`D=5`) -/
def isq (D e : Nat) (p : Mo) (c : Mo → Bool) : Bool :=
  fN (2 ^ (e + 80) / (hd p.a).toNat) fun X => newton X 7 (2 ^ (Nat.log2 X / 2 + 1)) fun q => bif Nat.beq q 0 then false else fN (q * q) fun qq =>
  fZs (isqC D) fun co => fNs (co.map Int.natAbs) fun ca => ser (e + 40) co ca (bif Nat.beq D 3 then 5 else 64) qq q p c
def inv (D e : Nat) (p : Mo) (c : Mo → Bool) : Bool :=
  fN (2 ^ (e + 40) / (hd p.a).toNat) fun q => bif Nat.beq q 0 then false else fZs (invC D) fun co => fNs (co.map Int.natAbs) fun ca => ser e co ca 1 q q p c
/-- linear combination with coefficients of scale `2^40`, error 3 -/
def lin : List Int → List Mo → Mo → Mo | t :: ts, p :: ps, q => lin ts ps (q.add (p.sm t 3)) | _, _, q => q
def zM : Mo := ⟨[0,0,0,0], [0,0,0,0], 0⟩
structure Nd where
  w : List Int
  x : List Int
  g : Int
/-- one trapezoid row -/
def trRow (Wm Xm : List Mo) (ctm : List Mo) (b22 : Mo) : List Nd → Mo → (Mo → Bool) → Bool
  | [], acc, c => c acc
  | nd :: l, acc, c =>
    fM (lin nd.w ctm zM) fun ct => fM (lin nd.w Wm zM) fun w => inv 3 80 ct fun ic => isq 3 80 w fun iw =>
    fM (lin nd.x Xm zM) fun X => fM (b22.mul ic) fun Z => norm 184 ((Z.sm nd.g 3).add (X.sm (2^160) 0)) fun N => fM (acc.add (N.mul iw)) fun acc => trRow Wm Xm ctm b22 l acc c
def tgRow (Wm Xm : List Mo) : List Nd → Mo → (Mo → Bool) → Bool
  | [], acc, c => c acc
  | nd :: l, acc, c =>
    fM (lin nd.w Wm zM) fun w => isq 3 80 w fun iw => norm 24 (lin nd.x Xm zM) fun N => fM (acc.add (N.mul iw)) fun acc => tgRow Wm Xm l acc c

def one' (D : Nat) (z : Int) : List Int := z :: List.replicate D 0
def cM (D : Nat) (z : Int) (e : Nat) : Mo := ⟨one' D z, z.natAbs :: List.replicate D 0, e⟩
/-- `Σ_{m ≤ k} x^m/m!` times `k! 2^(40k)`, `x = a/2^40` -/
def expS (a : Int) : Nat → Int | 0 => 1 | k + 1 => expS a k * ((k + 1 : Nat) * 2 ^ 40) + a ^ (k + 1)
def fac : Nat → Nat | 0 => 1 | k + 1 => (k + 1) * fac k
def wt : Nat → Nat | 0 => 0 | 1 => 1 | _ => 8
/-- parts of `cosh` (`f` = value, `g` = derivative) in the variable `i`, from degree `t` on -/
def hyL (i : Nat) (b : Int) : Nat → Nat → Int → Int → List Int
  | 0, _, _, _ => [] | n + 1, t, f, g => (f * b ^ t) / ((fac t * 2 ^ (40 * t) : Nat) : Int) :: hyL i b n (t + 1) g f
def slot (i : Nat) : Nat → List Int → List Int | _, [] => [] | t, x :: l => x * 2 ^ (512 * (wt i * t)) :: slot i (t + 1) l
/-- `cosh u`, `sinh u` for `2^40 u = x + b ξ_i` up to 8 -/
def hyp (D i : Nat) (x b : Int) (c : Mo → Mo → Bool) : Bool :=
  bif Nat.ble x.natAbs (2 ^ 40) && Nat.ble b.natAbs (2 ^ 39) then
  fZ (expS x 17) fun p => fZ (expS (-x) 17) fun m =>
  fZ ((p + m) * 2 ^ 40 / ((2 * fac 17 * 2 ^ 680 : Nat) : Int)) fun C => fZ ((p - m) * 2 ^ 40 / ((2 * fac 17 * 2 ^ 680 : Nat) : Int)) fun S =>
  fN (3 * (D + 2) * b.natAbs ^ (D + 1) / (fac (D + 1) * (D + 1) * 2 ^ (40 * D)) + 180) fun r =>
  fZs (hyL i b (D + 1) 0 C S) fun u => fZs (hyL i b (D + 1) 0 S C) fun v =>
  fM ⟨slot i 0 u, u.map Int.natAbs, r⟩ fun U => fM ⟨slot i 0 v, v.map Int.natAbs, r⟩ fun V => c U V else false
def invn (D : Nat) (p : Mo) (c : Mo → Bool) : Bool := inv D 40 p fun q => norm (40 * D) q c
def isqn (D : Nat) (p : Mo) (c : Mo → Bool) : Bool := isq D 40 p fun q => norm (40 * D + bif Nat.beq D 3 then 4 else 8) q c
def neg (p : Mo) : Mo := p.sm (-1) 0
/-- models of the block that depend on `T` only -/
structure Bl where
  T : Mo
  iT : Mo
  ka : Mo
  h2 : Mo
  k2 : Mo
/-- models of one trapezoid -/
structure Tr where
  W : Mo × Mo × Mo × Mo   -- u, x4, hTT, hY
  E : Mo × Mo × Mo
  K : Mo × Mo × Mo
  b : Mo × Mo × Mo × Mo × Mo  -- YTm, bb, TY, con, yk
  t : Mo × Mo    -- t0, t0 a/2
def fT (p : Mo) (c : Mo → Bool) : Bool := fM (p.tr 4) c
def trPre (D : Nat) (L : Bl) (Y t0 lin : Mo) (c : Tr → Bool) : Bool :=
  fM (L.T.sub Y) fun Ty => mn Y Ty fun P => isqn D P fun im => mn Y L.T fun a => mn a im fun ytm => mn L.h2 Ty fun hT => mn ytm hT fun z => mn z L.iT fun z1 => mn z1 L.iT fun z2 =>
  norm 0 ((ytm.sm 2 0).sub (z.sm 2 0)) fun E0 => fM (z1.sm 4 0) fun E1 => fM (z2.sm (-2) 0) fun E2 =>
  mn L.ka E0 fun K0 => mn L.ka E1 fun K1 => mn L.ka E2 fun K2 => mn z L.ka fun bb => mn L.T im fun a => norm 40 (a.sm (2 ^ 39) 0) fun tm => mn tm Y fun tY => mn tm Ty fun a => mn L.iT L.iT fun i2 => mn a i2 fun con =>
  mn Ty L.k2 fun a => mn tY a fun yk => mn L.h2 (Y.add (cM D (-2 ^ 40) 0)) fun u => mn hT i2 fun hTT => mn L.h2 Y fun hY => mn L.k2 Y fun a => fM (a.sm 4 0) fun x4 => mn t0 lin fun ta =>
  fT u fun u => fT x4 fun x4 => fT hTT fun hTT => fT hY fun hY => fT E0 fun E0 => fT E1 fun E1 => fT E2 fun E2 => fT K0 fun K0 => fT K1 fun K1 => fT K2 fun K2 =>
  fT ytm fun ytm => fT bb fun bb => fT tY fun tY => fT con fun con => fT yk fun yk => fT t0 fun t0 => fT ta fun ta =>
  c ⟨(u, x4, hTT, hY), (E0, E1, E2), (K0, K1, K2), (ytm, bb, tY, con, yk), (t0, ta)⟩
/-- one row of one trapezoid; `cc` = centre and `rd` = radius of `l_i`, scale `2^40`; `ka`, `iT` of length 4 -/
def trR (i : Nat) (cc rd : Int) (ka iT : Mo) (R : Tr) (r : Int) (nd : List Nd) (c : Mo → Bool) : Bool :=
    hyp 3 i (cc * (2 * r - 2 ^ 40) / 2 ^ 42) (rd * (2 * r - 2 ^ 40) / 2 ^ 42) fun ch sh => invn 3 ch fun ic => mn sh ic fun th => mn th th fun a => fM ((cM 3 (2 ^ 40) 0).sub a) fun q =>
    mn R.t.1 th fun p => mn R.t.2 q fun c0 => fZ (2 * r - 2 ^ 40) fun rho => norm 40 ((p.sm (2 ^ 40) 0).sub (ka.sm rho 4)) fun e => fM ((cM 3 rho 4).sub p) fun f => mn e e fun ee => mn f f fun ff =>
    mn R.b.2.2.1 ee fun a => mn R.b.2.2.2.2 ff fun a' => fM ((a.add R.b.2.2.2.1).sub a') fun b22 => mn (neg R.b.1) e fun ba => mn (neg R.b.2.1) f fun bb => mn bb iT fun bc =>
    mn c0 R.E.1 fun c1 => mn c0 R.E.2.1 fun c2 => mn c0 R.E.2.2 fun c3 => mn R.W.1 q fun W0 => norm 40 ((iT.sm (2 ^ 40) 0).add (R.W.2.1.sm (r * (2 ^ 40 - r) / 2 ^ 40) 4)) fun W1 => mn R.W.2.2.2 ee fun a => fM (R.W.2.2.1.add a) fun C =>
    trRow [W0, W1, C] [c1, c2, c3, R.K.1, R.K.2.1, R.K.2.2, ba, bb, bc] [c0, ka] b22 nd zM fun s => norm 180 s c
/-- one row of the triangle -/
def tgR (Wm Xm : List Mo) (nd : List Nd) (c : Mo → Bool) : Bool := tgRow Wm Xm nd zM fun s => norm 180 s c
def fT4 : List Mo → (List Mo → Bool) → Bool | [], c => c [] | p :: l, c => fT p fun q => fT4 l fun m => c (q :: m)
def tgPre (D : Nat) (L : Bl) (iD : Mo) (y0 y1 y2 : Mo) (c : List Mo → List Mo → Bool) : Bool :=
  fM (y0.sm 4 0) fun x0 => fM (y1.sm 4 0) fun x1 => fM (y2.sm 4 0) fun x2 =>
  norm 40 (iD.sm (2 ^ 39) 0) fun hd => fM (iD.sm 2 0) fun td =>
  mn x0 ((x1.add x2).sub x0) fun a => mn a hd fun g0 => mn x1 ((x2.add x0).sub x1) fun a => mn a hd fun g1 => mn x2 ((x0.add x1).sub x2) fun a => mn a hd fun g2 =>
  mn td L.k2 fun ik => fM (g0.add g2) fun g02 => fM (g02.add g1) fun g3 => mn td x0 fun X0 => mn td x2 fun X2 => mn td x1 fun X1 =>
  mn ik g0 fun u0 => mn ik g2 fun u2 => mn ik g02 fun u02 => mn ik g3 fun u3 =>
  mn u0 g0 fun A00 => mn u0 g2 fun A02 => mn u2 g2 fun A22 => mn u0 g02 fun H0 => mn u2 g02 fun H2 => mn u0 g3 fun I0 => mn u2 g3 fun I2 => mn u02 g02 fun J0 => mn u02 g3 fun J1 => mn u3 g3 fun J2 =>
  mn L.k2 x0 fun k0 => mn L.k2 x2 fun k2 => mn L.k2 x1 fun k1 =>
  fT4 [L.iT, k0, k2, k1] fun W => fT4 [X0, X2, X1, A00, A02, A22, H0, H2, I0, I2, J0, J1, J2] fun X => c W X
/-- all models of the block that depend on the half-lengths only -/
def pre (D : Nat) (c0 c1 c2 rd : Int) (c : Bl → Mo → (Mo × Mo × Mo) → (Mo × Mo × Mo) → Bool) : Bool :=
  hyp D 0 (c0 / 4) (rd / 4) fun C0 S0 => hyp D 1 (c1 / 4) (rd / 4) fun C1 S1 => hyp D 2 (c2 / 4) (rd / 4) fun C2 S2 =>
  mn C0 C0 fun y0 => mn C1 C1 fun y1 => mn C2 C2 fun y2 => invn D C0 fun a => mn S0 a fun t0 => invn D C1 fun a => mn S1 a fun t1 => invn D C2 fun a => mn S2 a fun t2 =>
  mn y0 y1 fun p => mn y1 y2 fun q => mn y2 y0 fun r => mn y0 y0 fun p' => mn y1 y1 fun q' => mn y2 y2 fun r' => mn p y2 fun P =>
  norm 0 ((((p.add q).add r).sm 32 0).sub (((p'.add q').add r').sm 16 0)) fun De => invn D De fun a => mn P a fun a => fM (a.sm 64 0) fun T => invn D T fun iT => norm 0 ((cM D (2 ^ 40) 0).sub iT) fun ka =>
  invn D (T.add (cM D (-2 ^ 40) 0)) fun h2 => mn ka h2 fun a => mn ka a fun k2 => isqn D De fun iD => c ⟨T, iT, ka, h2, k2⟩ iD (y0, y1, y2) (t0, t1, t2)
def linM (D i : Nat) (cc rd : Int) : Mo := ⟨cc / 4 :: (rd / 4 * 2 ^ (512 * wt i)) :: List.replicate (D - 1) 0, (cc / 4).natAbs :: (rd / 4).natAbs :: List.replicate (D - 1) 0, 3⟩
/-- the ten coefficients in the order `1, 0, 1, 2, 00, 01, 02, 11, 12, 22` as a model with zero remainder -/
def tgt : List Int → Mo
  | [a, b0, b1, b2, c00, c01, c02, c11, c12, c22] =>
    ⟨[a, b0 + b1 * 2 ^ 512 + b2 * 2 ^ 4096, c00 + c01 * 2 ^ 512 + c11 * 2 ^ 1024 + c02 * 2 ^ 4096 + c12 * 2 ^ 4608 + c22 * 2 ^ 8192, 0],
     [a.natAbs, b0.natAbs + b1.natAbs + b2.natAbs, c00.natAbs + c01.natAbs + c02.natAbs + c11.natAbs + c12.natAbs + c22.natAbs, 0], 0⟩
  | _ => zM
/-- the model is below the target with the room `m` -/
def fin (m : Int) (t : List Int) (p : Mo) : Bool :=
  norm 0 (p.sub (tgt t)) fun d => decide (hd d.a + ((sumN (d.n.drop 1) + d.r : Nat) : Int) + m ≤ 0)
def eqZ : List Int → List Int → Bool | [], [] => true | x :: a, y :: b => bif decide (x = y) then eqZ a b else false | _, _ => false
def eqN : List Nat → List Nat → Bool | [], [] => true | x :: a, y :: b => bif Nat.beq x y then eqN a b else false | _, _ => false
def eqM (p q : Mo) : Bool := bif eqZ p.a q.a then bif eqN p.n q.n then Nat.beq p.r q.r else false else false
def eqMs : List Mo → List Mo → Bool | [], [] => true | x :: a, y :: b => bif eqM x y then eqMs a b else false | _, _ => false
def Bl.l (L : Bl) : List Mo := [L.T, L.iT, L.ka, L.h2, L.k2]
def Tr.l (R : Tr) : List Mo := [R.W.1, R.W.2.1, R.W.2.2.1, R.W.2.2.2, R.E.1, R.E.2.1, R.E.2.2, R.K.1, R.K.2.1, R.K.2.2, R.b.1, R.b.2.1, R.b.2.2.1, R.b.2.2.2.1, R.b.2.2.2.2, R.t.1, R.t.2]
def addAll : List Mo → Mo → Mo | [], q => q | p :: l, q => addAll l (q.add p)
/-- a model from the coefficients of its parts (slots in the order of `pos`) and the remainder -/
def pk : List Nat → List Int → Int | p :: P, x :: l => Int.add (Int.mul x (2 ^ (512 * p))) (pk P l) | _, _ => 0
def mkA : Nat → List (List Int) → List Int | _, [] => [] | j, l :: a => pk (pos j) l :: mkA (j + 1) a
def mk (a : List (List Int)) (r : Nat) : Mo := ⟨mkA 0 a, a.map fun l => sumN (l.map Int.natAbs), r⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
