set_option autoImplicit false

namespace KernelTree

structure Block where
  i : Nat
  u : Nat
  t : Nat
  s : Nat
  v : Nat
  j : Nat
  deriving DecidableEq, Repr

abbrev Form := List (Nat × Int)

def Form.eval (x : Nat → Int) : Form → Int
  | [] => 0
  | e :: f => e.2 * x e.1 + Form.eval x f

def Form.mass : Form → Nat
  | [] => 0
  | e :: f => e.2.natAbs + Form.mass f

def gen (v : Nat) : Int := Int.ofNat (18446744073709551616 ^ v)

structure Row where
  form : Form
  c : Int
  eq : Bool

def isLong (b : Block) : Bool := b.u < b.t && b.t == b.s && b.s < b.v

def frameRow (n L H : Nat) (s : Bool) : Nat → Option Row
  | 0 => some ⟨[(0,1)], 1, false⟩
  | 1 => some ⟨[(n,3),(n-1,-1)], 1, false⟩
  | 2 => some ⟨[(n,1),(L-1,-1)], 0, false⟩
  | 3 => some ⟨[(L,1),(n,-1)], 1, false⟩
  | 4 => some ⟨[(n,2),(H-1,-1)], 0, false⟩
  | 5 => some ⟨[(H,1),(n,-2)], 1, false⟩
  | 6 => if s then some ⟨[(L-1,1),(n,-1)], 0, true⟩ else none
  | 7 => if s then some ⟨[(H-1,1),(n,-2)], 0, true⟩ else none
  | k+8 => if k+1 < n then some ⟨[(k+1,1),(k,-1)], 1, false⟩ else none

def blockRow (n : Nat) (s : Bool) (b : Block) : Nat → Option Row
  | 0 => some ⟨[(b.u,1),(b.i,-1)], 1, false⟩
  | 1 => some ⟨[(n,1),(b.u,-1),(b.i,1)], if s then 1 else 0, false⟩
  | 2 => some ⟨[(b.t,1),(b.u,-2),(b.i,1)], 0, true⟩
  | 3 => some ⟨[(b.v,1),(b.s,-1),(b.u,-1),(b.i,1)], 0, true⟩
  | 4 => some ⟨[(b.j,1),(b.v,-1),(b.u,-1),(b.i,1)], 0, true⟩
  | 5 => if isLong b then some ⟨[(b.i,2),(0,-1),(b.u,-1)], 0, false⟩ else none
  | 6 => if isLong b then some ⟨[(b.u,1),(b.i,-2),(b.i-1,1)], 0, false⟩ else none
  | 7 => if isLong b then some ⟨[(n-1,1),(b.j,-1),(b.u,-1),(b.i,1)], 0, false⟩ else none
  | 8 => if isLong b then some ⟨[(b.u,1),(b.i,-1),(b.j+1,-1),(b.j,1)], 0, false⟩ else none
  | _ => none

def getRow (n L H : Nat) (s : Bool) (P : List Block) (r : Nat) : Option Row :=
  if r < 64 then frameRow n L H s r
  else match P[(r - 64) / 16]? with
    | some b => blockRow n s b ((r - 64) % 16)
    | none => none

/-- Accumulate a weighted combination: generic value, constant, mass, all-equalities flag. -/
def comb (n L H : Nat) (s : Bool) (P : List Block) : List (Nat × Int) → Option (Int × Int × Nat × Bool)
  | [] => some (0, 0, 0, true)
  | (r, l) :: ts =>
    match getRow n L H s P r with
    | none => none
    | some row =>
      if row.eq || decide (0 ≤ l) then
        match comb n L H s P ts with
        | none => none
        | some (g, c, m, e) => some (g + l * row.form.eval gen, c + l * row.c,
            m + l.natAbs * row.form.mass, e && row.eq)
      else none

def massBound : Nat := 9223372036854775808

def farkasOK (n L H : Nat) (s : Bool) (P : List Block) (ts : List (Nat × Int)) : Bool :=
  match comb n L H s P ts with
  | some (g, c, m, _) => g == 0 && decide (0 < c) && decide (m < massBound)
  | none => false

def gapForm (b d : Block) (den : Int) : Form := [(b.u, -den), (b.i, den), (d.u, den), (d.i, -den)]

def gapOK (n L H : Nat) (s : Bool) (P : List Block) (p q : Nat) (den : Int)
    (ts : List (Nat × Int)) : Bool :=
  match P[p]?, P[q]?, comb n L H s P ts with
  | some b, some d, some (g, c, m, e) =>
      b != d && den != 0 && e && c == 0 && g + (gapForm b d den).eval gen == 0 &&
        decide (m + (gapForm b d den).mass < massBound)
  | _, _, _ => false

def ordB (i t j a b c : Nat) : Bool :=
  (!(Nat.ble i a && Nat.ble j c) || Nat.ble t b) &&
  (!(Nat.ble i a && Nat.ble j c && Nat.beq t b) || (Nat.beq i a && Nat.beq j c))

def tripCompat (i t j a b c : Nat) : Bool := ordB i t j a b c && ordB a b c i t j

def compatB (b d : Block) : Bool :=
  !(Nat.beq b.i d.i && Nat.beq b.u d.u) && !(Nat.beq b.v d.v && Nat.beq b.j d.j) &&
  tripCompat b.i b.u b.t d.i d.u d.t && tripCompat b.i b.u b.t d.s d.v d.j &&
  tripCompat b.s b.v b.j d.i d.u d.t && tripCompat b.s b.v b.j d.s d.v d.j


/-! Fast Farkas/gap evaluation with natural-number arithmetic only. -/

def gN (x : Nat) : Nat := Nat.shiftLeft 1 (Nat.mul 64 x)

/-- A row in split form: positive and negative generic parts, constant parts, mass, equality. -/
structure RowN where
  gp : Nat
  gn : Nat
  cp : Nat
  cn : Nat
  ms : Nat
  eq : Bool

def frameRowN (n L H : Nat) (s : Bool) (r : Nat) : Option RowN :=
  bif Nat.beq r 0 then some ⟨gN 0, 0, 1, 0, 1, false⟩
  else bif Nat.beq r 1 then some ⟨Nat.mul 3 (gN n), gN (Nat.sub n 1), 1, 0, 4, false⟩
  else bif Nat.beq r 2 then some ⟨gN n, gN (Nat.sub L 1), 0, 0, 2, false⟩
  else bif Nat.beq r 3 then some ⟨gN L, gN n, 1, 0, 2, false⟩
  else bif Nat.beq r 4 then some ⟨Nat.mul 2 (gN n), gN (Nat.sub H 1), 0, 0, 3, false⟩
  else bif Nat.beq r 5 then some ⟨gN H, Nat.mul 2 (gN n), 1, 0, 3, false⟩
  else bif Nat.beq r 6 then (bif s then some ⟨gN (Nat.sub L 1), gN n, 0, 0, 2, true⟩ else none)
  else bif Nat.beq r 7 then (bif s then some ⟨gN (Nat.sub H 1), Nat.mul 2 (gN n), 0, 0, 3, true⟩ else none)
  else bif Nat.blt (Nat.sub r 7) n then some ⟨gN (Nat.sub r 7), gN (Nat.sub r 8), 1, 0, 2, false⟩ else none

def isLongN (b : Block) : Bool := Nat.blt b.u b.t && Nat.beq b.t b.s && Nat.blt b.s b.v

def blockRowN (n : Nat) (s : Bool) (b : Block) (k : Nat) : Option RowN :=
  bif Nat.beq k 0 then some ⟨gN b.u, gN b.i, 1, 0, 2, false⟩
  else bif Nat.beq k 1 then some ⟨Nat.add (gN n) (gN b.i), gN b.u, bif s then 1 else 0, 0, 3, false⟩
  else bif Nat.beq k 2 then some ⟨Nat.add (gN b.t) (gN b.i), Nat.mul 2 (gN b.u), 0, 0, 4, true⟩
  else bif Nat.beq k 3 then some ⟨Nat.add (gN b.v) (gN b.i), Nat.add (gN b.s) (gN b.u), 0, 0, 4, true⟩
  else bif Nat.beq k 4 then some ⟨Nat.add (gN b.j) (gN b.i), Nat.add (gN b.v) (gN b.u), 0, 0, 4, true⟩
  else bif isLongN b then
    (bif Nat.beq k 5 then some ⟨Nat.mul 2 (gN b.i), Nat.add (gN 0) (gN b.u), 0, 0, 4, false⟩
    else bif Nat.beq k 6 then some ⟨Nat.add (gN b.u) (gN (Nat.sub b.i 1)), Nat.mul 2 (gN b.i), 0, 0, 4, false⟩
    else bif Nat.beq k 7 then some ⟨Nat.add (gN (Nat.sub n 1)) (gN b.i), Nat.add (gN b.j) (gN b.u), 0, 0, 4, false⟩
    else bif Nat.beq k 8 then some ⟨Nat.add (gN b.u) (gN b.j), Nat.add (gN b.i) (gN (Nat.add b.j 1)), 0, 0, 4, false⟩
    else none)
  else none

def nthB : List Block → Nat → Option Block
  | [], _ => none
  | b :: bs, q => bif Nat.beq q 0 then some b else nthB bs (Nat.sub q 1)

def getRowN (n L H : Nat) (s : Bool) (P : List Block) (r : Nat) : Option RowN :=
  bif Nat.blt r 64 then frameRowN n L H s r
  else match nthB P (Nat.shiftRight (Nat.sub r 64) 4) with
    | some b => blockRowN n s b (Nat.land (Nat.sub r 64) 15)
    | none => none

structure Acc where
  gp : Nat
  gn : Nat
  cp : Nat
  cn : Nat
  ms : Nat
  eq : Bool

/-- Terms are (row, zigzag weight): even z is weight z/2, odd z is weight -(z+1)/2. -/
def combN (n L H : Nat) (s : Bool) (P : List Block) : List (Nat × Nat) → Option Acc
  | [] => some ⟨0, 0, 0, 0, 0, true⟩
  | (r, z) :: ts =>
    match getRowN n L H s P r, combN n L H s P ts with
    | some w, some a =>
      bif Nat.beq (Nat.land z 1) 0 then
        let l := Nat.shiftRight z 1
        some ⟨Nat.add a.gp (Nat.mul l w.gp), Nat.add a.gn (Nat.mul l w.gn),
          Nat.add a.cp (Nat.mul l w.cp), Nat.add a.cn (Nat.mul l w.cn),
          Nat.add a.ms (Nat.mul l w.ms), a.eq && w.eq⟩
      else bif w.eq then
        let l := Nat.shiftRight (Nat.add z 1) 1
        some ⟨Nat.add a.gp (Nat.mul l w.gn), Nat.add a.gn (Nat.mul l w.gp),
          Nat.add a.cp (Nat.mul l w.cn), Nat.add a.cn (Nat.mul l w.cp),
          Nat.add a.ms (Nat.mul l w.ms), a.eq⟩
      else none
    | _, _ => none

def farkasN (n L H : Nat) (s : Bool) (P : List Block) (ts : List (Nat × Nat)) : Bool :=
  match combN n L H s P ts with
  | some a => Nat.beq a.gp a.gn && Nat.blt a.cn a.cp && Nat.blt a.ms massBound
  | none => false

def gapN (n L H : Nat) (s : Bool) (P : List Block) (p q den : Nat) (ts : List (Nat × Nat)) : Bool :=
  match nthB P p, nthB P q, combN n L H s P ts with
  | some b, some d, some a =>
      !(b == d) && !Nat.beq den 0 && a.eq && Nat.beq a.cp a.cn &&
      Nat.beq (Nat.add a.gp (Nat.mul den (Nat.add (gN b.i) (gN d.u))))
              (Nat.add a.gn (Nat.mul den (Nat.add (gN b.u) (gN d.i)))) &&
      Nat.blt (Nat.add a.ms (Nat.mul 4 den)) massBound
  | _, _, _ => false

def readPairs : Nat → List Nat → Option (List (Nat × Nat) × List Nat)
  | 0, ts => some ([], ts)
  | m+1, r :: z :: ts => match readPairs m ts with
    | some (l, rest) => some ((r, z) :: l, rest)
    | none => none
  | _+1, _ => none

def keyL (b : Block) : Nat := b.i * 64 + b.u
def keyR (b : Block) : Nat := b.v * 64 + b.j
def sideKey (left : Bool) (b : Block) : Nat := if left then keyL b else keyR b

/-- A candidate block and a mask of the candidates it is compatible with
(a superset suffices; the table check enforces it in both directions). -/
structure Vtx where
  b : Block
  adj : Nat
  deriving DecidableEq

/-- A Braun tree over the vertex table: index lookups in logarithmic depth. -/
inductive VT where
  | nil : VT
  | node : VT → Vtx → VT → VT

def VT.get : VT → Nat → Option Vtx
  | .nil, _ => none
  | .node l y r, i =>
    bif Nat.beq i 0 then some y
    else bif Nat.beq (Nat.mod (Nat.sub i 1) 2) 0 then l.get (Nat.div (Nat.sub i 1) 2)
    else r.get (Nat.div (Nat.sub i 1) 2)

def blocksOfKey (n H : Nat) (i u : Nat) : List Block :=
  (List.range' H (n - H)).flatMap fun j =>
    ⟨i,u,j,i,u,j⟩ :: (List.range' (u+1) (H - (u+1))).flatMap fun v =>
      ⟨i,u,v,u,v,j⟩ :: (if 0 < i && j+1 < n then
        (List.range' (u+1) (v - (u+1))).map fun t => ⟨i,u,t,t,v,j⟩ else [])

structure Prof where
  n : Nat
  L : Nat
  H : Nat
  s : Bool

def Prof.T (p : Prof) : Nat := if p.s then p.n else p.n + 1

def readList : Nat → List Nat → Option (List Nat × List Nat)
  | 0, ts => some ([], ts)
  | q+1, t :: ts => match readList q ts with
    | some (l, r) => some (t :: l, r)
    | none => none
  | _+1, [] => none

def tb (C v : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight C v) 1) 1

def adjOf (A W i : Nat) : Nat :=
  Nat.land (Nat.shiftRight A (Nat.mul i W)) (Nat.sub (Nat.shiftLeft 1 W) 1)

def maskOf : List Nat → Nat
  | [] => 0
  | i :: l => Nat.lor (maskOf l) (Nat.shiftLeft 1 i)

def unzig (z : Nat) : Int := if z % 2 == 0 then Int.ofNat (z / 2) else -Int.ofNat ((z + 1) / 2)

/-- Every live candidate (bit set in `C`) satisfies `f`. -/
def liveAll (f : Vtx → Bool) : Nat → List Vtx → Nat → Bool
  | _, [], _ => true
  | w, y :: ys, C => (!tb C w || f y) && liveAll f (w+1) ys C

/-- A search state, stored as literal data where the tree is cut into pieces. -/
structure St where
  P : List Block
  C : Nat

def refOK (subs : List St) (j : Nat) (P : List Block) (C : Nat) : Bool :=
  match subs[j]? with
  | some st => st.P == P && st.C == C
  | none => false

/-- Token 0 v: branch on live vertex v (with v, then without v).
1/2 q keys: every live candidate has its left/right key among q keys, and |P| + q < T.
3: Farkas.  4: equal-step gap.  5 j: piece j.  6: no candidates left.
7 q js: the family sets js (independent, checked once) cover the live candidates, and |P| + q < T. -/
def famCover (F W nf : Nat) : List Nat → Option Nat
  | [] => some 0
  | j :: js => bif Nat.blt j nf then (famCover F W nf js).map (Nat.lor (adjOf F W j)) else none

def dfs (p : Prof) (vs : List Vtx) (vt : VT) (A W F nf : Nat) (subs : List St) : Nat → List Block → Nat →
    List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | _+1, _, _, [] => none
  | fuel+1, P, C, tok :: toks =>
    bif Nat.beq tok 0 then
      match toks with
      | v :: toks =>
        bif tb C v then
          match vt.get v with
          | some y =>
            match dfs p vs vt A W F nf subs fuel (y.b :: P) (Nat.land C (adjOf A W v)) toks with
            | some toks' => dfs p vs vt A W F nf subs fuel P (Nat.xor C (Nat.shiftLeft 1 v)) toks'
            | none => none
          | none => none
        else none
      | [] => none
    else bif Nat.beq tok 3 then
      match toks with
      | m :: toks =>
        match readPairs m toks with
        | some (ts, toks') => bif farkasN p.n p.L p.H p.s P ts then some toks' else none
        | none => none
      | [] => none
    else bif Nat.beq tok 7 then
      match toks with
      | q :: toks =>
        match readList q toks with
        | some (js, toks') =>
          match famCover F W nf js with
          | some U => bif Nat.blt (Nat.add P.length q) p.T && Nat.beq (Nat.land C U) C then some toks' else none
          | none => none
        | none => none
      | [] => none
    else bif Nat.beq tok 5 then
      match toks with
      | j :: toks => bif refOK subs j P C then some toks else none
      | [] => none
    else bif Nat.beq tok 1 || Nat.beq tok 2 then
      match toks with
      | q :: toks =>
        match readList q toks with
        | some (ks, toks') =>
          bif Nat.blt (Nat.add P.length q) p.T &&
              liveAll (fun y => tb (maskOf ks) (sideKey (Nat.beq tok 1) y.b))
                0 vs C then some toks' else none
        | none => none
      | [] => none
    else bif Nat.beq tok 6 then
      bif Nat.beq C 0 && Nat.blt P.length p.T then some toks else none
    else bif Nat.beq tok 4 then
      match toks with
      | a :: b :: den :: m :: toks =>
        match readPairs m toks with
        | some (ts, toks') => bif gapN p.n p.L p.H p.s P a b den ts then some toks' else none
        | none => none
      | _ => none
    else none

def keysComplete (p : Prof) (keys : List (Nat × Nat)) : Bool :=
  (List.range p.L).all fun i => (List.range' p.L (p.H - p.L)).all fun u =>
    (p.s && u == p.H - 1) || keys.contains (i, u)

def digits : Nat → Nat → List Nat → List Nat
  | 0, _, tl => tl
  | f+1, c, tl => bif Nat.beq c 0 then tl else Nat.sub (Nat.mod c 65536) 1 :: digits f (Nat.div c 65536) tl

def decode : List Nat → List Nat
  | [] => []
  | c :: cs => digits 64 c (decode cs)

def blocksOf (p : Prof) (keys : List (Nat × Nat)) : List Block :=
  keys.flatMap fun k => blocksOfKey p.n p.H k.1 k.2

def blocksEq : List Vtx → List Block → Bool
  | [], [] => true
  | x :: xs, b :: bs => x.b == b && blocksEq xs bs
  | _, _ => false

/-- The pair `v < w`: if compatible, each lists the other in its mask. -/
def pairOK (y : Vtx) (v w : Nat) (z : Vtx) : Bool :=
  !compatB z.b y.b || (tb y.adj w && tb z.adj v)

def rowOK (y : Vtx) (v : Nat) : Nat → List Vtx → Bool
  | _, [] => true
  | w, z :: zs => pairOK y v w z && rowOK y v (w+1) zs

def tableOK : Nat → List Vtx → Bool
  | _, [] => true
  | v, y :: ys => rowOK y v (v+1) ys && tableOK (v+1) ys

/-- The vertex table is literal data; this checks its blocks and that its masks are wide enough. -/
def adjsOK (A W : Nat) : Nat → List Vtx → Bool
  | _, [] => true
  | i, y :: ys => Nat.beq (adjOf A W i) y.adj && adjsOK A W (i+1) ys

/-- The family of independent sets: set `j` is the mask `adjOf F W j`, listed as `cl`,
and no member is adjacent to the set. -/
def famOK (A W F : Nat) : Nat → List (List Nat) → Bool
  | _, [] => true
  | j, cl :: cls => Nat.beq (adjOf F W j) (maskOf cl) &&
      cl.all (fun i => Nat.beq (Nat.land (adjOf A W i) (adjOf F W j)) 0) && famOK A W F (j+1) cls

def famsOK (A W F nf : Nat) (fams : List (List Nat)) : Bool :=
  Nat.ble nf fams.length && famOK A W F 0 fams

/-- Check just the first `len` rows starting at index `k`, each against its entire later suffix. -/
def tablePrefixOK (k : Nat) : Nat → List Vtx → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | len + 1, y :: ys => rowOK y k (k+1) ys && tablePrefixOK (k+1) len ys

theorem tableOK_of_prefix_drop (k len : Nat) (vs : List Vtx)
    (hp : tablePrefixOK k len vs = true)
    (hs : tableOK (k+len) (vs.drop len) = true) : tableOK k vs = true := by
  induction len generalizing k vs with
  | zero =>
    simp only [Nat.add_zero, List.drop_zero] at hs
    exact hs
  | succ n ih =>
    cases vs with
    | nil => rfl
    | cons y ys =>
      have h := Bool.and_eq_true_iff.mp hp
      rw [List.drop_succ_cons, Nat.add_succ, ← Nat.succ_add] at hs
      exact Bool.and_eq_true_iff.mpr ⟨h.1, ih (k+1) ys h.2 hs⟩

/-- Check just the first `len` entries of `adjsOK` starting at index `k`. -/
def adjsPrefixOK (A W k : Nat) : Nat → List Vtx → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | len + 1, y :: ys => Nat.beq (adjOf A W k) y.adj && adjsPrefixOK A W (k+1) len ys

theorem adjsOK_of_prefix_drop (A W k len : Nat) (vs : List Vtx)
    (hp : adjsPrefixOK A W k len vs = true)
    (hs : adjsOK A W (k+len) (vs.drop len) = true) : adjsOK A W k vs = true := by
  induction len generalizing k vs with
  | zero =>
    simp only [Nat.add_zero, List.drop_zero] at hs
    exact hs
  | succ n ih =>
    cases vs with
    | nil => rfl
    | cons y ys =>
      have h := Bool.and_eq_true_iff.mp hp
      rw [List.drop_succ_cons, Nat.add_succ, ← Nat.succ_add] at hs
      exact Bool.and_eq_true_iff.mpr ⟨h.1, ih (k+1) ys h.2 hs⟩

def vtxsOK (p : Prof) (keys : List (Nat × Nat)) (vs : List Vtx) (vt : VT) : Bool :=
  keysComplete p keys && blocksEq vs (blocksOf p keys) && tableOK 0 vs &&
  (List.range vs.length).all fun i => decide (vt.get i = vs[i]?)

/-- The root piece: the search from the full candidate set. -/
def rootOK (p : Prof) (vs : List Vtx) (vt : VT) (A W F nf : Nat) (subs : List St) (data : List Nat) : Bool :=
  (dfs p vs vt A W F nf subs (vs.length + 1) [] (2 ^ vs.length - 1) (decode data)).isSome

/-- Piece `j` may refer only to earlier pieces. -/
def pieceOK (p : Prof) (vs : List Vtx) (vt : VT) (A W F nf : Nat) (subs : List St) (j : Nat) (data : List Nat) : Bool :=
  match subs[j]? with
  | some st => (dfs p vs vt A W F nf (subs.take j) (vs.length + 1) st.P st.C (decode data)).isSome
  | none => false


theorem vtxsOK_of_parts {p : Prof} {keys : List (Nat × Nat)} {vs : List Vtx} {vt : VT}
    (hk : (keysComplete p keys && blocksEq vs (blocksOf p keys)) = true)
    (ht : tableOK 0 vs = true)
    (hvt : ((List.range vs.length).all fun i => decide (vt.get i = vs[i]?)) = true) :
    vtxsOK p keys vs vt = true := by
  unfold vtxsOK
  rw [hk, ht, hvt]
  rfl

#print axioms tableOK_of_prefix_drop
#print axioms adjsOK_of_prefix_drop
#print axioms vtxsOK_of_parts

end KernelTree
