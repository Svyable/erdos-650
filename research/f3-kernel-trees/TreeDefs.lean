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

def keyL (b : Block) : Nat := b.i * 64 + b.u
def keyR (b : Block) : Nat := b.v * 64 + b.j

structure Vtx where
  b : Block
  adj : Nat
  kal : Nat
  kar : Nat
  lm : Nat
  rm : Nat

structure Acc where
  adj : Nat
  kal : Nat
  kar : Nat
  lm : Nat
  rm : Nat

def scan (b : Block) : Nat → List Block → Acc → Acc
  | _, [], a => a
  | w, d :: ds, a =>
    scan b (w+1) ds
      { adj := if compatB b d then a.adj ||| (1 <<< w) else a.adj
        kal := if compatB b d then a.kal ||| (1 <<< keyL d) else a.kal
        kar := if compatB b d then a.kar ||| (1 <<< keyR d) else a.kar
        lm := if keyL d == keyL b then a.lm ||| (1 <<< w) else a.lm
        rm := if keyR d == keyR b then a.rm ||| (1 <<< w) else a.rm }

def mkVtx (v : Nat) (b : Block) (bs : List Block) : Vtx :=
  let a := scan b (v+1) bs ⟨0,0,0,0,0⟩
  ⟨b, a.adj, a.kal, a.kar, a.lm, a.rm⟩

def mkVtxs : Nat → List Block → List Vtx
  | _, [] => []
  | v, b :: bs => mkVtx v b bs :: mkVtxs (v+1) bs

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

def seek : Nat → List Vtx → Nat → Option (Nat × Vtx × List Vtx)
  | _, [], _ => none
  | k, y :: ys, C => if C.testBit k then some (k, y, ys) else seek (k+1) ys C

def readList : Nat → List Nat → Option (List Nat × List Nat)
  | 0, ts => some ([], ts)
  | q+1, t :: ts => match readList q ts with
    | some (l, r) => some (t :: l, r)
    | none => none
  | _+1, [] => none

def maskOf : List Nat → Nat
  | [] => 0
  | i :: l => maskOf l ||| (1 <<< i)

def unzig (z : Nat) : Int := if z % 2 == 0 then Int.ofNat (z / 2) else -Int.ofNat ((z + 1) / 2)

def readTerms : Nat → List Nat → Option (List (Nat × Int) × List Nat)
  | 0, ts => some ([], ts)
  | m+1, r :: z :: ts => match readTerms m ts with
    | some (l, rest) => some ((r, unzig z) :: l, rest)
    | none => none
  | _+1, _ => none

def clearIf (K C2 m key : Nat) : Nat :=
  if C2 &&& m == 0 && K.testBit key then K ^^^ (1 <<< key) else K

/-- A search state, stored as literal data where the tree is cut into pieces. -/
structure St where
  k : Nat
  P : List Block
  C : Nat
  KL : Nat
  KR : Nat

def stEq (st : St) (k : Nat) (P : List Block) (C KL KR : Nat) : Bool :=
  st.k == k && st.P == P && st.C == C && st.KL == KL && st.KR == KR

def refOK (subs : List St) (j k : Nat) (P : List Block) (C KL KR : Nat) : Bool :=
  match subs[j]? with
  | some st => stEq st k P C KL KR
  | none => false

/-- Every live vertex is incident to a key in one of the two cover masks. -/
def coverOK (ML MR C : Nat) : Nat → List Vtx → Bool
  | _, [] => true
  | k, y :: ys =>
    (!C.testBit k || ML.testBit (keyL y.b) || MR.testBit (keyR y.b)) &&
      coverOK ML MR C (k + 1) ys

def dfs (p : Prof) (subs : List St) : Nat → Nat → List Vtx → List Block → Nat → Nat → Nat →
    List Nat → Option (List Nat)
  | 0, _, _, _, _, _, _, _ => none
  | _+1, _, _, _, _, _, _, [] => none
  | fuel+1, k, rest, P, C, KL, KR, tok :: toks =>
    if tok == 5 then
      match toks with
      | j :: toks => if refOK subs j k P C KL KR then some toks else none
      | [] => none
    else if tok == 0 then
      match seek k rest C with
      | none => none
      | some (v, y, rest') =>
        match dfs p subs fuel (v+1) rest' (y.b :: P) (C &&& y.adj) (KL &&& y.kal) (KR &&& y.kar) toks with
        | none => none
        | some toks' =>
          dfs p subs fuel (v+1) rest' P (C ^^^ (1 <<< v))
            (clearIf KL (C ^^^ (1 <<< v)) y.lm (keyL y.b))
            (clearIf KR (C ^^^ (1 <<< v)) y.rm (keyR y.b)) toks'
    else if tok == 1 || tok == 2 then
      match toks with
      | q :: toks =>
        match readList q toks with
        | some (ks, toks') =>
          if decide (P.length + q < p.T) && ((if tok == 1 then KL else KR) &&& maskOf ks ==
              (if tok == 1 then KL else KR)) then some toks' else none
        | none => none
      | [] => none
    else if tok == 7 then
      match toks with
      | q :: ts =>
        match readList q ts with
        | some (ls, r :: ts') =>
          match readList r ts' with
          | some (rs, tail) =>
            if decide (P.length + q + r < p.T) &&
              coverOK (maskOf ls) (maskOf rs) C k rest then some tail else none
          | none => none
        | _ => none
      | [] => none
    else if tok == 3 then
      match toks with
      | m :: toks =>
        match readTerms m toks with
        | some (ts, toks') => if farkasOK p.n p.L p.H p.s P ts then some toks' else none
        | none => none
      | [] => none
    else if tok == 6 then
      if C == 0 && decide (P.length < p.T) then some toks else none
    else if tok == 4 then
      match toks with
      | a :: b :: den :: m :: toks =>
        match readTerms m toks with
        | some (ts, toks') => if gapOK p.n p.L p.H p.s P a b (Int.ofNat den) ts then some toks' else none
        | none => none
      | _ => none
    else none

section CoverControls

private def shadowVertex (l r : Nat) : Vtx := ⟨⟨0,l,0,0,0,r⟩,0,0,0,0,0⟩
private def shadow : List Vtx :=
  [shadowVertex 0 0, shadowVertex 0 1, shadowVertex 0 2, shadowVertex 1 0, shadowVertex 2 0]

-- Each side has three keys, but a mixed cover of size two closes the branch.
example : dfs ⟨3,0,0,true⟩ [] 1 0 shadow [] 31 7 7 [7,1,0,1,0] = some [] := by decide

-- Omit one key, use a cover that only ties the target, and truncate the token.
example : dfs ⟨3,0,0,true⟩ [] 1 0 shadow [] 31 7 7 [7,1,0,0] = none := by decide
example : dfs ⟨2,0,0,true⟩ [] 1 0 shadow [] 31 7 7 [7,1,0,1,0] = none := by decide
example : dfs ⟨3,0,0,true⟩ [] 1 0 shadow [] 31 7 7 [7,1,0,1] = none := by decide

end CoverControls

def keysComplete (p : Prof) (keys : List (Nat × Nat)) : Bool :=
  (List.range p.L).all fun i => (List.range' p.L (p.H - p.L)).all fun u =>
    (p.s && u == p.H - 1) || keys.contains (i, u)

def digits : Nat → Nat → List Nat → List Nat
  | 0, _, tl => tl
  | f+1, c, tl => if c == 0 then tl else (c % 65536 - 1) :: digits f (c / 65536) tl

def decode : List Nat → List Nat
  | [] => []
  | c :: cs => digits 64 c (decode cs)

def blocksOf (p : Prof) (keys : List (Nat × Nat)) : List Block :=
  keys.flatMap fun k => blocksOfKey p.n p.H k.1 k.2

def blocksEq : List Vtx → List Block → Bool
  | [], [] => true
  | x :: xs, b :: bs => x.b == b && blocksEq xs bs
  | _, _ => false

/-- One upper vertex `d` at index `w` is accounted for in the masks of `y`. -/
def pairOK (y : Vtx) (w : Nat) (d : Block) : Bool :=
  ((y.adj.testBit w && y.kal.testBit (keyL d) && y.kar.testBit (keyR d)) || !compatB y.b d) &&
  (!Nat.beq (keyL d) (keyL y.b) || y.lm.testBit w) && (!Nat.beq (keyR d) (keyR y.b) || y.rm.testBit w)

def rowOK (y : Vtx) : Nat → List Vtx → Bool
  | _, [] => true
  | w, z :: zs => pairOK y w z.b && rowOK y (w+1) zs

def tableOK : Nat → List Vtx → Bool
  | _, [] => true
  | v, y :: ys => rowOK y (v+1) ys && tableOK (v+1) ys

/-- Check just the first `len` rows, still against their entire upper suffix. -/
def tablePrefixOK (k : Nat) : Nat → List Vtx → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | len + 1, y :: ys => rowOK y (k+1) ys && tablePrefixOK (k+1) len ys

theorem tableOK_of_prefix_drop (k len : Nat) (vs : List Vtx)
    (hp : tablePrefixOK k len vs = true)
    (hs : tableOK (k+len) (vs.drop len) = true) : tableOK k vs = true := by
  induction len generalizing k vs with
  | zero => simpa using hs
  | succ n ih =>
    cases vs with
    | nil => rfl
    | cons y ys =>
      have h := Bool.and_eq_true_iff.mp hp
      have hs' : tableOK ((k+1)+n) (ys.drop n) = true := by
        simpa only [List.drop_succ_cons, Nat.add_assoc, Nat.add_comm 1 n] using hs
      exact Bool.and_eq_true_iff.mpr ⟨h.1, ih (k+1) ys h.2 hs'⟩

/-- The vertex table is literal data; this checks its blocks and that its masks are wide enough. -/
def vtxsOK (p : Prof) (keys : List (Nat × Nat)) (vs : List Vtx) : Bool :=
  keysComplete p keys && blocksEq vs (blocksOf p keys) && tableOK 0 vs

/-- The root piece: the search from the full candidate set. -/
def rootOK (p : Prof) (vs : List Vtx) (subs : List St) (data : List Nat) : Bool :=
  (dfs p subs (vs.length + 1) 0 vs [] (2 ^ vs.length - 1)
     (maskOf (vs.map fun y => keyL y.b)) (maskOf (vs.map fun y => keyR y.b)) (decode data)).isSome

/-- Reuse the table's original indices while starting at a checked suffix. -/
def rootSuffixOK (p : Prof) (k : Nat) (vs : List Vtx) (subs : List St) (data : List Nat) : Bool :=
  let rest := vs.drop k
  (dfs p subs (vs.length + 1) k rest [] (maskOf (List.range' k rest.length))
     (maskOf (rest.map fun y => keyL y.b)) (maskOf (rest.map fun y => keyR y.b))
     (decode data)).isSome

/-- Piece `j` may refer only to earlier pieces. -/
def pieceOK (p : Prof) (vs : List Vtx) (subs : List St) (j : Nat) (data : List Nat) : Bool :=
  match subs[j]? with
  | some st => (dfs p (subs.take j) (vs.length + 1) st.k (vs.drop st.k) st.P st.C st.KL st.KR
      (decode data)).isSome
  | none => false

end KernelTree
