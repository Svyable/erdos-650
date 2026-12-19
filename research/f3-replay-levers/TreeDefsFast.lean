import TreeDefs
set_option autoImplicit false
/-! Timing-only variant of the kernel tree checker, for the replay benchmark.
Branches read the vertex's own mask from `vt` and family covers read small masks
from a Braun tree, instead of shifting the packed `A` and `F` numbers.
Nothing here is linked to `TreeSound`; it proves nothing about the profile. -/
namespace KernelTree

inductive MT where
  | nil : MT
  | node : MT → Nat → MT → MT

def MT.get : MT → Nat → Option Nat
  | .nil, _ => none
  | .node l y r, i =>
    bif Nat.beq i 0 then some y
    else bif Nat.beq (Nat.mod (Nat.sub i 1) 2) 0 then l.get (Nat.div (Nat.sub i 1) 2)
    else r.get (Nat.div (Nat.sub i 1) 2)

def famCoverF (ft : MT) (nf : Nat) : List Nat → Option Nat
  | [] => some 0
  | j :: js => bif Nat.blt j nf then match ft.get j with
    | some m => (famCoverF ft nf js).map (Nat.lor m)
    | none => none
  else none

def dfsF (p : Prof) (vs : List Vtx) (vt : VT) (ft : MT) (nf : Nat) (subs : List St) : Nat → List Block → Nat →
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
            match dfsF p vs vt ft nf subs fuel (y.b :: P) (Nat.land C y.adj) toks with
            | some toks' => dfsF p vs vt ft nf subs fuel P (Nat.xor C (Nat.shiftLeft 1 v)) toks'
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
          match famCoverF ft nf js with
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


def pieceOKF (p : Prof) (vs : List Vtx) (vt : VT) (ft : MT) (nf : Nat) (subs : List St) (j : Nat) (data : List Nat) : Bool :=
  match subs[j]? with
  | some st => (dfsF p vs vt ft nf (subs.take j) (vs.length + 1) st.P st.C (decode data)).isSome
  | none => false

end KernelTree
