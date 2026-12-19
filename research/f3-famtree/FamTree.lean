import TreeDefs
set_option autoImplicit false
/-! Family masks as a Braun tree of small numbers.

`dfs` reads family `j` as `adjOf F W j`, which shifts the whole packed number `F`
(about `nf * W` bits) for every family a cover leaf names. `dfsT` reads the same
mask from a Braun tree `ft` instead. One literal check, `mtOK ft F W nf`, says the
tree holds exactly the packed masks, and then `dfsT` and `dfs` agree on every
input (`dfsT_eq`), so `pieceOKT` can stand in for `pieceOK` with no change to
`TreeSound`. -/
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

/-- Every family index below `nf` reads the packed mask. -/
def mtOK (ft : MT) (F W nf : Nat) : Bool :=
  (List.range nf).all fun j => Nat.beq ((ft.get j).getD 0) (adjOf F W j)

def famCoverT (ft : MT) (nf : Nat) : List Nat → Option Nat
  | [] => some 0
  | j :: js => bif Nat.blt j nf then (famCoverT ft nf js).map (Nat.lor ((ft.get j).getD 0)) else none

def dfsT (p : Prof) (vs : List Vtx) (vt : VT) (A W : Nat) (ft : MT) (nf : Nat) (subs : List St) : Nat → List Block → Nat →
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
            match dfsT p vs vt A W ft nf subs fuel (y.b :: P) (Nat.land C (adjOf A W v)) toks with
            | some toks' => dfsT p vs vt A W ft nf subs fuel P (Nat.xor C (Nat.shiftLeft 1 v)) toks'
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
          match famCoverT ft nf js with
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

def pieceOKT (p : Prof) (vs : List Vtx) (vt : VT) (A W : Nat) (ft : MT) (nf : Nat) (subs : List St) (j : Nat) (data : List Nat) : Bool :=
  match subs[j]? with
  | some st => (dfsT p vs vt A W ft nf (subs.take j) (vs.length + 1) st.P st.C (decode data)).isSome
  | none => false

theorem mtOK_spec {ft : MT} {F W nf : Nat} (h : mtOK ft F W nf = true) :
    ∀ j, j < nf → (ft.get j).getD 0 = adjOf F W j := by
  intro j hj
  simp only [mtOK, List.all_eq_true, List.mem_range] at h
  exact Nat.eq_of_beq_eq_true (h j hj)

theorem famCoverT_eq {ft : MT} {F W nf : Nat} (h : ∀ j, j < nf → (ft.get j).getD 0 = adjOf F W j) :
    ∀ js, famCoverT ft nf js = famCover F W nf js
  | [] => rfl
  | j :: js => by
    simp only [famCoverT, famCover, famCoverT_eq h js]
    cases hb : Nat.blt j nf
    · rfl
    · simp only [cond_true, h j (Nat.blt_eq.mp hb)]

theorem dfsT_eq {p : Prof} {vs : List Vtx} {vt : VT} {A W F nf : Nat} {ft : MT} {subs : List St}
    (h : ∀ j, j < nf → (ft.get j).getD 0 = adjOf F W j) :
    ∀ fuel P C toks, dfsT p vs vt A W ft nf subs fuel P C toks = dfs p vs vt A W F nf subs fuel P C toks := by
  intro fuel
  induction fuel with
  | zero => intro P C toks; simp only [dfsT, dfs]
  | succ fuel ih =>
    intro P C toks
    cases toks with
    | nil => simp only [dfsT, dfs]
    | cons tok toks =>
      simp only [dfsT, dfs, ih, famCoverT_eq h]
      -- the two sides differ only in their auxiliary matcher names
      rfl

theorem pieceOKT_eq {p : Prof} {vs : List Vtx} {vt : VT} {A W F nf : Nat} {ft : MT}
    (h : mtOK ft F W nf = true) (subs : List St) (j : Nat) (data : List Nat) :
    pieceOKT p vs vt A W ft nf subs j data = pieceOK p vs vt A W F nf subs j data := by
  unfold pieceOKT pieceOK
  simp only [dfsT_eq (mtOK_spec h)]
  rfl

/-- What a profile's `All` module needs from a piece checked with `pieceOKT`. -/
theorem pieceOK_of_T {p : Prof} {vs : List Vtx} {vt : VT} {A W F nf : Nat} {ft : MT}
    (h : mtOK ft F W nf = true) {subs : List St} {j : Nat} {data : List Nat}
    (ok : pieceOKT p vs vt A W ft nf subs j data = true) :
    pieceOK p vs vt A W F nf subs j data = true := by
  rwa [← pieceOKT_eq h]

-- Smoke test on a two-family table.
example : mtOK (.node (.node .nil 5 .nil) 3 .nil) (3 + 5 * 2 ^ 4) 4 2 = true := by decide +kernel

end KernelTree

#print axioms KernelTree.pieceOK_of_T
