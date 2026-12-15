"""Generate a finite, kernel-checkable exact-window proof.
The generator is not trusted: Lean checks the data, inverse tables, and
the arithmetic coverage. No native_decide.
"""
from pathlib import Path
from local_window import X,N,S,certificates

G,out,inside=certificates()

def lookup(items,var):
    # Balanced decision tree on a finite sparse mapping; exact-key leaf
    # checks prevent unintended default assignments.
    if not items:return '0'
    if len(items)==1:
        k,v=items[0];return f'(if {var} = {k} then {v} else 0)'
    m=len(items)//2;k=items[m][0]
    return f'(if {var} < {k} then {lookup(items[:m],var)} else {lookup(items[m:],var)})'
def finset(s):return '{'+','.join(map(str,sorted(s)))+'}'
def table(f):return lookup(sorted(f.items()),'a')
def inv(f):return table({v:k for k,v in f.items()})
def family(F,inverse=False):
    return ''.join(f'if d = {d} then {inv(f) if inverse else table(f)} else ' for d,f in sorted(F.items()))+'0'

code=f"""import CircuitCore
namespace Erdos650Circuit.Lemm

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def origin : ℕ := {X}
def N : ℕ := {N}
def C : Finset ℕ := {finset(S)}
def G : Finset ℕ := {finset(G)}
def out (a : ℕ) : ℕ := {table(out)}
def outInv (a : ℕ) : ℕ := {inv(out)}
def inside (d a : ℕ) : ℕ := {family(inside)}
def insideInv (d a : ℕ) : ℕ := {family(inside,True)}

theorem card_gap : C.card=G.card+1 := by decide

theorem seed_data : ∀ a∈C, 0<a ∧ 3*N≤a-origin%a+3*a ∧
    a-origin%a∈G ∧ a-origin%a+a∈G ∧ a-origin%a+2*a∈G := by decide

theorem seed_cover : ∀ a∈C, ∀ p, Legal origin N a p → p∈G := by
  intro a ha p hp
  obtain ⟨hpos,hfour,h0,h1,h2⟩ := seed_data a ha
  rcases three_offsets hpos hp.1 hp.2.1 hp.2.2 hfour with h|h|h
  · rw [h]; exact h0
  · rw [h]; exact h1
  · rw [h]; exact h2

theorem outside_data : ∀ a∈Finset.Icc 1 N \\ C,
    Legal origin N a (out a) ∧ out a∉G ∧ outInv (out a)=a := by decide

theorem inside_data : ∀ d∈C, ∀ a∈C.erase d,
    Legal origin N a (inside d a) ∧ inside d a∈G ∧ insideInv d (inside d a)=a := by decide

theorem exact_window (A : Finset ℕ) (hA : A⊆Finset.Icc 1 N) :
    Matchable origin N A ↔ ¬ C⊆A := by
  apply only_circuit hA card_gap seed_cover
  · refine ⟨out,injOn_of_left_inverse out outInv (fun a ha => (outside_data a ha).2.2),?_⟩
    intro a ha
    exact ⟨(outside_data a ha).1,(outside_data a ha).2.1⟩
  · intro d hd
    refine ⟨inside d,injOn_of_left_inverse (inside d) (insideInv d) (fun a ha => (inside_data d hd a ha).2.2),?_⟩
    intro a ha
    exact ⟨(inside_data d hd a ha).1,(inside_data d hd a ha).2.1⟩

#print axioms exact_window
end Erdos650Circuit.Lemm
"""
Path('LemmWindow.lean').write_text(code)
print('generated',len(code),'characters')
