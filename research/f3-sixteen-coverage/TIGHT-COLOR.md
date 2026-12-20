# Tight-color pivot for the Hall packet forest

Let P be the rows already selected, U the remaining candidates, and T
the target row count. Suppose U is colored with c classes. For any two
compatible rows of the same color, Lean requires a checked clash. When
|P| + c <= T, a clash-free completion uses every color: its remaining
rows inject into Fin c and there are at least c of them. Consequently
it suffices to branch over one class, preferably the smallest.

TightColorCoverage.lean proves this rule, its recursive composition with
existing Refute certificates, and the same first-failure conclusion from
a complete TightForest. The forest and root pool coverage remain unproved.
Extra exclusions from a child candidate set still need proofs; the
exploratory C++ graph does not supply those proofs.

Exact A/B on all 37 profiles with 14 mark ranks (the 15-label rung):

    g++ -Wall -Wextra -Werror -O3 -std=c++17 outer_tree_ab.cpp -o tree
    ./tree --outer --signs --14
    ./tree --outer --signs --14 --tight-color

Nodes: 1,001,420 -> 752,754 (24.83% fewer); zero unresolved leaves in both.
The new traversal used 402,749 tight pivots and 520,501 pivot children.
This is not kernel-checked coverage or a 16-label timing estimate.
The --14 flag counts mark ranks, not labels. Lean 4.33.1 replay used
--trust=0 and -DwarningAsError=true; the audits use only standard axioms.
