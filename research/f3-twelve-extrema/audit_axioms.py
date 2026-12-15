import re, sys
from pathlib import Path
NAMES = {"Erdos650Twelve."+n for n in """strip_capacity low_predecessor high_successor low_row_image low_row_card high_col_image high_col_card midpoint_strips saturated_left_minimum saturated_right_maximum crossed_reflections saturated_left_capacity saturated_right_capacity asymmetric_twelve_impossible two_rows_capacity two_cols_capacity balanced_twelve_impossible""".split()}
ALLOWED = {"propext","Classical.choice","Quot.sound"}
def check(s):
    reports=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    names=[name for name,_ in reports]
    if set(names)!=NAMES or len(names)!=len(NAMES):
        raise ValueError(("missing or duplicate reports",NAMES-set(names),names))
    for name,ax in reports:
        if not {a.strip() for a in ax.split(",") if a.strip()}<=ALLOWED:
            raise ValueError(("nonstandard axioms",name,ax))
s=Path(sys.argv[1]).read_text()
check(s)
for bad in [s.replace(next(iter(NAMES)),"missing"),s+"\n'Erdos650Twelve.strip_capacity' depends on axioms: [sorryAx]\n",s.replace("propext","customAxiom",1)]:
    try: check(bad)
    except ValueError: pass
    else: raise SystemExit("audit negative control accepted")
print("PASS: 17 exact named reports; standard axioms only; negative controls rejected")
