#!/usr/bin/env python3
"""Split the literal families of an already generated table-sharded Base."""
import argparse
import ast
from pathlib import Path
import re

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("profile",type=Path)
parser.add_argument("--rows",type=int,default=128)
args=parser.parse_args()
d=args.profile
name=d.name
if not re.fullmatch(r"P\d+_\d+_\d+_[01]",name) or args.rows<1:
    parser.error("expected a generated profile directory and positive --rows")
base=d/"Base.lean"
modules=d/"modules.txt"
lines=base.read_text().splitlines()
defs={line.split()[1]: line for line in lines
      if re.match(r"def (F|nf|fams) :",line)}
header=f"set_option maxRecDepth 100000\nnamespace {name}\nopen KernelTree\n"
data=f"import {name}.FamilyData"
if data in lines:
    if set(defs)!={"fams"}:
        parser.error("expected only fams in data-only Base.lean")
    data_defs={line.split()[1]: line for line in (d/"FamilyData.lean").read_text().splitlines()
               if re.match(r"def (F|nf) :",line)}
    if set(data_defs)!={"F","nf"}:
        parser.error("expected F and nf in FamilyData.lean")
    defs.update(data_defs)
elif set(defs)=={"F","nf","fams"} and f"import {name}.TableData" in lines:
    (d/"FamilyData.lean").write_text(
        f"import {name}.TableData\n{header}"+defs["F"]+"\n"+defs["nf"]+f"\nend {name}\n"
    )
else:
    parser.error("expected unmodified generated Base.lean")
fams=ast.literal_eval(defs["fams"].split(":=",1)[1].strip())
if int(defs["nf"].split(":=",1)[1]) != len(fams):
    parser.error("family count mismatch")
if sum(line.startswith("theorem fok :") for line in lines)!=1:
    parser.error("expected exactly one original family check")
slices=[]
for i,st in enumerate(range(0,len(fams),args.rows)):
    block=fams[st:st+args.rows]
    key=f"FamRows{i}"
    (d/(key+".lean")).write_text(
        f"import {name}.FamilyData\n{header}"
        f"def famRows{i} : List (List Nat) := {str(block)}\n"
        f"theorem famLen{i} : famRows{i}.length = {len(block)} := by rfl\n"
        f"theorem famCheck{i} : famOK A W F {st} famRows{i} = true := by decide +kernel\n"
        f"end {name}\n")
    slices.append((i,st,key))

imports=([data] if data not in lines else [])+["import FamilyShards"]+[f"import {name}.{key}" for _,_,key in slices]
n=len(slices)
decls=[f"def famTail{n} : List (List Nat) := []"]
for i,_,_ in reversed(slices):
    decls.append(f"def famTail{i} : List (List Nat) := famRows{i} ++ famTail{i+1}")
decls.append("def fams : List (List Nat) := famTail0")
proof=[f"theorem famTailOK{n} : famOK A W F {len(fams)} famTail{n} = true := by rfl"]
for i,st,_ in reversed(slices):
    proof.extend([
        f"theorem famTailOK{i} : famOK A W F {st} famTail{i} = true := by",
        f"  refine famOK_of_append A W F {st} _ _ famCheck{i} ?_",
        f"  simpa only [famLen{i}, Nat.reduceAdd] using famTailOK{i+1}",
    ])
simplifiers=", ".join(["fams","nf","List.length_append","List.length_nil","Nat.reduceAdd"]
                      +[f"famTail{i}" for i in range(n+1)]+[f"famLen{i}" for i in range(n)])
proof.extend(["theorem fok : famsOK A W F nf fams = true := by",
              f"  refine famsOK_of_slices A W F nf fams ?_ famTailOK0",
              f"  simp only [{simplifiers}]",
              "  decide"])
edited=[]
for line in lines:
    if line in defs.values():
        if line==defs["fams"]:
            edited.extend(decls)
        continue
    if line.startswith("theorem fok :"):
        edited.extend(proof)
    else:
        edited.append(line)
base.write_text("\n".join(imports+edited)+"\n")
mods=modules.read_text().splitlines()
index=mods.index(f"{name}/Base")
mods[index:index]=([f"{name}/FamilyData"] if f"{name}/FamilyData" not in mods else [])+[f"{name}/{key}" for _,_,key in slices]
modules.write_text("\n".join(mods)+"\n")
