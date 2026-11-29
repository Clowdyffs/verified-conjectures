"""Emit shortest-path witnesses for Lean; Lean recomputes the gate inequalities."""
from pathlib import Path
from math import comb
from potentials import published, words, convolution, mixed_pair

def distances(edges):
    d=[0]*27
    for _ in range(27):
        for j,c in enumerate(edges):
            a,b=j//3,j%27
            d[b]=min(d[b],d[a]+c)
    if any(d[j%27] > d[j//3]+c for j,c in enumerate(edges)):
        raise ArithmeticError("negative cycle")
    return d

def witnesses(rule, a, b):
    scale=432 if rule=='NAND' else 38
    w=[(int(scale*(10*u+a*v)), int(scale*(10*u+b*v))) for u,v in published(rule)]
    tables = [[] for _ in range(10)]
    for i,s in enumerate(words(4)):
        old=convolution(w[i//3],[10**6*comb(6,k) for k in range(7)])
        lower=[c-10*scale*(s[0]==2) for c in w[i//3]]
        for j,t in enumerate(words(3)):
            term=w[j]
            for h,y in enumerate(t):
                term=convolution(term,mixed_pair(rule,*s[h:h+2],a,b,10)[y])
            old=[x-y for x,y in zip(old,term)]
        if s[0] == 2:
            old[2 if a == 0 else 0] -= 1
        for row,x in zip(tables,old+lower):
            row.append(x)
    return [list(zip(*(distances(g) for g in data))) for data in (tables[:8],tables[8:])]

def main():
    out=['module','public import Conjectures.GridBroadcasting.Local','@[expose] public section',
         'namespace GridBroadcasting.Local','',
         '/-- Integer vertex polynomials for coboundary bounds. Verified by Certificate.lean. -/',
         'def vertexData : Rule → Band → Bool → List P']
    for rule in ['NAND','IMP']:
        for band,a,b in [('low',0,1),('high',1,5)]:
            for flag,rows in zip(('true','false'),witnesses(rule,a,b)):
                xs=',\n      '.join(str(list(v)) for v in rows)
                out.append(f'  | .{rule.lower()}, .{band}, {flag} => [\n      {xs}]')
    out += ['','end GridBroadcasting.Local','']
    path=Path(__file__).resolve().parents[2]/'lean/Conjectures/GridBroadcasting/VertexData.lean'
    if path.read_text() != '\n'.join(out):
        raise SystemExit('Lean vertex data differ from reconstructed shortest-path witnesses')
    print('Python: both strict drift bands and the Lean vertex data agree for NAND and IMP.')
if __name__=='__main__':main()
