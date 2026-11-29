from pathlib import Path
from full_boundary import WORD
WEIGHTS=(89470976,338229968,22904574912,22904574912,6036756379929)
def stages(same):
 n=len(WORD);steps=[]
 def vertex(i,s):return 0 if i==n-1 and s==int(not same) else 2*i+s
 for i,a in enumerate(WORD):
  x,y=vertex(i,0),vertex(i,1);c=2*n+a
  if i:
   p,q=(vertex(i-1,s) for s in [0,1]);u,v=(p,x),(q,y)
   steps.append(list(zip((4096,64,64,1),[[],[u],[v],[u,v]])))
  steps.append(list(zip(WEIGHTS,[[],[(x,y)],[(x,c)],[(y,c)],[(x,c),(y,c)]])))
 names=[list(dict.fromkeys(v for _,es in step for e in es for v in e)) for step in steps]
 last={x:i for i,vs in enumerate(names) for x in vs};live=[];ops=[]
 for i,(vs,step) in enumerate(zip(names,steps)):
  allv=list(dict.fromkeys(live+vs))
  keep=[j for j,x in enumerate(allv) if last[x]>i]
  op=[(z,[(allv.index(u),allv.index(v)) for u,v in es]) for z,es in step]
  ops.append((live.copy(),allv,keep,step,op));live=[allv[j] for j in keep]
 return ops
def tables(ops):
 states=[()];rows=[]
 for old,vs,keep,_,menu in ops:
  nxt={};row=[]
  for state in states:
   p=state+tuple(range(len(old),len(vs)));targets=[]
   for _,es in menu:
    l=p
    for u,v in es:
     a,b=l[u],l[v]
     if a==b:break
     l=[a if x==b else x for x in l]
    else:
     v=[l[j] for j in keep];key=tuple(v.index(x) for x in v)
     targets.append(1+nxt.setdefault(key,len(nxt)));continue
    targets.append(0)
   row.append((sum(x<<(4*j) for j,x in enumerate(state)),targets))
  rows.append(row);states=list(nxt)
 cert=[[(0,1,[])]]
 for row,op in reversed(list(zip(rows,ops))):
  after=cert[-1];w=[z for z,_ in op[-1]]
  cert.append([(s,sum(z*after[i-1][1] for z,i in zip(w,tr) if i),tr) for s,tr in row])
 return cert[::-1]

def combine(names):
    if len(names) == 1:
        return names[0]
    n = len(names)//2
    return f'(Certificate.combine {combine(names[:n])} {combine(names[n:])})'


def ml(menu):
    return '['+','.join(f'({w},[{",".join(f"({a},{b})" for a,b in es)}])' for w,es in menu)+']'


def generate(same, dest):
    side = 'Same' if same else 'Cross'
    prefix = 'Conjectures.AyyerLinussonRavichandran'
    sub = dest/side
    sub.mkdir(exist_ok=True, parents=True)
    ops=stages(same); rows=tables(ops)
    for i,row in reversed(list(enumerate(rows))):
        imp = prefix+'.FullCore' if i==len(ops) else f'{prefix}.FullCertificate.{side}.S{i+1}'
        lines=[f'import {imp}', '', f'namespace ArborealBunkbed.FullCertificate.{side}',
               'open WeightedMenu Alternate', 'set_option maxRecDepth 16000',
               'set_option maxHeartbeats 4000000', '']
        vb = max(v.bit_length() for _,v,_ in row)
        width = 44 + 60 + vb
        packed = []
        for key,v,links in row:
            assert key < 2**44 and max(links,default=0)<4096 and len(links)<=5
            targets=sum(x<<(12*j) for j,x in enumerate(links))
            packed.append(key + (targets<<44) + (v<<104))
        pages=[sum(z<<(width*k) for k,z in enumerate(packed[j:j+8])) for j in range(0,len(packed),8)]
        lines.append(f'private def pages{i} : Array Nat := #[\n'+',\n'.join(map(hex,pages))+']')
        lines.append(f'def r{i} (j : Nat) : WeightedMenu.Entry :=\n'
                     f'  let z := pages{i}[j/8]! >>> ({width}*(j%8))\n'
                     f'  ⟨z%2^44, (z >>> 104)%2^{vb}, (z >>> 44)%2^60⟩')
        lv=ops[i][0] if i<len(ops) else []
        lines.append(f'def b{i} : List Nat := {lv}')
        if i==len(ops):
            lines += [f'def ps{i} : List Menu := []',
                      f'theorem g{i} : ∀ j < 1, WeightedMenu.raw ps{i} (reference b{i} (r{i} j).key) = (r{i} j).value := by',
                      '  intro j hj\n  have e : j=0 := by omega\n  subst j\n  rfl']
        else:
            menu=ml(ops[i][3]); n=len(row); m=len(rows[i+1])
            lines += [f'def m{i} : Menu := {menu}', f'def ps{i} := m{i} :: ps{i+1}']
            func=f'(WeightedMenu.check m{i} b{i} b{i+1} r{i} r{i+1} {m})'
            names=[]
            for j in range(0,n,8):
                k=min(8,n-j); nm=f'v{i}_{j}';names.append(nm)
                lines.append(f'private theorem {nm} : ∀ j, {j} ≤ j → j < {j+k} → {func} j = true :=\n'
                             f'  Certificate.checks_sound (a := {j}) (n := {k}) (by decide +kernel)')
            lines.append(f'theorem g{i} : ∀ j < {n}, WeightedMenu.raw ps{i} (reference b{i} (r{i} j).key) = (r{i} j).value :=\n'
                         f'  WeightedMenu.sound_step (by decide +kernel) (by decide +kernel) r{i} r{i+1} {n} {m}\n'
                         f'    (fun j hj ↦ {combine(names)} j (Nat.zero_le j) hj) g{i+1}')
        if i==0:
            b=str(same).lower()
            lines += [f'theorem count_eq : WeightedMenu.raw (FullCore.stages {b}) id = {row[0][1]} := by',
                      f'  rw [show FullCore.stages {b} = ps0 by decide +kernel]',
                      '  refine (WeightedMenu.raw_congr (g := reference b0 (r0 0).key) ?_).trans (g0 0 (by decide))',
                      '  intro x _ y _; simp [b0,reference]']
        lines += [f'end ArborealBunkbed.FullCertificate.{side}', '']
        (sub/f'S{i}.lean').write_text('\n'.join(lines))
    return rows[0][0][1]


if __name__=='__main__':
    target=Path(__file__).resolve().parents[2]/'lean/Conjectures/AyyerLinussonRavichandran/FullCertificate'
    for same in (True,False):
        print(same,generate(same,target))
