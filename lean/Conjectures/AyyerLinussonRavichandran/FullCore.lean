import Conjectures.AyyerLinussonRavichandran.WeightedMenu
import Conjectures.AyyerLinussonRavichandranAlternate.Word

namespace ArborealBunkbed.FullCore
open WeightedMenu Construction

def port (same : Bool) (i s : Nat) : Nat :=
  if i = 20 ∧ s = (if same then 0 else 1) then 0 else 2*i+s

def spoke (x y c : Nat) : Menu :=
  [(89470976,[]),(338229968,[(x,y)]),(22904574912,[(x,c)]),
   (22904574912,[(y,c)]),(6036756379929,[(x,c),(y,c)])]

def path (a x b y : Nat) : Menu :=
  [(4096,[]),(64,[(a,x)]),(64,[(b,y)]),(1,[(a,x),(b,y)])]

def stages (same : Bool) : List Menu :=
  (List.finRange 21).flatMap fun (i : Fin 21) ↦
    let x := port same i 0
    let y := port same i 1
    (if 0 < i.val then [path (port same (i.val-1) 0) x (port same (i.val-1) 1) y] else []) ++
      [spoke x y (42+word[i].val)]

end ArborealBunkbed.FullCore
