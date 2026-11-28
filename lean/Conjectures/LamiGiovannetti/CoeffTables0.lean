module
public import Conjectures.LamiGiovannetti.Reflection
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def powerTerm (k : Nat) (c : Int) : List Int := List.replicate k 0 ++ [c]
def p0 : Coeff 4 := [[[(powerTerm 1 (1))]]]
def p1 : Coeff 4 := [[[[],(powerTerm 0 (1))]]]
def p2 : Coeff 4 := [[[],[(powerTerm 0 (1))]]]
def p3 : Coeff 4 := [[],[[(powerTerm 0 (1))]]]
def p4 : Coeff 4 := [[[(powerTerm 0 (20))]]]
def p5 : Coeff 4 := [[[(powerTerm 1 (20))]]]
def p6 : Coeff 4 := [[[],[(powerTerm 0 (20))]]]
def p7 : Coeff 4 := [[[(powerTerm 1 (1))],[(powerTerm 0 (20))]]]
def p8 : Coeff 4 := [[[(powerTerm 2 (400))]]]
def p9 : Coeff 4 := [[[[],[],(powerTerm 0 (1))]]]
def p10 : Coeff 4 := [[[(powerTerm 2 (400)),[],(powerTerm 0 (1))]]]
def p11 : Coeff 4 := [[[(powerTerm 2 (1))],[(powerTerm 1 (40))],[(powerTerm 0 (400))]]]
def p12 : Coeff 4 := [[[(powerTerm 2 (401)),[],(powerTerm 0 (1))],[(powerTerm 1 (40))],[(powerTerm 0 (400))]]]
def p13 : Coeff 4 := [[],[],[[(powerTerm 0 (1))]]]
def p14 : Coeff 4 := [[[(powerTerm 2 (401)),[],(powerTerm 0 (1))],[(powerTerm 1 (40))],[(powerTerm 0 (400))]],[],[[(powerTerm 0 (1))]]]
def p15 : Coeff 4 := [[[(powerTerm 2 (1))],[(powerTerm 1 (40))],[(powerTerm 0 (400))]],[],[[(powerTerm 0 (1))]]]
def p16 : Coeff 4 := [[[(powerTerm 0 (2))]]]
def p17 : Coeff 4 := [[[(powerTerm 2 (2))],[(powerTerm 1 (80))],[(powerTerm 0 (800))]],[],[[(powerTerm 0 (2))]]]
def p18 : Coeff 4 := [[[(powerTerm 2 (399)),[],(powerTerm 0 (1))],[(powerTerm 1 (-40))],[(powerTerm 0 (-400))]],[],[[(powerTerm 0 (-1))]]]
def p19 : Coeff 4 := [[[[],(powerTerm 1 (1))],[[],(powerTerm 0 (20))]]]
def p20 : Coeff 4 := [[],[[(powerTerm 1 (20))]]]
def p21 : Coeff 4 := [[[[],(powerTerm 1 (1))],[[],(powerTerm 0 (20))]],[[(powerTerm 1 (-20))]]]
def p22 : Coeff 4 := [[[[],(powerTerm 1 (2))],[[],(powerTerm 0 (40))]],[[(powerTerm 1 (-40))]]]
def p23 : Coeff 4 := [[],[[[],(powerTerm 0 (1))]]]
def p24 : Coeff 4 := [[[(powerTerm 2 (20))],[(powerTerm 1 (400))]]]
def p25 : Coeff 4 := [[[(powerTerm 2 (20))],[(powerTerm 1 (400))]],[[[],(powerTerm 0 (1))]]]
def p26 : Coeff 4 := [[[(powerTerm 2 (40))],[(powerTerm 1 (800))]],[[[],(powerTerm 0 (2))]]]
def p27 : Coeff 4 := [[[[],(powerTerm 1 (1))],[[],(powerTerm 0 (20))]],[[(powerTerm 1 (20))]]]
def p28 : Coeff 4 := [[[[],(powerTerm 1 (2))],[[],(powerTerm 0 (40))]],[[(powerTerm 1 (40))]]]
def p29 : Coeff 4 := [[[[],[],(powerTerm 0 (1))]],[],[[(powerTerm 0 (1))]]]
def p30 : Coeff 4 := [[[[],[],(powerTerm 0 (2))]],[],[[(powerTerm 0 (2))]]]
def p31 : Coeff 4 := [[[(powerTerm 2 (401)),[],(powerTerm 0 (-1))],[(powerTerm 1 (40))],[(powerTerm 0 (400))]],[],[[(powerTerm 0 (-1))]]]
def p32 : Coeff 4 := [[],[[(powerTerm 1 (1))],[(powerTerm 0 (20))]]]
def p33 : Coeff 4 := [[[[],(powerTerm 1 (20))]]]
def p34 : Coeff 4 := [[[[],(powerTerm 1 (-20))]],[[(powerTerm 1 (1))],[(powerTerm 0 (20))]]]
end LamiGiovannetti.Expansion
