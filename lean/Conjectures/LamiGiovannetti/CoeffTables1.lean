module
public import Conjectures.LamiGiovannetti.CoeffTables0
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def p35 : Coeff 4 := [[[[],(powerTerm 1 (-40))]],[[(powerTerm 1 (2))],[(powerTerm 0 (40))]]]
def p36 : Coeff 4 := [[[(powerTerm 2 (-20))],[(powerTerm 1 (-400))]],[[[],(powerTerm 0 (1))]]]
def p37 : Coeff 4 := [[[(powerTerm 2 (-40))],[(powerTerm 1 (-800))]],[[[],(powerTerm 0 (2))]]]
def p38 : Coeff 4 := [[[[],(powerTerm 1 (20))]],[[(powerTerm 1 (1))],[(powerTerm 0 (20))]]]
def p39 : Coeff 4 := [[[[],(powerTerm 1 (40))]],[[(powerTerm 1 (2))],[(powerTerm 0 (40))]]]
def p40 : Coeff 4 := [[[(powerTerm 2 (1)),[],(powerTerm 0 (1))],[(powerTerm 1 (40))],[(powerTerm 0 (400))]]]
def p41 : Coeff 4 := [[[(powerTerm 2 (2)),[],(powerTerm 0 (2))],[(powerTerm 1 (80))],[(powerTerm 0 (800))]]]
def p42 : Coeff 4 := [[[(powerTerm 2 (399)),[],(powerTerm 0 (-1))],[(powerTerm 1 (-40))],[(powerTerm 0 (-400))]],[],[[(powerTerm 0 (1))]]]
def p43 : Coeff 4 := [[[(powerTerm 0 (33))]]]
def p44 : Coeff 4 := [[[(powerTerm 2 (13233)),[],(powerTerm 0 (33))],[(powerTerm 1 (1320))],[(powerTerm 0 (13200))]],[],[[(powerTerm 0 (33))]]]
def p45 : Coeff 4 := [[[(powerTerm 0 (26))]]]
def p46 : Coeff 4 := [[[(powerTerm 2 (10374)),[],(powerTerm 0 (26))],[(powerTerm 1 (-1040))],[(powerTerm 0 (-10400))]],[],[[(powerTerm 0 (-26))]]]
def p47 : Coeff 4 := []
def p48 : Coeff 4 := [[[(powerTerm 0 (19))]]]
def p49 : Coeff 4 := [[[[],(powerTerm 1 (38))],[[],(powerTerm 0 (760))]],[[(powerTerm 1 (-760))]]]
def p50 : Coeff 4 := [[[(powerTerm 0 (17))]]]
def p51 : Coeff 4 := [[[(powerTerm 2 (680))],[(powerTerm 1 (13600))]],[[[],(powerTerm 0 (34))]]]
def p52 : Coeff 4 := [[[[],(powerTerm 1 (52))],[[],(powerTerm 0 (1040))]],[[(powerTerm 1 (1040))]]]
def p53 : Coeff 4 := [[[(powerTerm 2 (7619)),[],(powerTerm 0 (-19))],[(powerTerm 1 (760))],[(powerTerm 0 (7600))]],[],[[(powerTerm 0 (-19))]]]
def p54 : Coeff 4 := [[[[],(powerTerm 1 (-680))]],[[(powerTerm 1 (34))],[(powerTerm 0 (680))]]]
def p55 : Coeff 4 := [[[(powerTerm 2 (-1040))],[(powerTerm 1 (-20800))]],[[[],(powerTerm 0 (52))]]]
def p56 : Coeff 4 := [[[[],(powerTerm 1 (760))]],[[(powerTerm 1 (38))],[(powerTerm 0 (760))]]]
def p57 : Coeff 4 := [[[(powerTerm 2 (6783)),[],(powerTerm 0 (-17))],[(powerTerm 1 (-680))],[(powerTerm 0 (-6800))]],[],[[(powerTerm 0 (17))]]]
def p58 : Coeff 4 := [[[(powerTerm 2 (798)),[],(powerTerm 0 (2))],[(powerTerm 1 (-80))],[(powerTerm 0 (-800))]],[],[[(powerTerm 0 (-2))]]]
def p59 : Coeff 4 := [[[(powerTerm 0 (9))]]]
def p60 : Coeff 4 := [[[(powerTerm 2 (360))],[(powerTerm 1 (7200))]],[[[],(powerTerm 0 (18))]]]
def p61 : Coeff 4 := [[[(powerTerm 2 (1158)),[],(powerTerm 0 (2))],[(powerTerm 1 (7120))],[(powerTerm 0 (-800))]],[[[],(powerTerm 0 (18))]],[[(powerTerm 0 (-2))]]]
def p62 : Coeff 4 := [[[[],(powerTerm 1 (4))],[[],(powerTerm 0 (80))]],[[(powerTerm 1 (80))]]]
def p63 : Coeff 4 := [[[[],(powerTerm 1 (-360))]],[[(powerTerm 1 (18))],[(powerTerm 0 (360))]]]
def p64 : Coeff 4 := [[[[],(powerTerm 1 (-356))],[[],(powerTerm 0 (80))]],[[(powerTerm 1 (98))],[(powerTerm 0 (360))]]]
def p65 : Coeff 4 := [[[(powerTerm 2 (-80))],[(powerTerm 1 (-1600))]],[[[],(powerTerm 0 (4))]]]
def p66 : Coeff 4 := [[[(powerTerm 2 (3591)),[],(powerTerm 0 (-9))],[(powerTerm 1 (-360))],[(powerTerm 0 (-3600))]],[],[[(powerTerm 0 (9))]]]
def p67 : Coeff 4 := [[[(powerTerm 2 (3511)),[],(powerTerm 0 (-9))],[(powerTerm 1 (-1960))],[(powerTerm 0 (-3600))]],[[[],(powerTerm 0 (4))]],[[(powerTerm 0 (9))]]]
def p68 : Coeff 4 := [[[(powerTerm 2 (436689)),[],(powerTerm 0 (1089))],[(powerTerm 1 (43560))],[(powerTerm 0 (435600))]],[],[[(powerTerm 0 (1089))]]]
def p69 : Coeff 4 := [[[(powerTerm 2 (269724)),[],(powerTerm 0 (676))],[(powerTerm 1 (-27040))],[(powerTerm 0 (-270400))]],[],[[(powerTerm 0 (-676))]]]
end LamiGiovannetti.Expansion
