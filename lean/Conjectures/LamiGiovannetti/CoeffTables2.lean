module
public import Conjectures.LamiGiovannetti.CoeffTables1
public import Conjectures.LamiGiovannetti.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace LamiGiovannetti.Expansion
open Reflection
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def p70 : Coeff 4 := [[[[],(powerTerm 1 (988))],[[],(powerTerm 0 (19760))]],[[(powerTerm 1 (-19760))]]]
def p71 : Coeff 4 := [[[(powerTerm 2 (17680))],[(powerTerm 1 (353600))]],[[[],(powerTerm 0 (884))]]]
def p72 : Coeff 4 := [[[[],(powerTerm 1 (988))],[[],(powerTerm 0 (19760))]],[[(powerTerm 1 (19760))]]]
def p73 : Coeff 4 := [[[(powerTerm 2 (144761)),[],(powerTerm 0 (-361))],[(powerTerm 1 (14440))],[(powerTerm 0 (144400))]],[],[[(powerTerm 0 (-361))]]]
def p74 : Coeff 4 := [[[[],(powerTerm 1 (-12920))]],[[(powerTerm 1 (646))],[(powerTerm 0 (12920))]]]
def p75 : Coeff 4 := [[[(powerTerm 2 (-17680))],[(powerTerm 1 (-353600))]],[[[],(powerTerm 0 (884))]]]
def p76 : Coeff 4 := [[[[],(powerTerm 1 (12920))]],[[(powerTerm 1 (646))],[(powerTerm 0 (12920))]]]
def p77 : Coeff 4 := [[[(powerTerm 2 (115311)),[],(powerTerm 0 (-289))],[(powerTerm 1 (-11560))],[(powerTerm 0 (-115600))]],[],[[(powerTerm 0 (289))]]]
def p78 : Coeff 4 := [[[(powerTerm 2 (30108)),[],(powerTerm 0 (52))],[(powerTerm 1 (185120))],[(powerTerm 0 (-20800))]],[[[],(powerTerm 0 (468))]],[[(powerTerm 0 (-52))]]]
def p79 : Coeff 4 := [[[(powerTerm 2 (26466)),[],(powerTerm 0 (66))],[(powerTerm 1 (2640))],[(powerTerm 0 (26400))]],[],[[(powerTerm 0 (66))]]]
def p80 : Coeff 4 := [[[(powerTerm 2 (56574)),[],(powerTerm 0 (118))],[(powerTerm 1 (187760))],[(powerTerm 0 (5600))]],[[[],(powerTerm 0 (468))]],[[(powerTerm 0 (14))]]]
def p81 : Coeff 4 := [[[[],(powerTerm 1 (-6764))],[[],(powerTerm 0 (1520))]],[[(powerTerm 1 (1862))],[(powerTerm 0 (6840))]]]
def p82 : Coeff 4 := [[[(powerTerm 2 (59687)),[],(powerTerm 0 (-153))],[(powerTerm 1 (-33320))],[(powerTerm 0 (-61200))]],[[[],(powerTerm 0 (68))]],[[(powerTerm 0 (153))]]]
def p83 : Coeff 4 := [[[(powerTerm 2 (119097)),[],(powerTerm 0 (297))],[(powerTerm 1 (11880))],[(powerTerm 0 (118800))]],[],[[(powerTerm 0 (297))]]]
def p84 : Coeff 4 := [[[(powerTerm 2 (178784)),[],(powerTerm 0 (144))],[(powerTerm 1 (-21440))],[(powerTerm 0 (57600))]],[[[],(powerTerm 0 (68))]],[[(powerTerm 0 (450))]]]
def p85 : Coeff 4 := [[[(powerTerm 4 (175112289)),[],(powerTerm 2 (873378)),[],(powerTerm 0 (1089))],[(powerTerm 3 (34935120)),[],(powerTerm 1 (87120))],[(powerTerm 2 (351093600)),[],(powerTerm 0 (871200))],[(powerTerm 1 (34848000))],[(powerTerm 0 (174240000))]],[],[[(powerTerm 2 (873378)),[],(powerTerm 0 (2178))],[(powerTerm 1 (87120))],[(powerTerm 0 (871200))]],[],[[(powerTerm 0 (1089))]]]
def p86 : Coeff 4 := [[[(powerTerm 4 (107619876)),[],(powerTerm 2 (539448)),[],(powerTerm 0 (676))],[(powerTerm 3 (-21577920)),[],(powerTerm 1 (-54080))],[(powerTerm 2 (-214697600)),[],(powerTerm 0 (-540800))],[(powerTerm 1 (21632000))],[(powerTerm 0 (108160000))]],[],[[(powerTerm 2 (-539448)),[],(powerTerm 0 (-1352))],[(powerTerm 1 (54080))],[(powerTerm 0 (540800))]],[],[[(powerTerm 0 (676))]]]
def p87 : Coeff 4 := [[[[],[],(powerTerm 2 (1976))],[[],[],(powerTerm 1 (79040))],[[],[],(powerTerm 0 (790400))]],[],[[(powerTerm 2 (-790400))]]]
def p88 : Coeff 4 := [[[(powerTerm 4 (107619876)),[],(powerTerm 2 (541424)),[],(powerTerm 0 (676))],[(powerTerm 3 (-21577920)),[],(powerTerm 1 (24960))],[(powerTerm 2 (-214697600)),[],(powerTerm 0 (249600))],[(powerTerm 1 (21632000))],[(powerTerm 0 (108160000))]],[],[[(powerTerm 2 (-1329848)),[],(powerTerm 0 (-1352))],[(powerTerm 1 (54080))],[(powerTerm 0 (540800))]],[],[[(powerTerm 0 (676))]]]
def p89 : Coeff 4 := [[[(powerTerm 4 (-707200))],[(powerTerm 3 (-28288000))],[(powerTerm 2 (-282880000))]],[],[[[],[],(powerTerm 0 (1768))]]]
def p90 : Coeff 4 := [[[(powerTerm 4 (106912676)),[],(powerTerm 2 (541424)),[],(powerTerm 0 (676))],[(powerTerm 3 (-49865920)),[],(powerTerm 1 (24960))],[(powerTerm 2 (-497577600)),[],(powerTerm 0 (249600))],[(powerTerm 1 (21632000))],[(powerTerm 0 (108160000))]],[],[[(powerTerm 2 (-1329848)),[],(powerTerm 0 (416))],[(powerTerm 1 (54080))],[(powerTerm 0 (540800))]],[],[[(powerTerm 0 (676))]]]
def p91 : Coeff 4 := [[[[],(powerTerm 3 (394212)),[],(powerTerm 1 (988))],[[],(powerTerm 2 (7844720)),[],(powerTerm 0 (19760))],[[],(powerTerm 1 (-1185600))],[[],(powerTerm 0 (-7904000))]],[[(powerTerm 3 (-7884240)),[],(powerTerm 1 (-19760))],[(powerTerm 2 (790400))],[(powerTerm 1 (7904000))]],[[[],(powerTerm 1 (-988))],[[],(powerTerm 0 (-19760))]],[[(powerTerm 1 (19760))]]]
def p92 : Coeff 4 := [[[[],(powerTerm 3 (289522)),[],(powerTerm 1 (-722))],[[],(powerTerm 2 (5819320)),[],(powerTerm 0 (-14440))],[[],(powerTerm 1 (866400))],[[],(powerTerm 0 (5776000))]],[[(powerTerm 3 (-5790440)),[],(powerTerm 1 (14440))],[(powerTerm 2 (-577600))],[(powerTerm 1 (-5776000))]],[[[],(powerTerm 1 (-722))],[[],(powerTerm 0 (-14440))]],[[(powerTerm 1 (14440))]]]
def p93 : Coeff 4 := [[[[],(powerTerm 3 (683734)),[],(powerTerm 1 (266))],[[],(powerTerm 2 (13664040)),[],(powerTerm 0 (5320))],[[],(powerTerm 1 (-319200))],[[],(powerTerm 0 (-2128000))]],[[(powerTerm 3 (-13674680)),[],(powerTerm 1 (-5320))],[(powerTerm 2 (212800))],[(powerTerm 1 (2128000))]],[[[],(powerTerm 1 (-1710))],[[],(powerTerm 0 (-34200))]],[[(powerTerm 1 (34200))]]]
def p94 : Coeff 4 := [[[[],(powerTerm 3 (516800))],[[],(powerTerm 2 (10336000))]],[[(powerTerm 3 (25840)),[],(powerTerm 1 (25840))],[(powerTerm 2 (1033600))],[(powerTerm 1 (10336000))]],[[[],(powerTerm 1 (1292))],[[],(powerTerm 0 (25840))]]]
def p95 : Coeff 4 := [[[[],(powerTerm 3 (1200534)),[],(powerTerm 1 (266))],[[],(powerTerm 2 (24000040)),[],(powerTerm 0 (5320))],[[],(powerTerm 1 (-319200))],[[],(powerTerm 0 (-2128000))]],[[(powerTerm 3 (-13648840)),[],(powerTerm 1 (20520))],[(powerTerm 2 (1246400))],[(powerTerm 1 (12464000))]],[[[],(powerTerm 1 (-418))],[[],(powerTerm 0 (-8360))]],[[(powerTerm 1 (34200))]]]
def p96 : Coeff 4 := [[[(powerTerm 4 (7054320)),[],(powerTerm 2 (17680))],[(powerTerm 3 (140379200)),[],(powerTerm 1 (353600))],[(powerTerm 2 (-21216000))],[(powerTerm 1 (-141440000))]],[[[],(powerTerm 2 (352716)),[],(powerTerm 0 (884))],[[],(powerTerm 1 (-35360))],[[],(powerTerm 0 (-353600))]],[[(powerTerm 2 (-17680))],[(powerTerm 1 (-353600))]],[[[],(powerTerm 0 (-884))]]]
def p97 : Coeff 4 := [[[[],[],(powerTerm 2 (-25840))],[[],[],(powerTerm 1 (-516800))]],[[[],(powerTerm 2 (518092))],[[],(powerTerm 1 (51680))],[[],(powerTerm 0 (516800))]],[[(powerTerm 2 (-25840))],[(powerTerm 1 (-516800))]]]
def p98 : Coeff 4 := [[[(powerTerm 4 (7054320)),[],(powerTerm 2 (-8160))],[(powerTerm 3 (140379200)),[],(powerTerm 1 (-163200))],[(powerTerm 2 (-21216000))],[(powerTerm 1 (-141440000))]],[[[],(powerTerm 2 (870808)),[],(powerTerm 0 (884))],[[],(powerTerm 1 (16320))],[[],(powerTerm 0 (163200))]],[[(powerTerm 2 (-43520))],[(powerTerm 1 (-870400))]],[[[],(powerTerm 0 (-884))]]]
def p99 : Coeff 4 := [[[(powerTerm 4 (4612440)),[],(powerTerm 2 (-11560))],[(powerTerm 3 (91786400)),[],(powerTerm 1 (-231200))],[(powerTerm 2 (-13872000))],[(powerTerm 1 (-92480000))]],[[[],(powerTerm 2 (230622)),[],(powerTerm 0 (-578))],[[],(powerTerm 1 (-23120))],[[],(powerTerm 0 (-231200))]],[[(powerTerm 2 (11560))],[(powerTerm 1 (231200))]],[[[],(powerTerm 0 (578))]]]
def p100 : Coeff 4 := [[[(powerTerm 4 (11666760)),[],(powerTerm 2 (-19720))],[(powerTerm 3 (232165600)),[],(powerTerm 1 (-394400))],[(powerTerm 2 (-35088000))],[(powerTerm 1 (-233920000))]],[[[],(powerTerm 2 (1101430)),[],(powerTerm 0 (306))],[[],(powerTerm 1 (-6800))],[[],(powerTerm 0 (-68000))]],[[(powerTerm 2 (-31960))],[(powerTerm 1 (-639200))]],[[[],(powerTerm 0 (-306))]]]
def p101 : Coeff 4 := [[[[],(powerTerm 3 (539448)),[],(powerTerm 1 (1352))],[[],(powerTerm 2 (10734880)),[],(powerTerm 0 (27040))],[[],(powerTerm 1 (-1622400))],[[],(powerTerm 0 (-10816000))]],[[(powerTerm 3 (10788960)),[],(powerTerm 1 (27040))],[(powerTerm 2 (-1081600))],[(powerTerm 1 (-10816000))]],[[[],(powerTerm 1 (-1352))],[[],(powerTerm 0 (-27040))]],[[(powerTerm 1 (-27040))]]]
def p102 : Coeff 4 := [[[[],(powerTerm 3 (396188)),[],(powerTerm 1 (-988))],[[],(powerTerm 2 (7963280)),[],(powerTerm 0 (-19760))],[[],(powerTerm 1 (1185600))],[[],(powerTerm 0 (7904000))]],[[(powerTerm 3 (7923760)),[],(powerTerm 1 (-19760))],[(powerTerm 2 (790400))],[(powerTerm 1 (7904000))]],[[[],(powerTerm 1 (-988))],[[],(powerTerm 0 (-19760))]],[[(powerTerm 1 (-19760))]]]
def p103 : Coeff 4 := [[[[],(powerTerm 3 (935636)),[],(powerTerm 1 (364))],[[],(powerTerm 2 (18698160)),[],(powerTerm 0 (7280))],[[],(powerTerm 1 (-436800))],[[],(powerTerm 0 (-2912000))]],[[(powerTerm 3 (18712720)),[],(powerTerm 1 (7280))],[(powerTerm 2 (-291200))],[(powerTerm 1 (-2912000))]],[[[],(powerTerm 1 (-2340))],[[],(powerTerm 0 (-46800))]],[[(powerTerm 1 (-46800))]]]
def p104 : Coeff 4 := [[[[],(powerTerm 3 (707200))],[[],(powerTerm 2 (14144000))]],[[(powerTerm 3 (-35360)),[],(powerTerm 1 (-35360))],[(powerTerm 2 (-1414400))],[(powerTerm 1 (-14144000))]],[[[],(powerTerm 1 (1768))],[[],(powerTerm 0 (35360))]]]
end LamiGiovannetti.Expansion
