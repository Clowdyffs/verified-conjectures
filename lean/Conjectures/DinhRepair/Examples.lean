import Conjectures.DinhRepair.Statement

/-! Table II of Dinh et al. reports 18 helper bits on each (5,3) list.
Each coefficient pair (u,t) below specifies g(X) = u + (X - e)t for the
indicated erasure e. These are reconstructed certificates for the published
maxima. A nonzero GRS multiplier at a column preserves its binary rank.
-/

namespace DinhRepair.TableII

/-- All sums of subsets of the rows in a column, including the empty subset. -/
def subsetSums : List Byte → List Byte
  | [] => [0]
  | v :: vs =>
    let rest := subsetSums vs
    rest ++ rest.map (v ^^^ ·)

def columnSize (checks : List (Byte × Byte)) (e x : Byte) : Nat :=
  let column := checks.map fun (u, t) => u ^^^ mul (x ^^^ e) t
  (subsetSums column).eraseDups.length

def isalChecks : List (List (Byte × Byte)) := [
  [(1, 1), (214, 214), (4, 4), (127, 127), (3, 143), (103, 189), (12, 6), (129, 206)],
  [(1, 1), (214, 214), (12, 12), (129, 129), (5, 3), (169, 103), (60, 20), (191, 158)],
  [(1, 142), (214, 107), (2, 1), (177, 214), (70, 201), (109, 208), (140, 143), (218, 189)],
  [(1, 244), (214, 185), (2, 245), (177, 111), (166, 83), (74, 37), (81, 166), (148, 74)],
  [(1, 71), (214, 187), (4, 1), (127, 214), (143, 122), (189, 210), (6, 245), (206, 111)]]

def subfieldChecks : List (List (Byte × Byte)) := [
  [(1, 1), (78, 78), (153, 10), (68, 214), (2, 2), (156, 156), (47, 20), (136, 177)],
  [(1, 1), (152, 152), (69, 146), (11, 215), (2, 2), (45, 45), (138, 57), (22, 179)],
  [(1, 11), (214, 153), (221, 79), (78, 69), (2, 22), (177, 47), (167, 158), (156, 138)],
  [(1, 69), (78, 1), (10, 215), (214, 221), (2, 138), (156, 2), (20, 179), (177, 167)],
  [(1, 221), (152, 69), (79, 146), (146, 215), (2, 167), (45, 138), (158, 57), (57, 179)]]

/-- Row e records the cardinalities of all five column spans for the scheme
repairing e. The order of rows and columns is the paper's evaluation order. -/
def spanCardinalities (points : List Byte) (schemes : List (List (Byte × Byte))) :
    List (List Nat) :=
  points.zipWith (fun e rows => points.map (columnSize rows e)) schemes

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem isalCardinalities : spanCardinalities (isal 5) isalChecks =
    [[256, 16, 16, 64, 16],
     [16, 256, 16, 16, 64],
     [16, 16, 256, 16, 64],
     [16, 16, 16, 256, 64],
     [16, 16, 16, 64, 256]] := by
  decide +kernel

theorem subfieldCardinalities : spanCardinalities (subfield 5) subfieldChecks =
    [[256, 16, 16, 16, 64],
     [16, 256, 16, 64, 16],
     [16, 16, 256, 16, 16],
     [16, 16, 16, 256, 64],
     [16, 16, 16, 64, 256]] := by
  decide +kernel

/-- Each column rank is the base-two logarithm of its span size. Remove
the erased column by index before summing the bits sent by the helpers. -/
def helperBits (cards : List (List Nat)) : List Nat :=
  cards.zipIdx.map fun (sizes, i) => ((sizes.eraseIdx i).map Nat.log2).sum

theorem tableII_reconstructed :
    let a := helperBits (spanCardinalities (isal 5) isalChecks)
    let b := helperBits (spanCardinalities (subfield 5) subfieldChecks)
    a = [18, 18, 18, 18, 18] ∧ b = [18, 18, 16, 18, 18] ∧
      a.foldl max 0 = 18 ∧ b.foldl max 0 = 18 := by
  rw [isalCardinalities, subfieldCardinalities]
  decide +kernel

end DinhRepair.TableII
