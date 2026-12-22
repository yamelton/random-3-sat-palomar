module
public import TrackReference.Packet
import all TrackReference.Packet
public meta import TrackReference.Packet
@[expose] public section

/- The transfer coefficients are witnesses. The subsequent proofs check
   the matrix inequalities independently of how these integers are read. -/
namespace TrackReference.Input
open Lean TrackReference.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 8192

meta def raw := include_str "transfer.dat"

elab "transfer_row " i:num : term => do
  let some line := (raw.splitOn "\n")[i.getNat]? | throwError "missing row"
  let mut entries := #[]
  for tok in line.splitOn " " do
    let some v := tok.toInt? | throwError "malformed integer"
    unless toString v == tok do throwError "noncanonical integer"
    entries := entries.push (sint v)
  return asList ints entries

def row0 : List Int := transfer_row 0
def row1 : List Int := transfer_row 1
def row2 : List Int := transfer_row 2
def row3 : List Int := transfer_row 3
def row4 : List Int := transfer_row 4
def row5 : List Int := transfer_row 5
def row6 : List Int := transfer_row 6
def row7 : List Int := transfer_row 7
def row8 : List Int := transfer_row 8
def row9 : List Int := transfer_row 9
def row10 : List Int := transfer_row 10
def row11 : List Int := transfer_row 11
def row12 : List Int := transfer_row 12
def row13 : List Int := transfer_row 13
def row14 : List Int := transfer_row 14
def row15 : List Int := transfer_row 15
def row16 : List Int := transfer_row 16
def row17 : List Int := transfer_row 17
def row18 : List Int := transfer_row 18
def row19 : List Int := transfer_row 19
def row20 : List Int := transfer_row 20
def row21 : List Int := transfer_row 21
def row22 : List Int := transfer_row 22
def row23 : List Int := transfer_row 23
def row24 : List Int := transfer_row 24
def row25 : List Int := transfer_row 25
def row26 : List Int := transfer_row 26
def row27 : List Int := transfer_row 27
def row28 : List Int := transfer_row 28
def row29 : List Int := transfer_row 29
def row30 : List Int := transfer_row 30
def row31 : List Int := transfer_row 31
def row32 : List Int := transfer_row 32
def row33 : List Int := transfer_row 33
def row34 : List Int := transfer_row 34
def row35 : List Int := transfer_row 35
def row36 : List Int := transfer_row 36
def row37 : List Int := transfer_row 37

def table : List (List Int) := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37]

end TrackReference.Input
