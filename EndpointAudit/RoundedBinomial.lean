module

@[expose] public section
namespace SPA.RoundedBinomial

/-- One integer step on the 320-bit grid at the node n/2 + i j/16.
Both components on the right belong to the preceding coefficient. -/
@[inline] def step (n j h : Nat) (re im : Int) : Int × Int :=
  let f : Int := 16*(2*((h : Int)-1)-n)
  let d : Int := 32*h
  let b : Int := 2*j
  ((f*re+b*im)/d, (f*im-b*re)/d)

def value (n j : Nat) : Nat → Int × Int
  | 0 => (2^320, 0)
  | h+1 =>
    let (re, im) := value n j h
    step n j (h+1) re im

end SPA.RoundedBinomial
