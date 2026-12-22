module
public import GlobalAudit.Orbit
import all GlobalAudit.Orbit
public import GlobalAudit.Spectral
import all GlobalAudit.Spectral
@[expose] public section


namespace SPA.Global

def certifiedOrbits (k count depth : Nat) : Bool := Id.run do
  let some rows := orbitGroup k 0 count | return false
  return rows.size=count && (rows.foldl (fun a r => max a r.entry) 0)=depth

def certifiedBlocks (k count : Nat) : Bool :=
  (gramFamily k).map Array.size == some count

end SPA.Global
