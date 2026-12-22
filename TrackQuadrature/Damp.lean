module
public import TrackQuadrature.Exp
import all TrackQuadrature.Exp
public import EndpointAudit.SiteQuadrature
import all EndpointAudit.SiteQuadrature
@[expose] public section


namespace TrackQuadrature
open SPA
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512


def argBox (r : B) (x : A) := (A.mass r (x.minus A.o)).stretch 2
def dampOK (r : B) (x : A) : Bool :=
  let v := argBox r x
  Nat.ble v.l.p v.l.n
def dampArg (r : B) (x : A) : B :=
  let v := argBox r x
  ⟨v.h.neg,v.l.neg⟩
def damp (r : B) (x : A) : B := (dampArg r x).exp

theorem damp_ok {r : B} {x : A} {t v : I} (hr : B.R r t) (hx : A.R x v)
    (h : dampOK r x = true) : B.R (damp r x) (SiteQuadrature.damp t v) := by
  let e := scale (mul t (sub v one)) 2
  have he : A.R (argBox r x) e := (A.R.mass hr (hx.minus A.R.o)).stretch 2
  have lo : e.lo ≤ 0 := by
    rw [←he.lo,D.val]
    change Nat.ble (argBox r x).l.p (argBox r x).l.n = true at h
    rw [Nat.ble_eq] at h
    omega
  let f : I := ⟨max (-e.hi) 0,-e.lo⟩
  have hf : B.R (dampArg r x) f := by
    have hh := valid he.good
    refine ⟨?_,?_,?_⟩
    · simp [ok,f]; omega
    · simp only [dampArg,D.neg_val,he.hi,f]
    · simp only [dampArg,D.neg_val,he.lo,f,max_eq_left (neg_nonneg.mpr lo)]
  have et : cap e e.lo 0 = neg f := by
    simp [cap,he.good,neg,f]
    omega
  change B.R _ (expNeg (cap e e.lo 0))
  rw [et]
  exact hf.exp

end TrackQuadrature
