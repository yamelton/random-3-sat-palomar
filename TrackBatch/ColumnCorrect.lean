module
public import TrackBatch.ColumnCheck
import all TrackBatch.ColumnCheck
@[expose] public section


namespace TrackBatch.Columns
open ThreeSat ThreeSat.Enclosure ThreeSat.Batch
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 60000
set_option Elab.async false

def Describes (z : CBox) (u : Sample) : Prop :=
  Correct xLimit exLimit z.re u.r ∧ Correct xLimit exLimit z.im u.i ∧
  z.re.err = u.e ∧ z.im.err = u.f

theorem exact_true {z : CBox} {u : Sample} (h : exactSample z u = true) :
    Describes z u := by
  simp only [exactSample, tests, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

private theorem accurate {x : Box} {L E u e : Nat} (hv : valid L u = true)
    (hu : (u:Int) = x.mid + L) (he : x.err = e) (hw : e ≤ E) : Correct L E x u := by
  simp only [valid,Bool.and_eq_true,Nat.ble_eq] at hv
  change 1 ≤ u ∧ u ≤ 2*L at hv
  unfold Correct
  omega

private theorem positive {L u : Nat} (hv : valid L u = true) : 0 < u :=
  Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp hv).1

private theorem offset_eq : (xLimit:Int)*xLimit = (offset:Int)*D := by decide +kernel

theorem next_sound {z b : CBox} {u v t : Sample} {d : Nat} (hd : d ≠ 0)
    (hz : Describes z u) (hb : Describes b v) (h : accepted (next d u v) t = true) :
    Describes ((z*b).div d) t := by
  simp only [accepted, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hr,hi⟩,he⟩,hf⟩,vr⟩,vi⟩,ce⟩,cf⟩ := h
  obtain ⟨zr,zi,ze,zf⟩ := hz
  obtain ⟨br,bi,be,bf⟩ := hb
  have he' : ((z*b).div d).re.err = t.e := by
    rw [← he]
    change ((z.re*b.re).err + (z.im*b.im).err)/d+2 =
      (( (radius xLimit xLimit u.r v.r u.e v.e + radius xLimit xLimit u.i v.i u.f v.f)/d+2 : Nat) : Int)
    rw [Int.natCast_add, Int.natCast_ediv, Int.natCast_add, radius_eq zr br ze be, radius_eq zi bi zf bf]
    rfl
  have hf' : ((z*b).div d).im.err = t.f := by
    rw [← hf]
    change ((z.im*b.re).err + (z.re*b.im).err)/d+2 =
      (( (radius xLimit xLimit u.i v.r u.f v.e + radius xLimit xLimit u.r v.i u.e v.f)/d+2 : Nat) : Int)
    rw [Int.natCast_add, Int.natCast_ediv, Int.natCast_add, radius_eq zi br zf be, radius_eq zr bi ze bf]
    rfl
  refine ⟨accurate vr ?_ he' ce, accurate vi ?_ hf' cf, he', hf'⟩
  · rw [← hr] at vr ⊢
    change ((((product xLimit xLimit u.r v.r + xLimit*d) - product xLimit xLimit u.i v.i)/d : Nat) : Int)
      = ((z.re*b.re).mid - (z.im*b.im).mid)/d + xLimit
    apply unbias (p:=product xLimit xLimit u.r v.r + xLimit*d) hd _ (positive vr)
    rw [Int.natCast_add, Int.natCast_mul, product_eq zr br offset_eq, product_eq zi bi offset_eq]
    ring
  · rw [← hi] at vi ⊢
    change ((((product xLimit xLimit u.i v.r + product xLimit xLimit u.r v.i + xLimit*d) - 2*offset)/d : Nat) : Int)
      = ((z.im*b.re).mid + (z.re*b.im).mid)/d + xLimit
    apply unbias (p:=product xLimit xLimit u.i v.r + product xLimit xLimit u.r v.i + xLimit*d) (q:=2*offset) hd _ (positive vi)
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
      product_eq zi br offset_eq, product_eq zr bi offset_eq]
    norm_num
    ring

end TrackBatch.Columns

namespace TrackBatch.Columns
open ThreeSat ThreeSat.Enclosure ThreeSat.Batch
set_option exponentiation.threshold 1024
set_option maxHeartbeats 60000
set_option Elab.async false
set_option maxRecDepth 8192


theorem adjust_correct {z : CBox} {u : Sample} (hz : Describes (-z) u)
    {k : Nat} (h : valid xLimit (adjust u k).r = true) :
    Describes (factor z k) (adjust u k) := by
  obtain ⟨hr,hi,he,hf⟩ := hz
  have hre : (factor z k).re.err = u.e := by
    change 0 + (-z).re.err = _
    rw [zero_add,he]
  have hie : (factor z k).im.err = u.f := by
    change 0 + (-z).im.err = _
    rw [zero_add,hf]
  have hii : (factor z k).im = (-z).im := by
    change Box.mk (0*D+(-z).im.mid) (0+(-z).im.err) = _
    rw [zero_mul,zero_add,zero_add]
  have him : Correct xLimit exLimit (factor z k).im (adjust u k).i := by
    simp only [hii,adjust]
    exact hi
  simp only [adjust] at h him ⊢
  refine ⟨accurate (x:=(factor z k).re) (e:=u.e) h ?_ hre ?_, him, hre, hie⟩
  · change ((u.r + (2^260*k) : Nat) : Int) = (k:Int)*D + (-z).re.mid + xLimit
    rw [Int.natCast_add, Int.natCast_mul, ← hr.2.2.2.2]
    change (-z).re.mid + (xLimit:Int) + D*(k:Int) = _
    ring
  · have := hr.2.2.2.1
    omega


theorem transition_correct {z v : CBox} {s u t : Sample} {k : Nat}
    (hz : Describes (-z) s) (hv : Describes v u) (h : transition s k u t = true) :
    Describes ((factor z k * v).div ((k:Int)+1)) t := by
  simp only [transition, Bool.and_eq_true] at h
  obtain ⟨h₁,h₂⟩ := h
  exact next_sound (d:=k+1) (by omega) (adjust_correct hz h₁) hv h₂


theorem weighted_correct {w v : Box} {x e u f y : Nat}
    (hw : Correct xLimit xLimit w x) (he : w.err = e)
    (hv : Correct xLimit exLimit v u) (hf : v.err = f)
    (h : weighted x e u f y = true) :
    Correct yLimit eyLimit (w*v) y := by
  simp only [weighted, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨heq,hy⟩,hb⟩ := h
  refine accurate hy ?_ (radius_eq hw hv he hf).symm hb
  have hp := positive hy
  change product xLimit xLimit x u + yLimit - offset = y at heq
  have hd : offset ≤ product xLimit xLimit x u + yLimit := by omega
  rw [← heq, Int.ofNat_sub hd, Int.natCast_add, product_eq hw hv offset_eq]
  ring


theorem rowOK_sound (a : Bool) (p : Weights.Key) (w : Box) (r : Row) (e : Radii)
    (hw : Weights.wt a 20 p = w) (h : rowOK a p w r e = true) : Stored a p r := by
  simp only [rowOK, Bool.and_eq_true] at h
  obtain ⟨⟨h₃,h₄⟩,h₂⟩ := h
  have hz := exact_true h₄
  have step (m : Nat) (hm : m < orders a) := List.all_eq_true.mp h₂ m (List.mem_range.mpr hm)
  have decomp (m : Nat) (hm : m < orders a) := by
    have hh := step m hm
    simp only [stepOK, Bool.and_eq_true] at hh
    exact hh
  have he (m : Nat) (hm : m < orders a) : Describes (Weights.values a 20 p m) (read r e m) := by
    induction m with
    | zero =>
      have hh := (decomp 0 hm).1.1
      exact exact_true hh
    | succ m ih =>
      have hv := ih (by omega)
      have hh := (decomp (m+1) hm).1.1
      change (bif Nat.beq (m+1) 0 then _
        else transition (sample (-(Weights.node a 20 p))) (bif a then m+1+1 else m+1-1)
          (read r e (m+1-1)) (read r e (m+1))) = true at hh
      have hb : Nat.beq (m+1) 0 = false := rfl
      rw [hb,cond_false,Nat.add_sub_cancel] at hh
      have ht := transition_correct hz hv hh
      cases a <;> exact ht
  simp only [checkWeight, tests, Bool.and_eq_true, decide_eq_true_eq] at h₃
  have hwt : Correct xLimit xLimit w (encode xLimit w) := h₃.1
  intro m hm b
  obtain ⟨hr,hi,eru,eiu⟩ := he m hm
  obtain ⟨⟨_,h₅⟩,h₆⟩ := decomp m hm
  rw [scaledSrc, hw]
  cases b
  · exact ⟨hr, weighted_correct hwt h₃.2 hr eru h₅⟩
  · exact ⟨hi, weighted_correct hwt h₃.2 hi eiu h₆⟩

#print axioms TrackBatch.Columns.rowOK_sound

end TrackBatch.Columns
