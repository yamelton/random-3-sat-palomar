module
public import TrackGrams.GramEntries
import all TrackGrams.GramEntries
public import TrackGrams.RawPolys
import all TrackGrams.RawPolys
public import TrackGrams.Triangle
import all TrackGrams.Triangle
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem feature_step_length (b : ℤ) (c : ℤ × ℤ) (a : List (ℤ × ℤ)) :
    (featureStep b c a).length=a.length+1 := by
  induction a generalizing c with
  | nil => rfl
  | cons x a ih => simp [featureStep,ih]

theorem feature_length (n h : ℕ) : (featureInts n h).length=h+1 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [featureInts,feature_step_length,ih]

theorem feature_size (n r : ℕ) : (featureAt n r).size≤r+2 := by
  unfold featureAt rowInts
  split_ifs <;> simp only [List.size_toArray,List.length_map,List.length_tail,feature_length] <;> omega

theorem fold_agree (p : List I) (i : ℕ) {f g : ℕ → I → I}
    (h : ∀ j < i+p.length, ∀ x, f j x=g j x) :
    gramFold f i p=gramFold g i p := by
  induction p generalizing i with
  | nil => rfl
  | cons x a ih =>
    rw [gramFold,gramFold,h _ (by simp),ih]
    simp only [List.length_cons] at h
    exact fun j l => h _ (by omega)

theorem moment_get (n d : ℕ) {i : ℕ} (h : i≤d) :
    (evenMoments n d).getD i invalid=(evenMoments n d)[i]! := by
  have H : i < (evenMoments n d).size := by simp [evenMoments]; omega
  rw [Array.getD,dif_pos H,getElem!_pos (evenMoments n d) i H]
  rfl

theorem moment_agree (n : ℕ) {d e i : ℕ} (hd : i≤d) (he : i≤e) :
    (evenMoments n d).getD i invalid=(evenMoments n e).getD i invalid := by
  rw [moment_get _ _ hd,moment_get _ _ he]
  simp only [evenMoments,get_ofFn _ (show i<d+1 by omega),get_ofFn _ (show i<e+1 by omega)]

theorem entry_agree (n : ℕ) {d e r c : ℕ} (hd : d≤e) (hr : r<d) (hc : c≤r) :
    gramEntry (features n d)[r]! (features n d)[c]! (evenMoments n d) =
    gramEntry (features n e)[r]! (features n e)[c]! (evenMoments n e) := by
  have F (a k : ℕ) (h : a<k) : (features n k)[a]! = featureAt n a := by
    simp only [features,get_ofFn _ h,featureAt]
  rw [F _ _ hr,F _ _ (hc.trans_lt hr),F _ _ (hr.trans_le hd),F _ _ ((hc.trans_lt hr).trans_le hd)]
  unfold gramEntry
  apply fold_agree
  intro i hi x
  apply fold_agree
  intro j hj y
  rw [zero_add,Array.length_toList] at hi hj
  have R := hi.trans_le (feature_size n r)
  have C := hj.trans_le (feature_size n c)
  have A := moment_agree n (show (i+j)/2≤d by omega) (show (i+j)/2≤e by omega)
  simp only [gramCell,A]

theorem triangle_congr {f g : ℕ → ℕ → I} {d : ℕ}
    (h : ∀ r<d, ∀ c≤r, f r c=g r c) :
    triangleTable f d=triangleTable g d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [triangleTable,triangleTable,ih (fun r hr => h r (by omega))]
    have E : (fun c : Fin (d+1) => f d c.val) = (fun c : Fin (d+1) => g d c.val) :=
      funext (fun c => h d (Nat.lt_succ_self _) _ (Nat.le_of_lt_succ c.isLt))
    rw [E]

theorem triangle_extends (f : ℕ → ℕ → I) (d k : ℕ) :
    ∃ ys, triangleTable f (d+k)=triangleTable f d ++ ys := by
  induction k with
  | zero => exact ⟨#[],Array.append_empty.symm⟩
  | succ k ih =>
    obtain ⟨y,E⟩ := ih
    rw [←add_assoc,triangleTable, E,Array.append_assoc]
    exact ⟨_,rfl⟩

theorem mode_prefix (n : ℕ) {d : ℕ} (h : d≤17) :
    ∃ ys, modeGram n 17 = modeGram n d ++ ys := by
  unfold modeGram
  dsimp only
  rw [triangle_congr (fun _ hr _ hc => entry_agree n h hr hc)]
  have E := triangle_extends (fun r c => gramEntry (features n 17)[r]! (features n 17)[c]!
    (evenMoments n 17)) d (17-d)
  rwa [Nat.add_sub_of_le h] at E

theorem triangle_size (f : ℕ → ℕ → I) (d : ℕ) :
    (triangleTable f d).size=triangle d 0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [triangleTable,Array.size_append,ih,Array.size_ofFn,triangle_step]

def largeOnly (u : ℕ → RawGram) (i : ℕ) := u (Nat.add 8 (Nat.mod i 8))

theorem large_gram {u : ℕ → RawGram} (h : Table.Valid RawGram gramTestAt 8 16 u) :
    GramOK (largeOnly u) := by
  constructor
  intro c hc n hn
  have X := h (8+n) (by omega) (by omega)
  rw [gramTestAt,show (8+n)/8=1 by omega,show (8+n)%8=n by omega] at X
  have K : modeGram n 17=(u (8+n)).matrix 17 ∧ (modeGram n 17).all ok=true := RawGram.correct X
  have hd : gramDim c≤17 := by unfold gramDim; split_ifs <;> decide
  obtain ⟨y,E⟩ := mode_prefix n hd
  rw [E,Array.all_append] at K
  refine ⟨?_,(Bool.and_eq_true_iff.mp K.2).1⟩
  have S : (modeGram n (gramDim c)).size=triangle (gramDim c) 0 := triangle_size _ _
  rw [largeOnly,show Nat.mod (8*c+n) 8=n by change (8*c+n)%8=n; omega]
  refine arr_eq (S.trans (row_size _ _).symm) ?_
  intro i hi
  have R := hi.trans_eq S
  have Y : i<(modeGram n (gramDim c) ++ y).size := by rw [Array.size_append]; omega
  rw [K.1,RawGram.matrix,row_size] at Y
  rw [←get_append_left (b:=y) hi,K.1,RawGram.matrix,RawGram.matrix,row_get _ Y,row_get _ R]
  rfl

end TrackGrams
