module
public import TrackGrams.HornerProof
import all TrackGrams.HornerProof
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 100000
set_option maxRecDepth 8192

def averageAt (n r j : ℕ) :=
  scale (sub (primitive (coeffAt n r) (rat (j+1) mesh))
    (primitive (coeffAt n r) (rat j mesh))) mesh

theorem shift_decode (a b : ℕ) :
    (shifted a b:ℤ)-(↑(2^646:ℕ):ℤ) = ((a:ℤ)-bias640-(bias640-b:ℤ))*mesh := by
  change (↑((a+b) <<< 6):ℤ) - _ = _
  rw [Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_add,
    show (↑(2^646:ℕ):ℤ)=(bias640:ℤ)*128 by decide,
    show (↑(2^6:ℕ):ℤ)=64 by decide,mesh,Nat.cast_ofNat]
  ring

theorem average_decode {a b c d : ℕ} (u : ok (decodePair a b)=true) (v : ok (decodePair c d)=true)
    {x : SignedBox}
    (l : cond x.negative (shifted b c) (shifted a d)=2^646+x.lo)
    (h : cond x.negative (shifted a d) (shifted b c)+x.hi=2^646) :
    scale (sub (decodePair a b) (decodePair c d)) mesh = x.value ∧ x.lo ≤ x.hi := by
  have K := ok_sub u v
  have T := I.valid_of_contains (I.contains_scale (lower_ok K) mesh)
  have L := shift_decode a d
  have H := shift_decode b c
  have E : scale (sub (decodePair a b) (decodePair c d)) mesh = x.value := by
    rw [scale,if_pos K,sub_eq u v]
    simp only [decodePair]
    have V : ((bias640:ℤ)-b-((c:ℤ)-bias640))*mesh =
        -(((b:ℤ)-bias640-(bias640-c:ℤ))*mesh) := by ring
    rw [V,←L,←H]
    apply ibox_eq <;> cases e : x.negative <;>
      simp only [SignedBox.value,e,cond_false,cond_true,SignedBox.magnitude,neg] at * <;> omega
  rw [E] at T
  have J : x.value.lo ≤ x.value.hi := of_decide_eq_true T
  refine ⟨E,?_⟩
  cases e : x.negative <;>
    simp only [SignedBox.value,e,cond_false,cond_true,SignedBox.magnitude,neg] at J <;> omega

theorem average_correct {p : RawPoly} {b i n r : ℕ} {v : Averages}
    (h : testAll 65 (v.primitiveOK p b)=true) (g : testAll 64 v.averageOK=true)
    (u : coeffAt n r=p.coeffs p.len) (d : ∀ a < p.len, ok (p.get a)=true) (hi : i<64) :
    averageAt n r (b+i)=(v.get i).value ∧ (v.get i).lo ≤ (v.get i).hi := by
  obtain ⟨X,V⟩ := primitive_decode (test_all h i (by omega)) d
  obtain ⟨Y,U⟩ := primitive_decode (test_all h (i+1) (by omega)) d
  have Q := test_all g i hi
  simp only [Averages.averageOK,Bool.and_eq_true,Nat.beq_eq] at Q
  rw [Nat.cast_add,Nat.cast_one] at Y
  rw [averageAt,u,Nat.cast_add,add_assoc,X,Y]
  exact average_decode U V Q.1 Q.2

structure AveragesOK (f : ℕ → ℕ → ℕ → SignedBox) : Prop where
  good : ∀ n < 8, ∀ j < 768, ∀ r < 17,
    averageAt n r j=(f n j r).value ∧ (f n j r).lo ≤ (f n j r).hi

theorem averages_literal {p : ℕ → RawPoly} {u : ℕ → Averages}
    (P : Table.Valid RawPoly polyTest 0 136 p)
    (H : Table.Valid Averages (averageTest p) 0 1632 u) : AveragesOK (getAvg u) := by
  constructor
  intro n hn j hj r hr
  have M := poly_literal P hn hr
  let k := 12*(17*n+r)+j/64
  have E := H k (Nat.zero_le _) (by unfold k; omega)
  rw [averageTest,show Nat.div k 12=17*n+r by change k/12=_; unfold k; omega,
    show Nat.mod k 12=j/64 by change k%12=_; unfold k; omega] at E
  obtain ⟨g,b⟩ := Bool.and_eq_true_iff.mp E
  have A := average_correct g b M.1 M.2 (show j%64<64 by omega)
  rw [show Nat.mul 64 (j/64)+j%64 = j from Nat.div_add_mod j 64] at A
  exact A

end TrackGrams
