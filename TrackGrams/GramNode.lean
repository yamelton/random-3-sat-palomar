module
public import TrackGrams.GramRaw
import all TrackGrams.GramRaw
public import TrackGrams.Root
import all TrackGrams.Root
public import TrackGrams.PackedProof
import all TrackGrams.PackedProof
@[expose] public section


namespace TrackGrams
open SPA SPA.Global SPA.Global.Reference SPA.ThreeBox
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem fineOne_int : (fineOne:ℤ)=unit := by decide

theorem mag_eq {l h : ℕ} {a : I} (L : Encoded l a.lo) (H : Encoded h a.hi) (ha : ok a=true) :
    (endpointMag l h:ℤ) = max (-a.lo) a.hi := by
  have K : a.lo ≤ a.hi := of_decide_eq_true ha
  unfold Encoded at L H
  change (↑(max (bias640-l) (h-bias640)):ℤ) = _
  omega

theorem square_up_eq (n : ℕ) : (squareUp n:ℤ) = ceilDiv ((n:ℤ)*n) unit := by
  change (↑((n*n+(fineOne-1)) >>> 384):ℤ) = _
  rw [Nat.shiftRight_eq_div_pow,Int.natCast_ediv,Nat.cast_add,Nat.cast_mul,
    Int.natCast_sub (by decide : 1≤fineOne),fineOne_int,Nat.cast_one,ceil_eq _ unitP]
  rfl

def tailNorm (a : PairI) := sqrtI (add (powI (absI a.re) 2) (powI (absI a.im) 2))

theorem norm_eq {s : PackedRow} {x : PairI}
    (P : LastState s x) (R : ok x.re=true) (T : ok x.im=true) :
    ok (tailNorm x)=true ∧ (tailNorm x).hi=(floorSqrt (tailRadicand s):ℤ)+1 := by
  obtain ⟨O,A,C⟩ := square_formula R
  obtain ⟨Q,B,F⟩ := square_formula T
  have E := add_eq O Q
  have H := sqrt_formula (ok_add O Q) (by rw [E]; exact add_nonneg A B)
  refine ⟨H.1,?_⟩
  have N : ((add (powI (absI x.re) 2) (powI (absI x.im) 2)).hi * unit).toNat = tailRadicand s := by
    have r := mag_eq P.rl P.rh R
    have t := mag_eq P.il P.ih T
    rw [E]
    dsimp only
    rw [C,F,← r,← t,←square_up_eq,←square_up_eq]
    change _ = (squareUp _ + squareUp _) <<< 384
    rw [Nat.shiftLeft_eq,←fineOne_int,←Nat.cast_add,←Nat.cast_mul,Int.toNat_natCast]
    rfl
  rw [tailNorm,H.2,N]

def rawNode (u : RawNode) : CoeffNode :=
  ⟨Array.ofFn (fun h : Fin 256 => (digit u.re h.val : ℤ)-2^639),(u.root:ℤ)+1⟩

theorem check_raw {i : ℕ} {v : RawNode} (h : acceptsRaw i v=true) :
    (packedEval 8 (i/769) (i%769) 256).hs = v.re ∧
    rootPost (tailRadicand (packedEval 8 (i/769) (i%769) 256)) v.root := by
  simp only [acceptsRaw,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem raw_correct {i : ℕ} {v : RawNode} (hi : i < 6153) (h : acceptsRaw i v=true) :
    (∀ k < 256, (rawNode v).reUpper[k]! = (meshValue 8 (i/769) (i%769) (k+1)).re.hi) ∧
    (rawNode v).tailMod = (tailNorm (meshValue 8 (i/769) (i%769) 256)).hi := by
  have D : MeshDomain 8 (i/769) (i%769) := ⟨by decide,by omega,by omega⟩
  obtain ⟨R,H⟩ := check_raw h
  constructor
  · intro k hk
    simp only [rawNode,get_ofFn _ hk,← R]
    exact (D.packed_re hk).2
  · have V := D.value_cap 256
    rw [(norm_eq (D.last (le_refl 256)) V.1.1 V.2.1).2,root_unique H]
    rfl

end TrackGrams
