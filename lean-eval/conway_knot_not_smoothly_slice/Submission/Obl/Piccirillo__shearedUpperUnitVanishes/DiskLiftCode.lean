-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskLiftCode.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLookup

/- Ported from this LOT tree, o134/x0351 at d024779, DiskLiftCode.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def LiftKey.fitsCode (q : LiftKey) : Bool := q.dst < 2^64 && q.dots < 128 && q.label < 8

private theorem unpackHigh (a b c : ℕ) (h : c < b) : (a*b+c)/b = a := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt h),Nat.div_eq_of_lt h,Nat.zero_add]

private theorem bool_lt_two (v : Bool) : v.toNat < 2 := by cases v <;> decide
private theorem bit_of_val (v : Bool) : decide (v.toNat = 1) = v := by cases v <;> decide

private def encoded (q : LiftKey) := (((((q.src*2^64+q.dst)*2+q.low.toNat)*2+q.high.toNat)*128+q.dots)*8+q.label)

private theorem code_eq (q : LiftKey) : liftCodec.code q = encoded q := by
  simp only [liftCodec,Nat.shiftLeft_eq,encoded]
  omega

theorem LiftKey.decode_code (q : LiftKey) (ok : q.fitsCode = true) : liftCodec.key (liftCodec.code q) = q := by
  rcases q with ⟨a,b,v,w,d,l⟩
  obtain ⟨⟨hb,hd⟩,hl⟩ : (b < 2^64 ∧ d < 128) ∧ l < 8 := by
    simpa only [fitsCode,Bool.and_eq_true,decide_eq_true_eq] using ok
  let m := a*2^64+b
  let u := m*2+v.toNat
  let z := u*2+w.toNat
  let h := z*128+d
  let n := h*8+l
  have d3 : n/8 = h := unpackHigh _ _ _ hl
  have d10 : n/1024 = z := by
    change n/(8*128) = z
    rw [← Nat.div_div_eq_div_mul,d3]
    exact unpackHigh _ _ _ hd
  have d11 : n/2048 = u := by
    change n/(1024*2) = u
    rw [← Nat.div_div_eq_div_mul,d10]
    exact unpackHigh _ _ _ (bool_lt_two w)
  have d12 : n/4096 = m := by
    change n/(2048*2) = m
    rw [← Nat.div_div_eq_div_mul,d11]
    exact unpackHigh _ _ _ (bool_lt_two v)
  rw [code_eq]
  change (⟨n >>> 76,(n >>> 12) % 2^64,n.testBit 11,n.testBit 10,(n >>> 3)%128,n%8⟩ : LiftKey) = ⟨a,b,v,w,d,l⟩
  simp only [Nat.shiftRight_eq_div_pow]
  change (⟨n/2^76,n/4096%2^64,n.testBit 11,n.testBit 10,n/8%128,n%8⟩ : LiftKey) = ⟨a,b,v,w,d,l⟩
  congr 1
  · change n/(4096*2^64) = a
    rw [← Nat.div_div_eq_div_mul,d12]
    exact unpackHigh _ _ _ hb
  · rw [d12]
    exact Nat.mul_add_mod_of_lt hb
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    change decide (n/2048%2 = 1) = v
    rw [d11,show u % 2 = v.toNat from Nat.mul_add_mod_of_lt (bool_lt_two v)]
    exact bit_of_val v
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    change decide (n/1024%2 = 1) = w
    rw [d10,show z % 2 = w.toNat from Nat.mul_add_mod_of_lt (bool_lt_two w)]
    exact bit_of_val w
  · rw [d3]
    exact Nat.mul_add_mod_of_lt hd
  · exact Nat.mul_add_mod_of_lt hl

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
