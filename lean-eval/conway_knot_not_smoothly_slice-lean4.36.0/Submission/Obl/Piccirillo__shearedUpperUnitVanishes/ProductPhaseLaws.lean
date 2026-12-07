-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ProductPhaseLaws.lean.
-- Phase-check dependencies from LOT o145/x0319, 1d05c9e7, ProductPhaseLaws.lean.
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhase

/-! Correctness of the signed power comparison for the recorded Schur products. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ProductPhase

open DiskValue Vectors

def sign (b : Bool) : ℤ := if b then -1 else 1

theorem sign_xor (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> decide

theorem sign_sq (a : Bool) : sign a * sign a = 1 := by cases a <;> decide

private theorem neg_pow (k : ℕ) : (-2 : ℤ)^k = sign (low k) * 2^k := by
  by_cases h : k%2 = 1
  · simpa [low,sign,h] using (Nat.odd_iff.mpr h).neg_pow (2 : ℤ)
  · have hk : k%2 = 0 := by omega
    simpa [low,sign,h] using (Nat.even_iff.mpr hk).neg_pow (2 : ℤ)

theorem scalar (x : Weight) :
    x.coeff * (2:ℤ)^(x.white/2) * (-2:ℤ)^(x.black/2) =
      x.coeff * sign (high x.black) * 2^(x.white/2 + x.black/2) := by
  rw [neg_pow,pow_add]
  change _ = x.coeff * sign (low (x.black / 2)) * _
  ring

/-- Moving two equal-color factors into the coefficient changes its magnitude
by two. A pair of black factors also changes its sign. -/
theorem reduce_eq (x y : Weight) (p : ℕ)
    (total : y.white + y.black = x.white + x.black + 2*p)
    (residue : low x.black = low y.black)
    (coefficient : x.coeff = (2:ℤ)^p * sign (xor (high y.black) (high x.black)) * y.coeff) :
    x.reduce = y.reduce := by
  have black : x.black%2 = y.black%2 := by
    simp only [low,decide_eq_decide] at residue
    omega
  have white : x.white%2 = y.white%2 := by omega
  have exponent : y.white/2 + y.black/2 = (x.white/2 + x.black/2) + p := by omega
  by_cases zero : y.coeff = 0
  · simp [Weight.reduce,coefficient,zero]
  · have sx : sign (xor (high y.black) (high x.black)) ≠ 0 := by
      cases xor (high y.black) (high x.black) <;> decide
    have nx : x.coeff ≠ 0 := by rw [coefficient]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) sx) zero
    rw [Weight.reduce,Weight.reduce,ite_eq_right nx,ite_eq_right zero]
    congr 1
    · rw [scalar,scalar,exponent,pow_add,coefficient,sign_xor]
      have sq := sign_sq (high x.black)
      linear_combination 2^p * sign (high y.black) * y.coeff * 2^(x.white/2+x.black/2) * sq

def reads (x : Bits) (d k : ℕ) : Prop := x.1.testBit d = low k ∧ x.2.testBit d = high k

theorem add_bits (x y : ℕ) :
    low (x+y) = xor (low x) (low y) ∧
    high (x+y) = xor (xor (high x) (high y)) (low x && low y) := by
  have small : ∀ a b : Fin 4, low (a.val+b.val) = xor (low a.val) (low b.val) ∧
      high (a.val+b.val) = xor (xor (high a.val) (high b.val)) (low a.val && low b.val) := by decide
  have h := small ⟨x%4,by omega⟩ ⟨y%4,by omega⟩
  have l (k : ℕ) : low (k%4) = low k := by unfold low; congr 2; omega
  have u (k : ℕ) : high (k%4) = high k := by unfold high low; congr 2; omega
  have e : (x%4+y%4)%4 = (x+y)%4 := (Nat.add_mod ..).symm
  rw [← l (x%4+y%4),← u (x%4+y%4), e, l, u, l, l, u, u] at h
  exact h

theorem plus_reads {x y : Bits} {d a b : ℕ} (A : reads x d a) (B : reads y d b) :
    reads (plus x y) d (a+b) := by
  have h := add_bits a b
  simp only [reads,plus,Nat.testBit_xor,Nat.testBit_and,A.1,A.2,B.1,B.2,h.1,h.2,and_self]

structure Represents (x : Profile) (d : ℕ) (a : Weight) : Prop where
  coefficient : a.coeff = 1
  total : x.total = a.white+a.black
  black : reads x.black d a.black

theorem Represents.add {x y : Profile} {d : ℕ} {a b : Weight} (h : Represents x d a)
    (g : Represents y d b) : Represents (x.add y) d (a.mul b) where
  coefficient := by simp [Weight.mul,h.coefficient,g.coefficient]
  total := by simp only [Profile.add,Weight.mul,h.total,g.total]; omega
  black := plus_reads h.black g.black

theorem face_represents {k m d : ℕ} (c : Bool) (h : m.testBit d = c) :
    Represents (Profile.face k m) d (if c then ⟨1,0,k⟩ else ⟨1,k,0⟩) := by
  cases c <;> refine ⟨rfl,by simp [Profile.face],?_⟩ <;>
    cases l : low k <;> cases u : high k <;> simp [Profile.face,reads,h,l,u,show low 0 = false by decide,show high 0 = false by decide]

theorem profile_at {n d : ℕ} {φ : Color n} {cols : PortBits n} (hc : At cols d φ)
    (fs : List Face) : Represents (profile cols fs) d (gather φ fs).base := by
  induction fs with
  | nil => exact ⟨rfl,rfl,by simp [profile,reads,gather,low,high,Weight.unit]⟩
  | cons f fs ih =>
    rcases f with ⟨⟨r,m⟩,i⟩
    let k := (List.range n).countP m.testBit / 2 - 1
    have h := (face_represents (k := k) (atPort φ r) (root_at hc r)).add ih
    cases hr : atPort φ r <;> simpa only [profile,gather,hr,Bool.false_eq_true,ite_false,ite_true,k] using h

/-- On each exterior coloring the signed integer test gives the equality
of the two normalized weights used in the stored product checker. -/
theorem compare_sound {n w d : ℕ} {cols : PortBits n} {φ : Color n}
    (hd : d < 2^w) (hc : At cols d φ) {a b c f g : ℕ} {terms : List (ℕ × ℤ)}
    (ok : compare w cols a b c f g terms = true) : atColor φ a b c f g terms = true := by
  let F := faceList n a b
  let G := faceList n b c
  let O := faceList n a c
  let input := (profile cols F).add (profile cols G)
  let out := profile cols O
  let p := (input.total-out.total)/2
  let support := fitsMask w cols b
  let phase := ((negative cols f F ^^^ negative cols g G) ^^^ input.black.2) ^^^ out.black.2
  let u := gather φ F
  let v := gather φ G
  let t := gather φ O
  have hi : Represents input d (u.base.mul v.base) := (profile_at hc F).add (profile_at hc G)
  have ho : Represents out d t.base := profile_at hc O
  have hf : u.base.coeff = 1 := (profile_at hc F).coefficient
  have hg : v.base.coeff = 1 := (profile_at hc G).coefficient
  have sup : support.testBit d = fits b φ := fits_at hd hc b
  change (decide (input.total = out.total+2*p) && ((support &&& (input.black.1 ^^^ out.black.1)) == 0) &&
    agrees (poly w cols O terms)
      (branch w support (signed w phase ((2:ℤ)^p)) (const w (0:ℤ)))) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨powers,mask⟩,equal⟩ := ok
  have sn : Holds (signed w phase ((2:ℤ)^p)) d (if phase.testBit d then -((2:ℤ)^p) else 2^p) :=
    branch_at (bits := phase) hd (const_at hd _) (const_at hd _)
  have val := agrees_at equal (poly_at hd hc O terms) (branch_at (bits := support) hd sn (const_at hd (0:ℤ)))
  let q := (terms.map fun z => z.2 * signsAt z.1 t.signs).sum
  change q = if support.testBit d then (if phase.testBit d then -((2:ℤ)^p) else 2^p) else 0 at val
  rw [sup] at val
  apply decide_eq_true
  by_cases ha : fits a φ = true
  · by_cases hc' : fits c φ = true
    · have ot : signature φ a c = t := by simp [signature,ha,hc',t,O,faceList]
      rw [ot]
      cases hb : fits b φ with
      | false =>
        have z : q = 0 := by simpa only [hb,Bool.false_eq_true,ite_false] using val
        have zt : (t.combine terms).coeff = 0 := by change q * _ = 0; rw [z,zero_mul]
        simp [signature,ha,hb,hc',Signature.atDots,Weight.mul,Weight.reduce,Weight.zero,zt]
      | true =>
        have sf : signature φ a b = u := by simp [signature,ha,hb,u,F,faceList]
        have sg : signature φ b c = v := by simp [signature,hb,hc',v,G,faceList]
        rw [sf,sg]
        apply reduce_eq _ _ p
        · change (u.base.mul v.base).white + (u.base.mul v.base).black = t.base.white + t.base.black + 2*p
          rw [← hi.total,← ho.total,powers]
        · have eq := congrArg (fun s : ℕ => s.testBit d) mask
          simp only [Nat.testBit_and,Nat.testBit_xor,sup,hb,Bool.true_and,Nat.zero_testBit] at eq
          change low t.base.black = low (u.base.mul v.base).black
          rw [← ho.black.1,← hi.black.1]
          cases x : input.black.1.testBit d <;> cases y : out.black.1.testBit d <;> simp_all
        · change q * t.base.coeff = (2:ℤ)^p * sign (xor (high (u.base.mul v.base).black) (high t.base.black)) *
            ((signsAt f u.signs * u.base.coeff) * (signsAt g v.signs * v.base.coeff))
          rw [ho.coefficient,hf,hg,mul_one,mul_one,mul_one]
          have sign_as (k : ℤ) (s : Bool) : (if s then -k else k) = k * sign s := by cases s <;> simp [sign]
          have nf : sign ((negative cols f F).testBit d) = signsAt f u.signs := negative_at hc f F
          have ng : sign ((negative cols g G).testBit d) = signsAt g v.signs := negative_at hc g G
          rw [val,hb,ite_eq_left rfl,sign_as,← hi.black.2,← ho.black.2,← nf,← ng]
          simp only [phase,Nat.testBit_xor,sign_xor]
          ring
    · simp [signature,hc',Signature.combine,Signature.atDots,Weight.mul,Weight.zero,Weight.reduce]
  · simp [signature,ha,Signature.combine,Signature.atDots,Weight.mul,Weight.zero,Weight.reduce]

theorem vertical_sound {n a b c f g : ℕ} {terms : List (ℕ × ℤ)}
    (ok : vertical n a b c f g terms = true) : checkTriple n a b c f g terms = true := by
  let C := Cover.geometry n a c
  by_cases hw : C.roots.size ≤ 8
  · change (if C.roots.size ≤ 8 then _ else _) = true at ok
    rw [ite_eq_left hw] at ok
    obtain ⟨valid,eq⟩ := Bool.and_eq_true_iff.mp ok
    refine Bool.and_eq_true_iff.mpr ⟨valid,List.all_eq_true.mpr ?_⟩
    intro d mem
    have hd := List.mem_range.mp mem
    exact compare_sound hd (column_at C hw hd) eq
  · simpa only [vertical,show ¬ (Cover.geometry _ _ _).roots.size ≤ 8 from hw,ite_false] using ok

theorem slot_sound {s : Products.Stage} {i : ℕ} (ok : slot s i = true) : Products.colorSlot s i = true := by
  change (if entry s.slots i = 0 then true else _) = true
  by_cases h : entry s.slots i = 0
  · exact ite_eq_left h
  · simp only [slot,h,ite_false] at ok
    rw [ite_eq_right h]
    exact vertical_sound ok

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ProductPhase
