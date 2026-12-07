-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/JointPhaseLaws.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.JointPhase
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectorLaws

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.JointPhase

open DiskValue Vectors ProductPhase

private theorem zero_channel (w b : Bool) : channel w b 0 = {} := by cases w <;> cases b <;> rfl

private theorem low_number (k : ℕ) : (low k).toNat = k%2 := by
  by_cases h : k%2=1
  · simp [low,h]
  · simp [low,show k%2=0 by omega]

theorem normalized (v : Weight) :
    v.coefficients = component (v.white+v.black) (low v.black) (v.coeff * sign (high v.black)) := by
  have wp : xor (low (v.white+v.black)) (low v.black) = low v.white := by
    rw [(add_bits _ _).1]
    cases low v.white <;> cases low v.black <;> rfl
  have exp : (v.white + v.black - (low v.white).toNat - (low v.black).toNat)/2 =
      v.white/2+v.black/2 := by rw [low_number,low_number]; omega
  simp only [component,wp,exp]
  by_cases c : v.coeff = 0
  · simp [Weight.coefficients,Weight.reduce,c,Weight.zero,zero_channel]
  · simp only [Weight.coefficients,Weight.reduce,ite_eq_right c,scalar]
    have lo (k : ℕ) : low k = (if k%2=0 then false else true) := by
      by_cases h : k%2 = 0
      · simp [low,h]
      · simp [low,show k%2=1 by omega]
    by_cases w : v.white%2=0 <;> by_cases b : v.black%2=0 <;>
      simp [channel,lo,w,b]

theorem cells_at {w d neg : ℕ} {p : Profile} {cs : Cells ℤ} {z : ℤ} (hd : d < 2^w)
    (hc : Holds cs d z) {v : Weight} (power : p.total = v.white+v.black)
    (bits : reads p.black d v.black) (coef : v.coeff = z * sign (neg.testBit d)) :
    Holds (cells w p neg cs) d v.coefficients := by
  let s := (neg ^^^ p.black.2).testBit d
  have hs : Holds (signed w (neg ^^^ p.black.2) 1) d (sign s) := by
    change Holds _ d (if ((neg ^^^ p.black.2).testBit d) then -1 else 1)
    exact branch_at hd (const_at hd _) (const_at hd _)
  have hz := zip_at (·*·) hc hs
  have hb := branch_at (bits := p.black.1) hd (map_at (component p.total true) hz)
    (map_at (component p.total false) hz)
  rw [normalized,← power,coef]
  cases l : low v.black <;> simpa [cells,bits.1,l,s,Nat.testBit_xor,bits.2,sign_xor,mul_assoc] using hb

structure DiskForm.Reads (D : DiskForm) (d : ℕ) (s : Signature) : Prop where
  supported : D.support.testBit d = true → Represents D.powers d s.base
  zero : D.support.testBit d = false → s.base.coeff = 0
  dotted : D.support.testBit d = true → ∀ k, sign ((D.dotted k).testBit d) = signsAt k s.signs

theorem form_reads {n w d : ℕ} {cols : PortBits n} {φ : Color n} (hd : d < 2^w)
    (hc : At cols d φ) (a b : ℕ) : (form w cols a b).Reads d (signature φ a b) := by
  have h : (form w cols a b).support.testBit d = (fits a φ && fits b φ) := by
    simp only [form,Nat.testBit_and,fits_at hd hc]
  constructor
  · intro hv
    rw [h] at hv
    simpa only [signature,hv,ite_true,form,faceList] using profile_at hc (faceList n a b)
  · intro hv
    rw [h] at hv
    simp [signature,hv,Weight.zero]
  · intro hv k
    rw [h] at hv
    have shape : signature φ a b = gather φ (faceList n a b) := by simp only [signature,hv,ite_true,faceList]
    rw [shape]
    exact negative_at hc k (faceList n a b)

theorem rowPoly_at {w d : ℕ} (hd : d < 2^w) {D : DiskForm} {s : Signature}
    (S : D.Reads d s) (h : D.support.testBit d = true) (terms : List (ℕ × ℤ)) :
    Holds (rowPoly w D terms) d ((terms.map fun p => p.2 * signsAt p.1 s.signs).sum) := by
  induction terms with
  | nil => exact const_at hd 0
  | cons p ts ih =>
    rcases p with ⟨k,z⟩
    have a := branch_at (bits := D.dotted k) hd (const_at hd (-z)) (const_at hd z)
    have eq : (if (D.dotted k).testBit d then -z else z) = z * signsAt k s.signs := by
      rw [← S.dotted h k]
      cases (D.dotted k).testBit d <;> simp [sign]
    rw [eq] at a
    exact zip_at (·+·) a ih

private theorem coeff_zero {v : Weight} (h : v.coeff = 0) : v.coefficients = {} := by
  simp [Weight.coefficients,Weight.reduce,h,Weight.zero]

theorem output_at {w d : ℕ} (hd : d < 2^w) {D : DiskForm} {s : Signature}
    (S : D.Reads d s) (factor : ℤ) (ts : List (ℕ × ℤ)) :
    Holds (output w D factor ts) d ((s.combine ts).scaleBy factor).coefficients := by
  cases hv : D.support.testBit d with
  | false =>
    have z : ((s.combine ts).scaleBy factor).coeff = 0 := by simp [Weight.scaleBy,Signature.combine,S.zero hv]
    rw [coeff_zero z]
    exact restrict_at (const_at hd _) (by simp [Parity.full,hd,hv]) |> fun ⟨p,hm,hb,he⟩ =>
      ⟨p,List.mem_append_right _ hm,hb,he⟩
  | true =>
    have p := S.supported hv
    have q := map_at (factor*·) (rowPoly_at hd S hv ts)
    have out := cells_at (neg := 0) hd q (v := (s.combine ts).scaleBy factor) p.total p.black
      (by simp [Weight.scaleBy,Signature.combine,p.coefficient,sign])
    obtain ⟨k,hm,hb,he⟩ := restrict_at out hv
    exact ⟨k,List.mem_append_left _ hm,hb,he⟩

structure Tracks (p : Profile) (d : ℕ) (v : Weight) : Prop where
  total : p.total = v.white + v.black
  bits : reads p.black d v.black

theorem fixed_at {w d : ℕ} (hd : d < 2^w) (v : Weight) : Tracks (fixed w v) d v := by
  refine ⟨rfl,?_⟩
  cases l : low v.black <;> cases h : high v.black <;> simp [fixed,reads,l,h,Parity.full,hd]

theorem Tracks.mul {p q : Profile} {d : ℕ} {a b : Weight} (hp : Tracks p d a) (hq : Tracks q d b) :
    Tracks (p.add q) d (a.mul b) where
  total := by simp only [Profile.add,Weight.mul,hp.total,hq.total]; omega
  bits := plus_reads hp.bits hq.bits

theorem term_at {w d eq : ℕ} (hd : d < 2^w) {P Q : DiskForm} {a b : Signature}
    (A : eq.testBit d = true → P.Reads d a) (B : eq.testBit d = true → Q.Reads d b)
    (f : ℕ) (left right : Weight) :
    Holds (term w eq P Q f left right) d
      (if eq.testBit d then ((((left.mul (a.atDots f)).mul (b.atDots 0)).mul right).coefficients) else {}) := by
  let mask := (eq &&& P.support) &&& Q.support
  let power := (((fixed w left).add P.powers).add Q.powers).add (fixed w right)
  let neg := P.dotted f ^^^ Q.dotted 0
  let H := (((left.mul (a.atDots f)).mul (b.atDots 0)).mul right)
  change Holds (branch w mask (cells w power neg (const w (left.coeff*right.coeff))) (const w {})) d
    (if eq.testBit d then H.coefficients else {})
  have rest (m : mask.testBit d = false) :
      Holds (branch w mask (cells w power neg (const w (left.coeff*right.coeff))) (const w {})) d {} := by
    have hv : (Parity.full w ^^^ mask).testBit d = true := by simp [Parity.full,hd,m]
    obtain ⟨p,hm,hb,he⟩ := restrict_at (const_at hd ({} : Coefficients)) hv
    exact ⟨p,List.mem_append_right _ hm,hb,he⟩
  cases e : eq.testBit d with
  | false => exact rest (by simp [mask,Nat.testBit_and,e])
  | true =>
    have A := A e
    have B := B e
    change Holds _ d H.coefficients
    by_cases both : P.support.testBit d = true ∧ Q.support.testBit d = true
    · have ⟨ha,hb⟩ := both
      have ca := A.supported ha
      have cb := B.supported hb
      have ta : Tracks P.powers d (a.atDots f) := ⟨ca.total,ca.black⟩
      have tb : Tracks Q.powers d (b.atDots 0) := ⟨cb.total,cb.black⟩
      have hp : Tracks power d H := (((fixed_at hd left).mul ta).mul tb).mul (fixed_at hd right)
      have coeff : H.coeff = (left.coeff*right.coeff) * sign (neg.testBit d) := by
        simp only [H,Weight.mul,Signature.atDots,ca.coefficient,cb.coefficient,mul_one,neg,Nat.testBit_xor,sign_xor,A.dotted ha,B.dotted hb]
        ring
      have out := cells_at hd (const_at hd (left.coeff*right.coeff)) hp.total hp.bits coeff
      have m : mask.testBit d = true := by simp [mask,Nat.testBit_and,e,ha,hb]
      obtain ⟨k,hm,hb,he⟩ := restrict_at out m
      exact ⟨k,List.mem_append_left _ hm,hb,he⟩
    · have m : mask.testBit d = false := by
        cases u : P.support.testBit d <;> cases v : Q.support.testBit d <;> simp_all [mask,Nat.testBit_and]
      have hz : H.coeff = 0 := by
        rcases not_and_or.mp both with h|h
        · have z := A.zero (Bool.eq_false_iff.mpr h)
          simp [H,Weight.mul,Signature.atDots,z]
        · have z := B.zero (Bool.eq_false_iff.mpr h)
          simp [H,Weight.mul,Signature.atDots,z]
      rw [coeff_zero hz]
      exact rest m

/-- Each supplied profile reads the physical disk or the common-color relation
at the chosen exterior coloring. -/
structure Blocks.Reads (P : Blocks) (d : ℕ) (l : Layout) (a b r s : ℕ) (A B : Joint.Side)
    (φ : Color l.outerPorts.length) : Prop where
  out : P.out.Reads d (signature φ A.matching B.matching)
  old : ∀ u v, (P.same u v).testBit d = true → (P.old u).Reads d (signature (n := l.oldSize) (fun i => A.color φ u i.val) a b)
  leaf : ∀ u v, (P.same u v).testBit d = true → (P.leaf u).Reads d (signature (n := l.size-l.oldSize) (fun i => A.color φ u (l.oldSize+i.val)) r s)
  same : ∀ u v, (P.same u v).testBit d = (List.range l.size).all (fun j => A.color φ u j == B.color φ v j)

theorem blocks_read (l : Layout) (a b r s : ℕ) (A B : Joint.Side) {w d : ℕ}
    {cols : PortBits l.outerPorts.length} {φ : Color l.outerPorts.length} (hd : d < 2^w) (hc : At cols d φ) :
    (blocks l a b r s A B w cols).Reads d l a b r s A B φ where
  out := form_reads hd hc _ _
  old u _ _ := form_reads hd (fun j => portMask_at hd hc A u j.val) _ _
  leaf u _ _ := form_reads hd (fun j => portMask_at hd hc A u (l.oldSize+j.val)) _ _
  same u v := by simp only [blocks,meet_at hd,eqMask_at hd,portMask_at hd hc]

theorem factors_at {w d : ℕ} (hd : d < 2^w) {P : Blocks} {l : Layout} {a b r s : ℕ}
    {A B : Joint.Side} {φ : Color l.outerPorts.length} (h : P.Reads d l a b r s A B φ)
    (f x y u v : ℕ) :
    Holds (factors w P A.count B.count f x y u v) d (Joint.summand l a b r s f x y A B φ u v).coefficients := by
  have H := term_at (eq := P.same u v) hd (h.old u v) (h.leaf u v) f
    (tensorWeight false B.count v y) (tensorWeight true A.count u x)
  rw [h.same,signature_at,signature_at] at H
  have sews (c : Bool) (v : Weight) : (if c then v.coefficients else {}) =
      (if c then v else Weight.zero).coefficients := by cases c <;> rfl
  rw [sews] at H
  exact H

/-- The ordinary output row agrees with the sum of the signed Fourier terms
for any profiles satisfying the physical read equations. -/
theorem rowCheck_sound {w d : ℕ} (hd : d < 2^w) {P : Blocks} {l : Layout} {a b r s : ℕ}
    {A B : Joint.Side} {φ : Color l.outerPorts.length} (h : P.Reads d l a b r s A B φ)
    (f x y : ℕ) (terms : List (ℕ × ℕ × ℤ)) (ok : rowCheck w P A.count B.count f x y terms = true) :
    Joint.colorCheck l a b r s f x y A B terms φ = true := by
  let ts := terms.filterMap fun (i,k,z) => if i = x then some (k,z) else none
  have out := output_at hd h.out (2^(A.count+B.count)) ts
  let ps := (List.range (2^A.count)).flatMap fun u => (List.range (2^B.count)).map (Prod.mk u)
  have summands (qs : List (ℕ × ℕ)) : Holds
      (sumCells w (qs.map (fun q => factors w P A.count B.count f x y q.1 q.2))) d
      (Coefficients.total (qs.map (fun q => (Joint.summand l a b r s f x y A B φ q.1 q.2).coefficients))) := by
    induction qs with
    | nil => exact const_at hd _
    | cons q qs ih => exact zip_at Coefficients.add (factors_at hd h f x y q.1 q.2) ih
  have eq := agrees_at ok out (summands ps)
  simp only [ps,List.map_flatMap,List.map_map,Function.comp_def] at eq
  exact decide_eq_true eq

theorem joint_sound (l : Layout) (a b r s f y : ℕ) (A B : Joint.Side) (ts : List (ℕ × ℕ × ℤ))
    (ok : joint l a b r s f y A B ts = true) : Joint.liftCheck l a b r s f y A B ts = true := by
  let C := Cover.geometry l.outerPorts.length A.matching B.matching
  by_cases h : C.roots.size ≤ 8
  · change (if C.roots.size ≤ 8 then _ else _) = true at ok
    rw [ite_eq_left h] at ok
    obtain ⟨valid,rows⟩ := Bool.and_eq_true_iff.mp ok
    refine Bool.and_eq_true_iff.mpr ⟨valid,List.all_eq_true.mpr ?_⟩
    intro x hx
    apply List.all_eq_true.mpr
    intro d hd
    have lt := List.mem_range.mp hd
    exact rowCheck_sound lt (blocks_read _ _ _ _ _ _ _ lt (column_at C h lt)) _ _ _ _
      (List.all_eq_true.mp rows x hx)
  · simpa only [joint,show ¬ (Cover.geometry _ _ _).roots.size ≤ 8 from h,ite_false] using ok

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.JointPhase
