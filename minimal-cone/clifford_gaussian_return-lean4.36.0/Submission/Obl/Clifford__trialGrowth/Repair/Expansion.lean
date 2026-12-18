import Submission.Obl.Clifford__trialGrowth.Repair.Degree

/-! ## Extracting the first two coefficients in one distinguished variable

The other inputs are treated as parameters, even if they too depend on s.
The two successive divided differences are polynomial with the original
weighted degree bound. Only their existence is needed.
-/

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair

structure Expansion where
  n : ℕ
  f : Pt → ℝ
  c : Pt → ℝ
  l : Pt → ℝ
  hf : Deg n f
  hc : Deg n c
  hl : Deg n l
  split : ∃ a b : Pt → ℝ, Deg n a ∧ Deg n b ∧
    ∀ p, f p = c p + p.1 * a p ∧ a p = l p + p.1 * b p

namespace Expansion

def parameter {n : ℕ} {f : Pt → ℝ} (h : Deg n f) : Expansion :=
  let z := (Deg.const (0:ℝ)).mono (Nat.zero_le n)
  ⟨n,f,f,fun _ => 0,h,h,z,_,_,z,z,by simp⟩

def number (a : ℝ) := parameter (Deg.const a)

def radial : Expansion :=
  let o := (Deg.const (1:ℝ)).mono (Nat.zero_le 1)
  let z := (Deg.const (0:ℝ)).mono (Nat.zero_le 1)
  ⟨1,Prod.fst,fun _ => 0,fun _ => 1,Deg.fst,z,o,_,_,o,z,by simp⟩

def plus (p q : Expansion) : Expansion := by
  refine ⟨_,_,_,_,p.hf.add q.hf,p.hc.add q.hc,p.hl.add q.hl,?_⟩
  obtain ⟨a,b,ha,hb,ep⟩ := p.split
  obtain ⟨c,d,hc,hd,eq⟩ := q.split
  refine ⟨_,_,ha.add hc,hb.add hd,fun x => ?_⟩
  rw [(ep x).1,(eq x).1,(ep x).2,(eq x).2]
  constructor <;> ring

def minus (p q : Expansion) : Expansion := by
  refine ⟨_,_,_,_,p.hf.sub q.hf,p.hc.sub q.hc,p.hl.sub q.hl,?_⟩
  obtain ⟨a,b,ha,hb,ep⟩ := p.split
  obtain ⟨c,d,hc,hd,eq⟩ := q.split
  refine ⟨_,_,ha.sub hc,hb.sub hd,fun x => ?_⟩
  rw [(ep x).1,(eq x).1,(ep x).2,(eq x).2]
  constructor <;> ring

def times (p q : Expansion) : Expansion := by
  refine ⟨_,_,_,_,p.hf.mul q.hf,p.hc.mul q.hc,
    ((p.hl.mul q.hc).add (p.hc.mul q.hl)).mono (max_le le_rfl le_rfl),?_⟩
  obtain ⟨a,b,ha,hb,ep⟩ := p.split
  obtain ⟨c,d,hc,hd,eq⟩ := q.split
  refine ⟨_,_,((ha.mul q.hf).add (p.hc.mul hc)).mono (max_le le_rfl le_rfl),
    (((hb.mul q.hf).add (p.hl.mul hc)).add (p.hc.mul hd)).mono
      (max_le (max_le le_rfl le_rfl) le_rfl),fun x => ?_⟩
  rw [(ep x).1,(eq x).1,(ep x).2,(eq x).2]
  constructor <;> ring

scoped instance : Add Expansion := ⟨plus⟩
scoped instance : Sub Expansion := ⟨minus⟩
scoped instance : Mul Expansion := ⟨times⟩
scoped instance : SMul ℤ Expansion := ⟨fun k p => times (number k) p⟩

variable (p q : Expansion) (k : ℤ) (x : Pt)

theorem plus_n : (p + q).n = max p.n q.n := rfl
theorem minus_n : (p - q).n = max p.n q.n := rfl
theorem times_n : (p * q).n = p.n + q.n := rfl
theorem smul_n : (k • p).n = 0 + p.n := rfl

theorem plus_c : (p + q).c x = p.c x + q.c x := rfl
theorem minus_c : (p - q).c x = p.c x - q.c x := rfl
theorem times_c : (p * q).c x = p.c x * q.c x := rfl
theorem smul_c : (k • p).c x = k * p.c x := rfl

theorem plus_l : (p + q).l x = p.l x + q.l x := rfl
theorem minus_l : (p - q).l x = p.l x - q.l x := rfl
theorem times_l : (p * q).l x = p.l x * q.c x + p.c x * q.l x := rfl
theorem smul_l : (k • p).l x = 0 * p.c x + k * p.l x := rfl

theorem plus_f : (p + q).f x = p.f x + q.f x := rfl
theorem minus_f : (p - q).f x = p.f x - q.f x := rfl
theorem times_f : (p * q).f x = p.f x * q.f x := rfl
theorem smul_f : (k • p).f x = k * p.f x := rfl

theorem divide (a : ∀ x, p.c x = 0) (b : ∀ x, p.l x = 0) :
    ∃ r, Deg p.n r ∧ ∀ x, p.f x = x.1^2 * r x := by
  obtain ⟨f,g,_,hg,he⟩ := p.split
  exact ⟨g,hg,fun x => by rw [(he x).1,(he x).2,a,b]; ring⟩

end Expansion
end Submission.Obl.Clifford__trialGrowth.Repair
