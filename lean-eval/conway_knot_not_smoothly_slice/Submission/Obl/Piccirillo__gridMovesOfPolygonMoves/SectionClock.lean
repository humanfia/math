import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.PhysicalCuts

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SlicedCycle

open Set

variable {V : Type*} (D : SlicedCycle V)

def ord (p : D.Node) := (D.slice p).toNat

theorem cast_ord (p : D.Node) : (D.ord p:ℤ)=D.slice p := by
  have bounds := D.owns_slice p
  unfold owns at bounds
  exact Int.toNat_of_nonneg (by omega)

theorem ord_start (e : V) : D.ord (D.start e)=D.level e := by
  apply (Nat.cast_injective (R := ℤ))
  rw [D.cast_ord,D.start_slice]

theorem ord_bounds (p : D.Node) :
    (D.level p.1≤D.ord p ∧ D.ord p<D.level (D.next p.1)) ∨
    (D.level (D.next p.1)<D.ord p ∧ D.ord p≤D.level p.1) := by
  have h := D.owns_slice p
  unfold owns at h
  rw [←D.cast_ord] at h
  exact_mod_cast h

theorem ord_step (p : D.Node) :
    (D.level p.1<D.level (D.next p.1) ∧ D.ord (D.perm p)=D.ord p+1) ∨
    (D.level (D.next p.1)<D.level p.1 ∧ D.ord p=D.ord (D.perm p)+1) := by
  have h := D.directed_slice_step p
  rw [←D.cast_ord,←D.cast_ord] at h
  have ne := D.sloped p.1
  split at h <;> omega

theorem interval_bounds (p : D.Node) :
    (D.level p.1≤D.ord p ∧ D.ord (D.perm p)≤D.level (D.next p.1) ∧ D.ord (D.perm p)=D.ord p+1) ∨
    (D.level (D.next p.1)≤D.ord (D.perm p) ∧ D.ord p≤D.level p.1 ∧ D.ord p=D.ord (D.perm p)+1) := by
  have := D.ord_step p
  have := D.ord_bounds p
  omega

def formal (p : D.Node) (s : ℝ) := (1-s)*(D.ord p:ℝ)+s*(D.ord (D.perm p):ℝ)

def physical (h : ℕ → ℝ) (p : D.Node) (s : ℝ) :=
  (1-s)*h (D.ord p)+s*h (D.ord (D.perm p))

theorem formal_owns (p : D.Node) {s : ℝ} (hs : s∈Ico 0 1) :
    ((D.level p.1:ℝ)≤D.formal p s ∧ D.formal p s<D.level (D.next p.1)) ∨
    ((D.level (D.next p.1):ℝ)<D.formal p s ∧ D.formal p s≤D.level p.1) := by
  rcases D.interval_bounds p with ⟨lo,hi,step⟩|⟨lo,hi,step⟩
  · left
    have f : D.formal p s=(D.ord p:ℝ)+s := by simp [formal,step]; ring
    rw [f]
    have l : (D.level p.1:ℝ)≤D.ord p := by exact_mod_cast lo
    have h : (D.ord p:ℝ)+1≤D.level (D.next p.1) := by exact_mod_cast step ▸ hi
    constructor <;> linarith only [l,h,hs.1,hs.2]
  · right
    have f : D.formal p s=(D.ord (D.perm p):ℝ)+(1-s) := by simp [formal,step]; ring
    rw [f]
    have l : (D.level (D.next p.1):ℝ)≤D.ord (D.perm p) := by exact_mod_cast lo
    have h : (D.ord (D.perm p):ℝ)+1≤D.level p.1 := by exact_mod_cast step ▸ hi
    constructor <;> linarith only [l,h,hs.1,hs.2]

theorem physical_bounds (h : ℕ → ℝ) (mono : Monotone h) (p : D.Node) {s : ℝ} (hs : s∈Icc 0 1) :
    D.physical h p s∈uIcc (h (D.level p.1)) (h (D.level (D.next p.1))) := by
  have middle {i j : ℕ} (le : i≤j) :
      (1-s)*h i+s*h j∈Icc (h i) (h j) := by
    have diff := sub_nonneg.mpr (mono le)
    exact ⟨by nlinarith [mul_nonneg hs.1 diff],by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) diff]⟩
  rcases D.interval_bounds p with ⟨lo,hi,step⟩|⟨lo,hi,step⟩
  · have mid := middle (show D.ord p≤D.ord (D.perm p) by omega)
    exact mem_uIcc_of_le ((mono lo).trans mid.1) (mid.2.trans (mono hi))
  · have lo' := mono lo
    have hi' := mono hi
    have step' := mono (show D.ord (D.perm p)≤D.ord p by omega)
    have diff := sub_nonneg.mpr step'
    apply mem_uIcc_of_ge <;> unfold physical <;> nlinarith [mul_nonneg hs.1 diff,mul_nonneg (sub_nonneg.mpr hs.2) diff]

theorem unique_formal (h : ℕ → ℝ) (mono : Monotone h) (p : D.Node) {s : ℝ} (hs : s∈Icc 0 1)
    {k : ℕ} (unique : ∀ i, h i=h k → i=k) (hit : D.physical h p s=h k) : D.formal p s=k := by
  rcases D.ord_step p with ⟨_,step⟩|⟨_,step⟩
  · have H := unique_interpolated_height h mono unique (⟨s,hs⟩ : unitInterval) (j := D.ord p)
      (by simpa only [physical,step] using hit)
    simp only [formal,step,Nat.cast_add_one]
    convert H using 1
    change _=(D.ord p:ℝ)+s
    ring
  · let r : unitInterval := ⟨1-s,by constructor <;> linarith [hs.1,hs.2]⟩
    have H := unique_interpolated_height h mono unique r (j := D.ord (D.perm p)) (by
      change (1-(1-s))*h (D.ord (D.perm p))+(1-s)*h (D.ord (D.perm p)+1)=h k
      rw [show 1-(1-s)=s by ring,add_comm]
      simpa only [physical,step] using hit)
    simp only [formal,step,Nat.cast_add_one]
    convert H using 1
    change _=(D.ord (D.perm p):ℝ)+(1-s)
    ring

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SlicedCycle
