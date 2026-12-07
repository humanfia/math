import Mathlib

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

/-- Interpolate each gap of a physical ruler in N equal parts. Below index
zero the ruler stays at its initial height. -/
noncomputable def interpolatePlanes (f : ℕ → ℝ) (N : ℕ+) (i : ℤ) : ℝ :=
  let j := i.toNat
  let b := j/N.val
  let u := ((j%N.val:ℕ):ℝ)/N.val
  (1-u)*f b + u*f (b+1)

private theorem interpolate_inside (f : ℕ → ℝ) (N : ℕ+) (b k : ℕ) (lt : k<N.val) :
    interpolatePlanes f N ((b:ℤ)*N.val+k)=(1-(k:ℝ)/N.val)*f b+((k:ℝ)/N.val)*f (b+1) := by
  have ik : (b:ℤ)*N.val+k=((N.val*b+k:ℕ):ℤ) := by push_cast; ring
  have pos : 0<N.val := N.2
  have div : (N.val*b+k)/N.val=b := (Nat.mul_add_div pos b k).trans (by rw [Nat.div_eq_of_lt lt,add_zero])
  simp only [interpolatePlanes,ik,Int.toNat_natCast,div,Nat.mul_add_mod,Nat.mod_eq_of_lt lt]

theorem interpolatePlanes_offset (f : ℕ → ℝ) (N : ℕ+) (b k : ℕ) (hk : k≤N.val) :
    interpolatePlanes f N ((b:ℤ)*N.val+k)=(1-(k:ℝ)/N.val)*f b+((k:ℝ)/N.val)*f (b+1) := by
  rcases hk.lt_or_eq with lt|rfl
  · exact interpolate_inside f N b k lt
  · have nn : (N.val:ℝ)≠0 := by exact_mod_cast N.2.ne'
    have atZero := interpolate_inside f N (b+1) 0 N.2
    rw [show (b:ℤ)*N.val+N.val=((b+1:ℕ):ℤ)*N.val+0 by push_cast; ring]
    simpa [nn] using atZero

theorem interpolatePlanes_multiple (f : ℕ → ℝ) (N : ℕ+) (b : ℕ) :
    interpolatePlanes f N ((b:ℤ)*N.val)=f b := by simpa using interpolate_inside f N b 0 N.2

private theorem interpolate_succ (f : ℕ → ℝ) (N : ℕ+) (j : ℕ) :
    interpolatePlanes f N (j+1:ℕ)-interpolatePlanes f N j =
      (f (j/N.val+1)-f (j/N.val))/(N.val:ℝ) := by
  let b := j/N.val
  let k := j%N.val
  have step : (j:ℤ)=(b:ℤ)*N.val+k := by
    exact_mod_cast (Nat.mul_comm N.val b ▸ Nat.div_add_mod j N.val).symm
  have low := interpolatePlanes_offset f N b k (Nat.mod_lt j N.2).le
  have high := interpolatePlanes_offset f N b (k+1) (Nat.mod_lt j N.2)
  have plus : ((j+1:ℕ):ℤ)=(b:ℤ)*N.val+(k+1:ℕ) := by push_cast; linarith
  rw [plus,step,high,low]
  change _=(f (b+1)-f b)/_
  push_cast
  ring

theorem interpolatePlanes_mono {f : ℕ → ℝ} (hf : Monotone f) (N : ℕ+) :
    Monotone (interpolatePlanes f N) := by
  have m : Monotone (fun j : ℕ => interpolatePlanes f N j) := by
    apply monotone_nat_of_le_succ
    intro j
    apply sub_nonneg.mp
    rw [interpolate_succ]
    exact div_nonneg (sub_nonneg.mpr (hf (Nat.le_succ _))) (Nat.cast_nonneg _)
  intro i j le
  simpa only [interpolatePlanes,Int.toNat_natCast] using m (Int.toNat_le_toNat le)

theorem interpolatePlanes_strict {f : ℕ → ℝ} (hf : StrictMono f) (N : ℕ+) :
    StrictMono (fun j : ℕ => interpolatePlanes f N j) := by
  apply strictMono_nat_of_lt_succ
  intro j
  apply sub_pos.mp
  rw [interpolate_succ]
  exact div_pos (sub_pos.mpr (hf (Nat.lt_succ_self _))) (by exact_mod_cast N.2)

theorem interpolatePlanes_continuous {T : Type*} [TopologicalSpace T] (f : T → ℕ → ℝ)
    (hf : ∀ j, Continuous (fun t => f t j)) (N : ℕ+) (i : ℤ) :
    Continuous (fun t => interpolatePlanes (f t) N i) := by
  unfold interpolatePlanes
  exact (continuous_const.mul (hf _)).add (continuous_const.mul (hf _))

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
