-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/PermutationPaths.lean.
-- Adapted from this LOT tree, o011 at 29ec25a, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/PermutationPaths.lean.
import Mathlib

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Function Equiv Equiv.Perm Set Filter

noncomputable section

variable {ι X : Type*} (p : Perm ι) (f : ι → ℝ → X)

namespace Circuit

/-- Consecutive intervals of length one traverse consecutive edges of a
permutation circuit. Integer times use the incoming end of the next edge. -/
def walk (a : ι) (t : ℝ) : X := f ((p ^ ⌊t⌋) a) (Int.fract t)

theorem walk_shift (a : ι) (j : ℤ) (t : ℝ) :
    walk p f a (t+j) = walk p f ((p^j) a) t := by
  simp only [walk,Int.floor_add_intCast,Int.fract_add_intCast,zpow_add,mul_apply]

theorem walk_edge (join : ∀ i, f i 1 = f (p i) 0) (a : ι) (j : ℤ) {u : ℝ}
    (hu : u ∈ Icc 0 1) : walk p f a (u+j) = f ((p^j) a) u := by
  rw [walk_shift]
  rcases eq_or_lt_of_le hu.2 with e|lt
  · subst u
    simp [walk,join]
  · simp only [walk,Int.floor_eq_zero_iff.mpr ⟨hu.1,lt⟩,zpow_zero,one_apply,
      Int.fract_eq_self.mpr ⟨hu.1,lt⟩]

theorem walk_range (join : ∀ i, f i 1 = f (p i) 0) (a : ι) :
    range (walk p f a) = ⋃ b : {i // p.SameCycle a i}, f b '' Icc 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact mem_iUnion_of_mem (⟨(p^⌊t⌋) a, ⌊t⌋,rfl⟩ : {i // p.SameCycle a i})
      (mem_image_of_mem _ ⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩)
  · intro x hx
    obtain ⟨⟨b,j,e⟩,u,hu,rfl⟩ := mem_iUnion.mp hx
    exact ⟨u+j,(walk_edge p f join a j hu).trans (congrArg (fun i => f i u) e)⟩

/-- Closed unit intervals in both time directions allow gluing continuous
edges even across integer times. -/
theorem walk_continuous [TopologicalSpace X] (join : ∀ i, f i 1 = f (p i) 0)
    (cont : ∀ i, ContinuousOn (f i) (Icc 0 1)) (a : ι) : Continuous (walk p f a) := by
  let D (j : ℤ) := Icc (j:ℝ) (j+1)
  have lf : LocallyFinite D := locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
    (tendsto_atBot_add_const_right _ 1 ((tendsto_intCast_atBot_iff (R := ℝ)).mpr tendsto_id))
  apply lf.continuous
  · exact eq_univ_of_forall (fun t => mem_iUnion_of_mem ⌊t⌋ ⟨Int.floor_le t,(Int.lt_floor_add_one t).le⟩)
  · exact fun _ => isClosed_Icc
  · intro j
    have sub {t : ℝ} (ht : t ∈ D j) : t-(j:ℝ) ∈ Icc 0 1 := by
      change (j:ℝ) ≤ t ∧ t ≤ j+1 at ht
      constructor <;> linarith [ht.1,ht.2]
    refine ((cont ((p^j) a)).comp (continuous_id.sub continuous_const).continuousOn (fun _ => sub)).congr ?_
    intro t ht
    change walk p f a t = f ((p^j) a) (t-(j:ℝ))
    simpa only [sub_add_cancel] using walk_edge p f join a j (sub ht)

def length (a : ι) := minimalPeriod p a

theorem length_pos [Finite ι] (a : ι) : 0 < length p a :=
  minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts a)

theorem walk_periodic (a : ι) : Periodic (walk p f a) (length p a : ℝ) := by
  intro t
  have h : (p ^ length p a) a = a := by
    rw [Equiv.Perm.coe_pow]
    exact isPeriodicPt_minimalPeriod p a
  rw [←Int.cast_natCast,walk_shift,zpow_natCast,h]

/-- Normalize the primitive circuit, traversed exactly once, to period one. -/
def loop (a : ι) (t : ℝ) : X := walk p f a (t * length p a)

theorem loop_periodic (a : ι) : Periodic (loop p f a) 1 := fun t => by
  simp only [loop,add_mul,one_mul]
  exact walk_periodic p f a _

theorem loop_range [Finite ι] (a : ι) : range (loop p f a) = range (walk p f a) := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact mem_range_self _
  · rintro ⟨t,rfl⟩
    exact ⟨t/(length p a:ℝ),by simp [loop,(Nat.cast_pos.mpr (length_pos p a) : 0 < (_:ℝ)).ne']⟩

theorem loop_continuous [TopologicalSpace X] (join : ∀ i, f i 1 = f (p i) 0)
    (cont : ∀ i, ContinuousOn (f i) (Icc 0 1)) (a : ι) : Continuous (loop p f a) :=
  (walk_continuous p f join cont a).comp (continuous_id.mul continuous_const)

theorem walk_injOn (unique : ∀ {a b t u}, t ∈ Ico (0:ℝ) 1 → u ∈ Ico (0:ℝ) 1 →
    f a t = f b u → a = b ∧ t = u) (a : ι) :
    InjOn (walk p f a) (Ico 0 (length p a : ℝ)) := by
  intro t ht u hu he
  obtain ⟨jump,time⟩ := unique ⟨Int.fract_nonneg t,Int.fract_lt_one t⟩
    ⟨Int.fract_nonneg u,Int.fract_lt_one u⟩ he
  have nonneg {s : ℝ} (h : s ∈ Ico 0 (length p a:ℝ)) := Int.floor_nonneg.mpr h.1
  have bound {s : ℝ} (h : s ∈ Ico 0 (length p a:ℝ)) : ⌊s⌋.toNat < length p a := by
    have hs : ⌊s⌋ < (length p a : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h.2)
    have := nonneg h
    omega
  have ej (s : ℝ) (hs : s ∈ Ico 0 (length p a:ℝ)) :
      (p ^ ⌊s⌋) a = p^[⌊s⌋.toNat] a := by
    calc
      _ = (p ^ ((⌊s⌋.toNat:ℕ):ℤ)) a := by rw [Int.toNat_of_nonneg (nonneg hs)]
      _ = _ := by rw [zpow_natCast,Equiv.Perm.coe_pow]
  rw [ej t ht,ej u hu] at jump
  have en := iterate_injOn_Iio_minimalPeriod (f := ⇑p) (x := a) (bound ht) (bound hu) jump
  have jf : ⌊t⌋ = ⌊u⌋ := by have := nonneg ht; have := nonneg hu; omega
  rw [←Int.floor_add_fract t,←Int.floor_add_fract u,jf,time]

theorem loop_injOn [Finite ι] (unique : ∀ {a b t u}, t ∈ Ico (0:ℝ) 1 → u ∈ Ico (0:ℝ) 1 →
    f a t = f b u → a = b ∧ t = u) (a : ι) : InjOn (loop p f a) (Ico 0 1) := by
  intro t ht u hu e
  have pos : 0 < (length p a:ℝ) := Nat.cast_pos.mpr (length_pos p a)
  have mem {s : ℝ} (h : s ∈ Ico 0 1) : s * length p a ∈ Ico 0 (length p a:ℝ) :=
    ⟨mul_nonneg h.1 pos.le,by simpa using mul_lt_mul_of_pos_right h.2 pos⟩
  exact mul_right_cancel₀ pos.ne' (walk_injOn p f unique a (mem ht) (mem hu) e)

/-- Changing the marked starting edge of a primitive circuit acts on its
normalized parameter by translation. -/
theorem loop_translate [Finite ι] {a b : ι} (h : p.SameCycle a b) :
    ∃ c : ℝ, ∀ t, loop p f b t = loop p f a (t+c) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  have len : length p ((p^n) a) = length p a := by
    rw [Equiv.Perm.coe_pow]
    exact minimalPeriod_apply_iterate (p.injective.mem_periodicPts a) n
  have nz : (length p a:ℝ) ≠ 0 := (Nat.cast_pos.mpr (length_pos p a)).ne'
  refine ⟨(n:ℝ)/length p a,fun t => ?_⟩
  simp only [loop,len,add_mul,div_mul_cancel₀ _ nz]
  exact (by simpa using (walk_shift p f a (n:ℤ) (t*length p a)).symm)

end Circuit
end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
