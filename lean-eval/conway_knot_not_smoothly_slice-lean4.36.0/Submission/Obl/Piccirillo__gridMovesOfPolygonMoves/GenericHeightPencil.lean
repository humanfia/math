import Mathlib

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HeightPencil

open Set Function Filter
open scoped Topology

variable {V : Type*} [Fintype V]

private theorem dense_avoid (f : (V → ℝ) →L[ℝ] ℝ) (z : ℝ)
    (nonzero : ∃ x, f x ≠ 0) : Dense {u | f u ≠ z} := by
  obtain ⟨x,hx⟩ := nonzero
  have surj : Surjective f := fun y => ⟨(y/f x) • x, by simp [hx]⟩
  exact (dense_compl_singleton z).preimage (f.isOpenMap surj)

private def difference (a b : V) : (V → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) a - ContinuousLinearMap.proj b

omit [Fintype V] in
private theorem difference_nonzero {a b : V} (ne : a ≠ b) :
    ∃ x, difference a b x ≠ 0 := by
  classical
  refine ⟨fun i => if i = a then 1 else 0,?_⟩
  simp [difference, ne.symm]

omit [Fintype V] in
/-- Distinct unordered pairs define independent difference functionals. -/
private theorem independent_pair {a b c d : V} (ab : a ≠ b) (cd : c ≠ d)
    (ne : ¬ ((a=c ∧ b=d) ∨ (a=d ∧ b=c))) :
    ∃ x, difference a b x = 0 ∧ difference c d x ≠ 0 := by
  classical
  by_cases hc : c ≠ a ∧ c ≠ b
  · refine ⟨fun i => if i=c then 1 else 0,?_⟩
    simp [difference,hc.1.symm,hc.2.symm,cd.symm]
  · have hd : d ≠ a ∧ d ≠ b := by push Not at hc; constructor <;> rintro rfl <;> tauto
    refine ⟨fun i => if i=d then 1 else 0,?_⟩
    simp [difference,hd.1.symm,hd.2.symm,cd]

/-- The numbers assigned to distinct vertices are all distinct at the two
endpoints. At intermediate times, at most one unordered pair can be tied. -/
structure Generic (x d : V → ℝ) : Prop where
  start : Injective x
  finish : Injective (fun v => x v + d v)
  collision : ∀ (t : ℝ) (a b c e : V), a ≠ b → c ≠ e →
    x a + t*d a = x b + t*d b → x c + t*d c = x e + t*d e →
    (a=c ∧ b=e) ∨ (a=e ∧ b=c)

private theorem avoid_finite {ι : Type*} [Finite ι] (f : ι → (V → ℝ) →L[ℝ] ℝ)
    (z : ι → ℝ) (nz : ∀ i, ∃ x, f i x ≠ 0) :
    Dense {w | ∀ i, f i w ≠ z i} := by
  rw [Set.ofPred_forall]
  exact dense_iInter_of_isOpen (fun i => (isOpen_ne (x := z i)).preimage (f i).continuous)
    (fun i => dense_avoid _ _ (nz i))

/-- An arbitrarily small constant offset for each vertex puts an affine
height movie in general position. No vertex velocities have to be changed. -/
theorem dense_generic (x d : V → ℝ) : Dense {w | Generic (x+w) d} := by
  classical
  let P := {p : V × V // p.1 ≠ p.2}
  let D (p : P) := difference p.val.1 p.val.2
  let K := {p : P × P // D p.1 d ≠ 0 ∧ ¬ ((p.1.val.1=p.2.val.1 ∧ p.1.val.2=p.2.val.2) ∨
    (p.1.val.1=p.2.val.2 ∧ p.1.val.2=p.2.val.1))}
  let f (p : K) : (V → ℝ) →L[ℝ] ℝ := (D p.val.2 d) • D p.val.1 - (D p.val.1 d) • D p.val.2
  have nz (p : K) : ∃ w, f p w ≠ 0 := by
    obtain ⟨w,h,k⟩ := independent_pair p.val.1.property p.val.2.property p.property.2
    change D p.val.1 w=0 at h
    change D p.val.2 w≠0 at k
    refine ⟨w,?_⟩
    change D p.val.2 d * D p.val.1 w - D p.val.1 d * D p.val.2 w ≠ 0
    simp [h,p.property.1,k]
  let F : (P ⊕ P ⊕ K) → (V → ℝ) →L[ℝ] ℝ := Sum.elim D (Sum.elim D f)
  let z : P ⊕ P ⊕ K → ℝ := Sum.elim (fun p => -D p x)
    (Sum.elim (fun p => -(D p x+D p d)) (fun p => -f p x))
  apply (avoid_finite F z (by
    rintro (p|p|p)
    · exact difference_nonzero p.property
    · exact difference_nonzero p.property
    · exact nz p)).mono
  intro w avoid
  have left (p : P) : D p (x+w) ≠ 0 := by
    intro eq
    apply avoid (.inl p)
    change D p w = -D p x
    rw [map_add] at eq
    linarith
  refine ⟨fun {a b} e => by
    by_contra ne
    exact left ⟨(a,b),ne⟩ (sub_eq_zero.mpr e),?_,?_⟩
  · intro a b e
    by_contra ne
    let p : P := ⟨(a,b),ne⟩
    apply avoid (.inr (.inl p))
    change w a-w b = -(x a-x b+(d a-d b))
    change (x a+w a)+d a=(x b+w b)+d b at e
    linarith
  · intro t a b c e ab ce h₁ h₂
    by_contra ne
    let p : P := ⟨(a,b),ab⟩
    let q : P := ⟨(c,e),ce⟩
    have u : D p (x+w) + t * D p d = 0 := by
      change (x+w) a-(x+w) b + t*(d a-d b) = 0
      linarith only [h₁]
    have v : D q (x+w) + t * D q d = 0 := by
      change (x+w) c-(x+w) e + t*(d c-d e) = 0
      linarith only [h₂]
    have dp : D p d ≠ 0 := fun h => left p (by simpa [h] using u)
    let k : K := ⟨(p,q),dp,ne⟩
    have fk : f k (x+w) = 0 := by
      change D q d * D p (x+w) - D p d * D q (x+w) = 0
      linear_combination D q d * u - D p d * v
    rw [map_add] at fk
    apply avoid (.inr (.inr k))
    change f k w = - f k x
    linarith

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HeightPencil
