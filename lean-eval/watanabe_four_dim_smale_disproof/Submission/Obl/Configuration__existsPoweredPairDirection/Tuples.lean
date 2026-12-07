import Mathlib

namespace Submission.Obl.Configuration__existsPoweredPairDirection

noncomputable section

variable {α β M N : Type*}

def tupleSum [Fintype M] (a : M → α) : α →₀ ℤ := ∑ i, Finsupp.single (a i) 1

theorem tupleSum_append {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    tupleSum (Fin.append a b) = tupleSum a + tupleSum b := by
  simp only [tupleSum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem tupleSum_const (m : ℕ) (x : α) :
    tupleSum (fun _ : Fin m ↦ x) = Finsupp.single x (m : ℤ) := by
  simp [tupleSum, Finsupp.smul_single]

theorem signed_tuples (b : α →₀ ℤ) :
    ∃ (m n : ℕ) (p : Fin m → α) (q : Fin n → α), b = tupleSum p - tupleSum q := by
  induction b using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, Fin.elim0, Fin.elim0, by simp⟩
  | add b c hb hc =>
    obtain ⟨m,n,p,q,rfl⟩ := hb
    obtain ⟨l,k,s,t,rfl⟩ := hc
    exact ⟨m+l,n+k,Fin.append p s,Fin.append q t, by simp only [tupleSum_append]; abel⟩
  | single x k =>
    cases k with
    | ofNat m => exact ⟨m,0,fun _ ↦ x, Fin.elim0, by simp [tupleSum]⟩
    | negSucc m => exact ⟨0,m+1,Fin.elim0,fun _ ↦ x, by
        rw [tupleSum_const]
        simp [tupleSum,Int.negSucc_eq,Finsupp.single_neg]⟩

theorem tupleSum_map [Fintype M] (r : α → β) (a : M → α) :
    Finsupp.mapDomain r (tupleSum a) = tupleSum (r ∘ a) := by
  simp [tupleSum, Finsupp.mapDomain_finsetSum]

theorem tupleSum_option [Fintype M] (x : α) (a : M → α) :
    tupleSum (fun i : Option M ↦ i.elim x a) = Finsupp.single x 1 + tupleSum a := by
  rw [tupleSum,Fintype.sum_option]
  rfl

theorem tupleSum_coeff [Fintype M] (a : M → α) (x : α) [Fintype {i // a i = x}] :
    (tupleSum a) x = (Fintype.card {i // a i = x} : ℤ) := by
  classical
  simp [tupleSum, Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype, Finset.sum_boole]

theorem tuple_equiv [Fintype M] [Fintype N] {a : M → α} {b : N → α}
    (h : tupleSum a = tupleSum b) : ∃ e : M ≃ N, ∀ i, a i = b (e i) := by
  classical
  have hc (x : α) : Fintype.card {i // a i = x} = Fintype.card {i // b i = x} := by
    have hh := DFunLike.congr_fun h x
    rw [tupleSum_coeff,tupleSum_coeff] at hh
    exact_mod_cast hh
  let e (x : α) := Fintype.equivOfCardEq (hc x)
  exact ⟨Equiv.ofFiberEquiv e, fun i ↦ (Equiv.ofFiberEquiv_map e i).symm⟩

/-- A signed filling is a pair of tuples whose restrictions to each face are
permutations. On the distinguished face the two specified simplices exchange places. -/
theorem paired_faces {r : ℕ} (d : Fin (r+2) → β → α) (x y : α)
    (B : β →₀ ℤ)
    (h₀ : Finsupp.mapDomain (d 0) B = Finsupp.single x 1 - Finsupp.single y 1)
    (hs : ∀ i : Fin (r+1), Finsupp.mapDomain (d i.succ) B = 0) :
    ∃ (m : ℕ) (a b : Fin m → β),
      (∃ e : Equiv.Perm (Option (Fin m)), ∀ j : Option (Fin m),
        j.elim y (d 0 ∘ a) = (e j).elim x (d 0 ∘ b)) ∧
      ∀ i : Fin (r+1), ∃ e : Equiv.Perm (Fin m), ∀ j, d i.succ (a j) = d i.succ (b (e j)) := by
  obtain ⟨m,n,a,b,rfl⟩ := signed_tuples B
  simp only [Finsupp.mapDomain_sub,tupleSum_map,sub_eq_zero] at hs
  obtain ⟨e,_⟩ := tuple_equiv (hs 0)
  have hmn : m = n := by simpa using Fintype.card_congr e
  subst n
  refine ⟨m,a,b,tuple_equiv (a := fun j : Option (Fin m) ↦ j.elim y (d 0 ∘ a))
    (b := fun j : Option (Fin m) ↦ j.elim x (d 0 ∘ b)) ?_,fun i ↦ tuple_equiv (hs i)⟩
  rw [tupleSum_option,tupleSum_option]
  simp only [Finsupp.mapDomain_sub,tupleSum_map] at h₀
  rw [sub_eq_sub_iff_add_eq_add] at h₀
  simpa only [add_comm] using h₀

end
end Submission.Obl.Configuration__existsPoweredPairDirection
