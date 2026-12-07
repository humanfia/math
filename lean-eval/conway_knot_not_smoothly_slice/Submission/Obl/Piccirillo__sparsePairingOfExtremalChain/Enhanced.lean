import Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.Checker

namespace Submission.Obl.Piccirillo__sparsePairingOfExtremalChain

open Submission.Lib BraidLee SparseLeePairing
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

variable {b : KnotBraid}

abbrev Entries (b : KnotBraid) := List (Enhancement b × ℤ)

def encode (v : Entries b) : Chain := v.map fun x => (key x.1, x.2)

/-- Evaluate a row on a list of weighted enhancements, allowing repetitions. -/
def evaluate (v : Entries b) (f : Enhancement b → ℚ) : ℚ :=
  (v.map fun x => (x.2 : ℚ) * f x.1).sum

noncomputable def edge (d : Bool) (z a : Enhancement b) : ℚ :=
  if d then coefficient z a else coefficient a z

def Supported (v : Entries b) (low d : Bool) : Prop :=
  ∀ x ∈ v, homDegree x.1 = 0 ∧ supportTest low d (quantumDegree x.1)

def Closed (v : Entries b) (d : Bool) : Prop := ∀ z, evaluate v (edge d z) = 0

theorem exists_encode {v : Chain} {t : Layouts} {low d : Bool} (hc : Covers b t v)
    (h : checkChain b t low d v = true) : ∃ w : Entries b, encode w = v := by
  have comp := (checkChain_spec hc h).1
  clear h hc
  induction v with
  | nil => exact ⟨[],rfl⟩
  | cons x v ih =>
    obtain ⟨a,ha,_⟩ := compatible_basis (comp x List.mem_cons_self)
    obtain ⟨w,rfl⟩ := ih (fun t ht => comp t (List.mem_cons_of_mem _ ht))
    exact ⟨(a.val,x.2)::w, by simp [encode,ha]⟩

private theorem length_of_mapM {α β : Type*} {f : α → List β} {xs : List α} {ys : List β}
    (h : ys ∈ xs.mapM f) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simpa [List.pure_def] using h
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    simp only [List.bind_eq_flatMap, List.mem_flatMap, List.pure_def, ← List.map_eq_flatMap,
      List.mem_map] at h
    obtain ⟨a,_,l,hl,rfl⟩ := h
    simp [ih hl]

private theorem output_key {t : Layouts} {d : Bool} {a : Enhancement b} {n : ℤ}
    (ht : ∀ m ∈ masks b (key a).1, t.getD m default = layout b m)
    {e : Key × ℤ} (h : e ∈ terms b t d (key a,n)) : ∃ z : Enhancement b, key z = e.1 := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
  unfold crossTerms at hj
  split at hj
  · obtain ⟨ls,hl,rfl⟩ := List.mem_map.mp hj
    let m := (key a).1 ^^^ 2 ^ j.val
    have hm : m < 2 ^ b.word.length :=
      Nat.xor_lt_two_pow (Nat.ofBits_lt_two_pow a.1) (Nat.pow_lt_pow_right (by decide) j.isLt)
    apply exists_key hm
    have ht' := ht m (by simp [m, masks, j.isLt])
    change ls.length = (layout b m).count
    rw [← ht']
    exact (length_of_mapM (List.mem_filter.mp hl).1).trans List.length_range
  · contradiction

theorem output_coordinate {t : Layouts} (v : Entries b) (ht : Covers b t (encode v))
    (d : Bool) (z : Enhancement b) :
    (sumAt ((encode v).flatMap (terms b t d)) (key z) : ℚ) = evaluate v (edge d z) := by
  rw [sumAt_flatMap, Int.cast_list_sum]
  simp only [encode, List.map_map, evaluate]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  exact terms_coefficient d x.1 z x.2 (ht _ (List.mem_map.mpr ⟨x,hx,rfl⟩))

/-- The checker tests exactly the homological and filtration bounds and all
differential coordinates on the encoded list. -/
theorem checkChain_encode {t : Layouts} {v : Entries b} (ht : Covers b t (encode v))
    (low d : Bool) :
    checkChain b t low d (encode v) = true ↔ Supported v low d ∧ Closed v d := by
  constructor
  · intro h
    obtain ⟨hs,hz⟩ := checkChain_spec ht h
    constructor
    · intro x hx
      have hm : (key x.1, x.2) ∈ encode v := List.mem_map.mpr ⟨x,hx,rfl⟩
      exact (compatible_key low d x.1).mp (hs (key x.1, x.2) hm)
    · intro z
      rw [← output_coordinate v ht d z, hz, Int.cast_zero]
  · rintro ⟨hs,hz⟩
    apply checkChain_of_sums ht
    · rintro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact (compatible_key low d y.1).mpr (hs y hy)
    · intro k
      by_cases he : ∃ z : Enhancement b, key z = k
      · obtain ⟨z,rfl⟩ := he
        have h := (output_coordinate v ht d z).trans (hz z)
        exact_mod_cast h
      · apply List.sum_eq_zero
        intro n hn
        obtain ⟨e,he',rfl⟩ := List.mem_map.mp hn
        obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp he'
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨z,hz⟩ := output_key (ht _ hx) hm
        exact ite_eq_right (fun h => he ⟨z,hz.trans h⟩)

theorem degree_key {a : Enhancement b} (h : homDegree a = 0) :
    LeeExtremal.degree b (key a) = quantumDegree a := by
  simp only [LeeExtremal.degree, key, length_labels, shape_count, count_labels, quantumDegree]
  unfold homDegree at h
  omega

end Submission.Obl.Piccirillo__sparsePairingOfExtremalChain
