import Mathlib
import ChallengeDeps
import Submission.Obl.fps_alt
set_option linter.unusedVariables false

/-! # Core alternating-sum estimate for `push_step_many_three`

`alt(flatten B) ≥ φ(m,K)c - δ` for nonempty bins `B_j` with `sum ≤ 2^j c`.
See `.lot/notes/x0071.md` for the mathematical proof. -/

namespace Submission.Obl.push_step_many_three

noncomputable def alt (L : List ℝ) : ℝ := (L.mergeSort (· ≥ ·)).alternatingSum

lemma alt_perm {L L' : List ℝ} (h : L.Perm L') : alt L = alt L' := by
  unfold alt
  have hp : (L.mergeSort (· ≥ ·)).Perm (L'.mergeSort (· ≥ ·)) :=
    (List.mergeSort_perm L _).trans (h.trans (List.mergeSort_perm L' _).symm)
  rw [List.Perm.eq_of_sortedGE List.sortedGE_mergeSort List.sortedGE_mergeSort hp]

lemma alt_of_sortedGE {L : List ℝ} (h : L.SortedGE) : alt L = L.alternatingSum := by
  unfold alt
  rw [List.mergeSort_eq_self (r := (· ≥ ·)) h.pairwise]

lemma alt_nil : alt ([] : List ℝ) = 0 := by simp [alt]

lemma alt_single (a : ℝ) : alt [a] = a := by
  have h : ([a] : List ℝ).SortedGE := by rw [List.sortedGE_iff_pairwise]; simp
  rw [alt_of_sortedGE h]; simp [List.alternatingSum]

lemma alt_cons_of_forall_le {x : ℝ} {L : List ℝ} (h : ∀ y ∈ L, y ≤ x) :
    alt (x :: L) = x - alt L := by
  have h1 : (x :: (L.mergeSort (· ≥ ·))).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_cons]
    refine ⟨?_, List.sortedGE_mergeSort.pairwise⟩
    intro y hy
    exact h y ((List.mergeSort_perm L _).mem_iff.mp hy)
  have hp : ((x :: L).mergeSort (· ≥ ·)).Perm (x :: (L.mergeSort (· ≥ ·))) :=
    (List.mergeSort_perm (x :: L) _).trans (List.Perm.cons x (List.mergeSort_perm L _)).symm
  have hsort : (x :: L).mergeSort (· ≥ ·) = x :: (L.mergeSort (· ≥ ·)) :=
    List.Perm.eq_of_sortedGE List.sortedGE_mergeSort h1 hp
  unfold alt
  rw [hsort, List.alternatingSum_cons]

lemma alt_append_min {q : ℝ} {L : List ℝ} (h : ∀ y ∈ L, q ≤ y) :
    alt (L ++ [q]) = alt L + (-1 : ℝ) ^ L.length * q := by
  have hmem : ∀ y ∈ L.mergeSort (· ≥ ·), q ≤ y :=
    fun y hy => h y ((List.mergeSort_perm L _).mem_iff.mp hy)
  have hsort : (L.mergeSort (· ≥ ·) ++ [q]).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_append]
    refine ⟨List.sortedGE_mergeSort.pairwise, ?_, ?_⟩
    · simp
    · intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      exact hmem x hx
  have hperm : (L ++ [q]).Perm (L.mergeSort (· ≥ ·) ++ [q]) :=
    (List.mergeSort_perm L _).symm.append (List.Perm.refl [q])
  calc alt (L ++ [q]) = alt (L.mergeSort (· ≥ ·) ++ [q]) := alt_perm hperm
    _ = (L.mergeSort (· ≥ ·) ++ [q]).alternatingSum := alt_of_sortedGE hsort
    _ = (L.mergeSort (· ≥ ·)).alternatingSum + (-1 : ℝ) ^ (L.mergeSort (· ≥ ·)).length * q := by
        rw [List.alternatingSum_append]
        simp [List.alternatingSum]
    _ = alt L + (-1 : ℝ) ^ L.length * q := by
        rw [← alt_of_sortedGE List.sortedGE_mergeSort, alt_perm (List.mergeSort_perm L _), (List.mergeSort_perm L _).length_eq]

lemma alt_sorted_bounds {Z : List ℝ} (hZ : Z.SortedGE) (h0 : ∀ x ∈ Z, 0 ≤ x) :
    0 ≤ alt Z ∧ ∀ a : ℝ, 0 ≤ a → (∀ x ∈ Z, x ≤ a) → alt Z ≤ a := by
  induction Z with
  | nil =>
    refine ⟨by simp [alt_nil], ?_⟩
    intro a ha _
    simpa [alt_nil] using ha
  | cons b t ih =>
    rw [List.sortedGE_iff_pairwise, List.pairwise_cons] at hZ
    obtain ⟨hbt, hZt⟩ := hZ
    have h0t : ∀ x ∈ t, 0 ≤ x := fun x hx => h0 x (List.mem_cons_of_mem b hx)
    obtain ⟨ih0, ihle⟩ := ih hZt.sortedGE h0t
    have halt : alt (b :: t) = b - alt t := alt_cons_of_forall_le hbt
    have hb0 : 0 ≤ b := h0 b (by simp)
    constructor
    · rw [halt]; linarith [ihle b hb0 hbt]
    · intro a ha ha'
      have hba : b ≤ a := ha' b (by simp)
      rw [halt]; linarith [ih0]

lemma alt_nonneg {L : List ℝ} (h0 : ∀ x ∈ L, 0 ≤ x) : 0 ≤ alt L := by
  have hZ : (L.mergeSort (· ≥ ·)).SortedGE := List.sortedGE_mergeSort
  have h0Z : ∀ x ∈ L.mergeSort (· ≥ ·), 0 ≤ x :=
    fun x hx => h0 x ((List.mergeSort_perm L _).mem_iff.mp hx)
  have := (alt_sorted_bounds hZ h0Z).1
  rwa [alt_perm (List.mergeSort_perm L _)] at this

lemma alt_sorted_append_abs_le {Z : List ℝ} (hZ : Z.SortedGE) (h0 : ∀ x ∈ Z, 0 ≤ x)
    {b : ℝ} (hb : 0 ≤ b) : |alt (Z ++ [b]) - alt Z| ≤ b := by
  induction Z with
  | nil =>
    have hb1 : alt [b] = b := alt_single b
    simp only [List.nil_append]
    rw [hb1, alt_nil, sub_zero, abs_of_nonneg hb]
  | cons a t ih =>
    rw [List.sortedGE_iff_pairwise, List.pairwise_cons] at hZ
    obtain ⟨hat, hZt⟩ := hZ
    have h0t : ∀ x ∈ t, 0 ≤ x := fun x hx => h0 x (List.mem_cons_of_mem a hx)
    have ha0 : 0 ≤ a := h0 a (by simp)
    have hih := ih hZt.sortedGE h0t
    by_cases hba : b ≤ a
    · have hle : ∀ y ∈ t ++ [b], y ≤ a := by
        intro y hy
        rw [List.mem_append] at hy
        rcases hy with hy | hy
        · exact hat y hy
        · rw [List.mem_singleton] at hy; subst hy; exact hba
      have h2 : alt (a :: t) = a - alt t := alt_cons_of_forall_le hat
      have h1 : alt (a :: (t ++ [b])) = a - alt (t ++ [b]) := alt_cons_of_forall_le hle
      have heq : (a :: t) ++ [b] = a :: (t ++ [b]) := rfl
      rw [heq, h1, h2]
      have : (a - alt (t ++ [b])) - (a - alt t) = -(alt (t ++ [b]) - alt t) := by ring
      rw [this, abs_neg]
      exact hih
    · have hb' : a < b := lt_of_not_ge hba
      have hmax : ∀ y ∈ (a :: t), y ≤ b := by
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact le_of_lt hb'
        · exact le_trans (hat y hy) (le_of_lt hb')
      obtain ⟨ht0, htle⟩ := alt_sorted_bounds hZt.sortedGE h0t
      have hta : alt (a :: t) = a - alt t := alt_cons_of_forall_le hat
      have hperm : (a :: (t ++ [b])).Perm (b :: a :: t) := by
        have h1 : (a :: (t ++ [b])) = (a :: t) ++ [b] := rfl
        rw [h1]
        exact List.perm_append_comm
      have h1 : alt (a :: (t ++ [b])) = alt (b :: a :: t) := alt_perm hperm
      have h2 : alt (b :: a :: t) = b - alt (a :: t) := alt_cons_of_forall_le hmax
      have heq : (a :: t) ++ [b] = a :: (t ++ [b]) := rfl
      rw [heq, h1, h2, hta]
      rw [abs_le]
      constructor <;> linarith [ht0, htle a ha0 hat]

lemma alt_append_ge {L : List ℝ} (h0 : ∀ x ∈ L, 0 ≤ x) {b : ℝ} (hb : 0 ≤ b) :
    alt L - b ≤ alt (L ++ [b]) := by
  have hZ : (L.mergeSort (· ≥ ·)).SortedGE := List.sortedGE_mergeSort
  have h0Z : ∀ x ∈ L.mergeSort (· ≥ ·), 0 ≤ x :=
    fun x hx => h0 x ((List.mergeSort_perm L _).mem_iff.mp hx)
  have h := alt_sorted_append_abs_le hZ h0Z hb
  have hab := abs_le.mp h
  have hp : ((L.mergeSort (· ≥ ·)) ++ [b]).Perm (L ++ [b]) :=
    (List.mergeSort_perm L _).append (List.Perm.refl [b])
  have h1 : alt ((L.mergeSort (· ≥ ·)) ++ [b]) = alt (L ++ [b]) := alt_perm hp
  have h2 : alt (L.mergeSort (· ≥ ·)) = alt L := alt_perm (List.mergeSort_perm L _)
  rw [h1, h2] at hab
  linarith [hab.1]

lemma alt_add_list_ge {L B : List ℝ} (h0L : ∀ x ∈ L, 0 ≤ x) (h0B : ∀ x ∈ B, 0 ≤ x) :
    alt L - B.sum ≤ alt (B ++ L) := by
  induction B with
  | nil => simp
  | cons b t ih =>
    have h0t : ∀ x ∈ t, 0 ≤ x := fun x hx => h0B x (List.mem_cons_of_mem b hx)
    have hb0 : 0 ≤ b := h0B b (by simp)
    have h4 : alt ((b :: t) ++ L) = alt ((t ++ L) ++ [b]) :=
      alt_perm (List.perm_append_comm (l₁ := [b]) (l₂ := t ++ L))
    have h2 : alt (t ++ L) - b ≤ alt ((t ++ L) ++ [b]) := by
      apply alt_append_ge _ hb0
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact h0t x hx
      · exact h0L x hx
    have h3 := ih h0t
    calc alt L - (b :: t).sum = alt L - (b + t.sum) := by rw [List.sum_cons]
      _ = (alt L - t.sum) - b := by ring
      _ ≤ alt (t ++ L) - b := by linarith
      _ ≤ alt ((t ++ L) ++ [b]) := h2
      _ = alt ((b :: t) ++ L) := h4.symm

lemma alternatingSum_map_mul (lam : ℝ) (Z : List ℝ) :
    (Z.map (fun x => lam * x)).alternatingSum = lam * Z.alternatingSum := by
  induction Z with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.alternatingSum_cons, ih, List.alternatingSum_cons]
    ring

lemma alt_map_mul {lam : ℝ} (h : 0 ≤ lam) (L : List ℝ) :
    alt (L.map (fun x => lam * x)) = lam * alt L := by
  have hperm : ((L.map (fun x => lam * x)).mergeSort (· ≥ ·)).Perm
      ((L.mergeSort (· ≥ ·)).map (fun x => lam * x)) := by
    refine (List.mergeSort_perm _ _).trans ?_
    exact (List.Perm.map (fun x => lam * x) (List.mergeSort_perm L _).symm)
  have hsort : ((L.mergeSort (· ≥ ·)).map (fun x => lam * x)).SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    exact List.sortedGE_mergeSort.pairwise.map (fun x => lam * x)
      (fun a b hab => mul_le_mul_of_nonneg_left hab h)
  have heq : (L.map (fun x => lam * x)).mergeSort (· ≥ ·)
      = (L.mergeSort (· ≥ ·)).map (fun x => lam * x) :=
    List.Perm.eq_of_sortedGE List.sortedGE_mergeSort hsort hperm
  unfold alt
  rw [heq, alternatingSum_map_mul, ← alt_of_sortedGE List.sortedGE_mergeSort]

noncomputable def phi (m K : ℕ) (c : ℝ) : ℝ :=
  if K ≤ m then ((2:ℝ)^(m - K + 1) + (-1:ℝ)^(m - K)) / 3 * c else 0

lemma phi_self (m : ℕ) (hm : 0 < m) (c : ℝ) :
    phi m m c = ((2:ℝ)^1 + (-1:ℝ)^0) / 3 * c := by
  unfold phi
  rw [if_pos (le_refl m), show m - m + 1 = 1 by omega, show m - m = 0 by omega]

lemma phi_one (m : ℕ) (hm : 0 < m) (c : ℝ) :
    phi m 1 c = ((2:ℝ)^m + (-1:ℝ)^(m-1)) / 3 * c := by
  unfold phi
  rw [if_pos (by omega : 1 ≤ m)]
  rw [show m - 1 + 1 = m by omega]

lemma phi_succ_one (m : ℕ) (c : ℝ) : phi (m+1) 1 c = (2:ℝ)^m * c - phi m 1 c := by
  cases m with
  | zero => simp only [phi]; norm_num
  | succ n =>
    rw [phi_one (n+2) (by omega) c, phi_one (n+1) (by omega) c]
    have h1 : (-1:ℝ)^(n+1) = -(-1)^n := by rw [pow_succ]; ring
    have h2 : (2:ℝ)^(n+2) = 2 * 2^(n+1) := by rw [pow_succ]; ring
    rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, h1, h2]
    ring

lemma alt_geom (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    alt ((List.range m).map (fun j => (2:ℝ)^j * c)) = phi m 1 c := by
  induction m with
  | zero => simp [phi, alt_nil]
  | succ m ih =>
    have hmap : (List.range (m+1)).map (fun j => (2:ℝ)^j * c)
        = (List.range m).map (fun j => (2:ℝ)^j * c) ++ [(2:ℝ)^m * c] := by
      rw [List.range_succ, List.map_append]; simp
    have hmax : ∀ y ∈ (List.range m).map (fun j => (2:ℝ)^j * c), y ≤ (2:ℝ)^m * c := by
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      rw [List.mem_range] at hj
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_of_lt hj)) hc
    rw [hmap]
    have hperm : ((List.range m).map (fun j => (2:ℝ)^j * c) ++ [(2:ℝ)^m * c]).Perm
        ((2:ℝ)^m * c :: (List.range m).map (fun j => (2:ℝ)^j * c)) :=
      List.perm_append_comm
    rw [alt_perm hperm, alt_cons_of_forall_le hmax, ih, phi_succ_one]



/-! ## Bin bookkeeping for the core lemma -/

def bsSum : List (List ℝ) → ℝ
  | [] => 0
  | b :: t => b.sum + bsSum t

def CapsOK (c : ℝ) : List (List ℝ) → Prop
  | [] => True
  | b :: t => b.sum ≤ c ∧ CapsOK (2 * c) t

noncomputable def delta (c : ℝ) (bs : List (List ℝ)) : ℝ := ((2:ℝ)^bs.length - 1) * c - bsSum bs

lemma sum_nonneg_of_forall' {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    linarith

lemma bsSum_nonneg {bs : List (List ℝ)} (h : ∀ b ∈ bs, ∀ x ∈ b, 0 ≤ x) : 0 ≤ bsSum bs := by
  induction bs with
  | nil => simp [bsSum]
  | cons b t ih =>
    rw [bsSum]
    have h1 := sum_nonneg_of_forall' (h b (by simp))
    have h2 := ih (fun b' hb' => h b' (by simp [hb']))
    linarith

lemma CapsOK.bsSum_le : ∀ (c : ℝ) (bs : List (List ℝ)), CapsOK c bs → 0 ≤ c →
    bsSum bs ≤ ((2:ℝ)^bs.length - 1) * c := by
  intro c bs
  induction bs generalizing c with
  | nil => intro _ _; simp [bsSum]
  | cons b t ih =>
    intro h hc
    rw [bsSum, List.length_cons]
    have h2 : bsSum t ≤ ((2:ℝ)^t.length - 1) * (2*c) := ih (2*c) h.2 (by linarith)
    have hp : (2:ℝ)^(t.length+1) = 2 * (2:ℝ)^t.length := by rw [pow_succ]; ring
    calc b.sum + bsSum t ≤ c + ((2:ℝ)^t.length - 1) * (2*c) := by linarith [h.1]
      _ = ((2:ℝ)^(t.length+1) - 1) * c := by rw [hp]; ring

lemma delta_nonneg {c : ℝ} {bs : List (List ℝ)} (h : CapsOK c bs) (hc : 0 ≤ c) :
    0 ≤ delta c bs := by
  rw [delta]
  have := CapsOK.bsSum_le c bs h hc
  linarith

lemma CapsOK.replace_mid_le : ∀ (c : ℝ) (pre : List (List ℝ)) {post : List (List ℝ)} {b b' : List ℝ},
    CapsOK c (pre ++ b :: post) → b'.sum ≤ (2:ℝ)^pre.length * c → CapsOK c (pre ++ b' :: post) := by
  intro c pre
  induction pre generalizing c with
  | nil =>
    intro post b b' h hb'
    exact ⟨by simpa using hb', h.2⟩
  | cons x pre ih =>
    intro post b b' h hb'
    refine ⟨h.1, ?_⟩
    apply ih (2*c) (post := post) (b := b) (b' := b')
    · exact h.2
    · rw [List.length_cons, pow_succ] at hb'
      have hb'' : b'.sum ≤ (2 * (2:ℝ)^pre.length) * c := by linarith [hb']
      calc b'.sum ≤ (2 * (2:ℝ)^pre.length) * c := hb''
        _ = (2:ℝ)^pre.length * (2*c) := by ring

lemma sum_map_mul' (l : List ℝ) (k : ℝ) : (l.map (fun x => x * k)).sum = l.sum * k := by
  induction l with
  | nil => simp
  | cons a t ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih]; ring

lemma bsSum_scale_half {bs : List (List ℝ)} :
    bsSum (bs.map (List.map (fun x => x * (1/2)))) = bsSum bs * (1/2) := by
  induction bs with
  | nil => simp [bsSum]
  | cons b t ih =>
    rw [List.map_cons, bsSum, bsSum, sum_map_mul', ih]
    ring

lemma flatten_map_map' (l : List (List ℝ)) (g : ℝ → ℝ) :
    (l.map (List.map g)).flatten = l.flatten.map g := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.map_cons, List.flatten_cons, ih]
    simp [List.map_append]

lemma CapsOK_scale_half : ∀ (c : ℝ) (bs : List (List ℝ)),
    CapsOK (2*c) bs → CapsOK c (bs.map (List.map (fun x => x * (1/2)))) := by
  intro c bs
  induction bs generalizing c with
  | nil => intro _; trivial
  | cons b t ih =>
    intro h
    refine ⟨?_, ?_⟩
    · rw [sum_map_mul']
      nlinarith [h.1]
    · apply ih (2*c)
      exact h.2

lemma length_le_flatten_length {bs : List (List ℝ)} (h : ∀ b ∈ bs, b ≠ []) :
    bs.length ≤ bs.flatten.length := by
  induction bs with
  | nil => simp
  | cons b t ih =>
    rw [List.length_cons, List.flatten_cons, List.length_append]
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil b (h b (by simp))
    have h1 : 0 < b.length := List.length_pos_iff_exists_mem.mpr ⟨x, hx⟩
    have h2 : t.length ≤ t.flatten.length := ih (fun b' hb' => h b' (by simp [hb']))
    omega



/-! ## The φ recurrences -/

lemma phi_eq (m K : ℕ) (c : ℝ) (hK : K ≤ m) :
    phi m K c = ((2:ℝ)^(m - K + 1) + (-1:ℝ)^(m - K)) / 3 * c := by
  unfold phi
  rw [if_pos hK]

lemma phi_rec (m K : ℕ) (c : ℝ) (hm : 0 < m) (hK : K ≤ m) :
    phi m K c = 2 * phi (m-1) K c + (-1:ℝ)^(m-K) * c := by
  by_cases h : K ≤ m-1
  · rw [phi_eq m K c hK, phi_eq (m-1) K c h]
    have e1 : m - K + 1 = (m-1-K) + 2 := by omega
    have e2 : m - K = (m-1-K) + 1 := by omega
    rw [e1, e2]
    have hA : (2:ℝ)^((m-1-K)+2) = 4 * (2:ℝ)^(m-1-K) := by rw [pow_add]; ring
    have hB : (2:ℝ)^((m-1-K)+1) = 2 * (2:ℝ)^(m-1-K) := by rw [pow_add]; ring
    have hC : (-1:ℝ)^((m-1-K)+1) = -(-1:ℝ)^(m-1-K) := by rw [pow_succ]; ring
    rw [hA, hB, hC]
    ring
  · have hKm : K = m := by omega
    have hz : phi (m-1) m c = 0 := by
      unfold phi
      rw [if_neg (by omega : ¬ m ≤ m - 1)]
    rw [hKm, hz, phi_eq m m c (le_refl m)]
    have f1 : m - m + 1 = 1 := by omega
    have f2 : m - m = 0 := by omega
    rw [f1, f2]
    norm_num

lemma phi_shift (m K : ℕ) (c : ℝ) (hK : 2 ≤ K) (hKm : K ≤ m) :
    phi (m-1) (K-1) c = phi m K c := by
  have h1 : K - 1 ≤ m - 1 := by omega
  rw [phi_eq (m-1) (K-1) c h1, phi_eq m K c hKm]
  have e1 : m - 1 - (K - 1) + 1 = m - K + 1 := by omega
  have e2 : m - 1 - (K - 1) = m - K := by omega
  rw [e1, e2]

lemma neg_one_pow_le_one' (n : ℕ) : (-1:ℝ)^n ≤ 1 := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow]
  · rw [h.neg_one_pow]; norm_num

lemma neg_one_pow_ge_neg_one' (n : ℕ) : (-1:ℝ)^n ≥ -1 := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow]; norm_num
  · rw [h.neg_one_pow]

lemma geom_alt_mono (j j' : ℕ) (hj : 1 ≤ j) (hjj : j ≤ j') :
    (2:ℝ)^j + (-1:ℝ)^(j-1) ≤ (2:ℝ)^j' + (-1:ℝ)^(j'-1) := by
  induction j', hjj using Nat.le_induction with
  | base => exact le_refl _
  | succ k hk ih =>
    have hk1 : 1 ≤ k := le_trans hj hk
    calc (2:ℝ)^j + (-1:ℝ)^(j-1) ≤ (2:ℝ)^k + (-1:ℝ)^(k-1) := ih
      _ ≤ (2:ℝ)^(k+1) + (-1:ℝ)^((k+1)-1) := by
        have h1 : (2:ℝ)^(k+1) = 2 * 2^k := by rw [pow_succ]; ring
        have h2 : (-1:ℝ)^((k+1)-1) = -(-1:ℝ)^(k-1) := by
          rw [show (k+1)-1 = (k-1)+1 by omega, pow_succ]; ring
        have h3 : (-1:ℝ)^(k-1) ≤ 1 := neg_one_pow_le_one' _
        have h4 : (-1:ℝ)^(k-1) ≥ -1 := neg_one_pow_ge_neg_one' _
        have h5 : (2:ℝ)^k ≥ 2 := by
          calc (2:ℝ)^k ≥ (2:ℝ)^1 := by apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk1
            _ = 2 := by norm_num
        rw [h1, h2]
        nlinarith

lemma phi_mono (m : ℕ) {K K' : ℕ} (c : ℝ) (hc : 0 ≤ c) (hK' : K' ≤ K) (hK : K ≤ m) :
    phi m K c ≤ phi m K' c := by
  have hK'' : K' ≤ m := le_trans hK' hK
  rw [phi_eq m K c hK, phi_eq m K' c hK'']
  have hmono : (2:ℝ)^(m-K+1) + (-1:ℝ)^(m-K) ≤ (2:ℝ)^(m-K'+1) + (-1:ℝ)^(m-K') := by
    have e1 : m - K = (m - K + 1) - 1 := by omega
    have e2 : m - K' = (m - K' + 1) - 1 := by omega
    rw [e1, e2]
    exact geom_alt_mono (m-K+1) (m-K'+1) (by omega) (by omega)
  have hc3 : 0 ≤ c / 3 := by positivity
  nlinarith

lemma phi_ge_c (m K : ℕ) (c : ℝ) (hc : 0 ≤ c) (h1 : 1 ≤ K) (hK : K ≤ m) :
    c ≤ phi m K c := by
  rw [phi_eq m K c hK]
  have hj : 1 ≤ m - K + 1 := by omega
  have h3 : (3:ℝ) ≤ (2:ℝ)^(m-K+1) + (-1:ℝ)^(m-K) := by
    have hgen : ∀ j : ℕ, 1 ≤ j → (3:ℝ) ≤ (2:ℝ)^j + (-1:ℝ)^(j-1) := by
      intro j hj
      induction j with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => norm_num
        | succ k =>
          have h4 : (2:ℝ)^(k+2) ≥ 4 := by
            calc (2:ℝ)^(k+2) ≥ (2:ℝ)^2 := by
                  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
              _ = 4 := by norm_num
          have h5 : (-1:ℝ)^((k+2)-1) ≥ -1 := neg_one_pow_ge_neg_one' _
          have h6 : ((k+2)-1) = k + 1 := by omega
          rw [h6] at h5 ⊢
          linarith
    have := hgen (m-K+1) hj
    have hje : m - K = (m-K+1) - 1 := by omega
    rw [hje]
    exact this
  have h6 : (3:ℝ) * c ≤ ((2:ℝ)^(m-K+1) + (-1:ℝ)^(m-K)) * c := by nlinarith
  calc c = (3*c)/3 := by ring
    _ ≤ (((2:ℝ)^(m-K+1) + (-1:ℝ)^(m-K)) * c) / 3 := by linarith
    _ = ((2:ℝ)^(m-K+1) + (-1:ℝ)^(m-K))/3 * c := by ring

end Submission.Obl.push_step_many_three
