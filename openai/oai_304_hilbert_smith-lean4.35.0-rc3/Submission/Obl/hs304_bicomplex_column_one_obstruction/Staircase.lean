import Submission.Obl.hs304_bicomplex_column_one_obstruction.E2

namespace Submission.Obl.hs304_bicomplex_column_one_obstruction

open CategoryTheory

noncomputable section

variable {R : Type} [Ring R]

abbrev horizontal (K : Bicomplex R) (p q : ℕ) :
    (K.X (p + 1)).X q →ₗ[R] (K.X p).X q := ((K.d (p + 1) p).f q).hom

abbrev vertical (K : Bicomplex R) (p q : ℕ) :
    (K.X p).X (q + 1) →ₗ[R] (K.X p).X q := ((K.X p).d (q + 1) q).hom

/-- A finite staircase above an element. Signs can be absorbed in successive
entries; the relation recorded here uses commuting bicomplex differentials. -/
def Staircase (K : Bicomplex R) : (p q : ℕ) → (K.X p).X q → Prop
  | _, 0, _ => True
  | p, q + 1, b => ∃ c : (K.X (p + 1)).X q,
      Staircase K (p + 1) q c ∧ vertical K p q b = horizontal K p q c

theorem Staircase.zsmul (K : Bicomplex R) (p q : ℕ) (b : (K.X p).X q)
    (hb : Staircase K p q b) (a : ℤ) : Staircase K p q (a • b) := by
  induction q generalizing p with
  | zero => trivial
  | succ q ih =>
    obtain ⟨c, hc, hbc⟩ := hb
    refine ⟨a • c, ih (p + 1) c hc, ?_⟩
    simp only [map_zsmul, hbc]

/-- The component equations for a total boundary yield a staircase starting at
any column at least two. -/
theorem staircase_of_total_family (K : Bicomplex R) (n : ℕ)
    (b : ∀ s t : ℕ, s + t = n + 2 → (K.X s).X t)
    (hrel : ∀ s t (h : s + t = n + 1), 2 ≤ s →
      horizontal K s t (b (s + 1) t (by omega)) +
        ((-1 : ℤ) ^ s) • vertical K s t (b s (t + 1) (by omega)) = 0)
    (p q : ℕ) (hp : 2 ≤ p) (hpq : p + q = n + 2) :
    Staircase K p q (b p q hpq) := by
  induction q generalizing p with
  | zero => trivial
  | succ q ih =>
    let c := b (p + 1) q (by omega)
    have hc : Staircase K (p + 1) q c := ih (p + 1) (by omega) (by omega)
    refine ⟨(-((-1 : ℤ) ^ p)) • c,
      Staircase.zsmul K (p + 1) q c hc _, ?_⟩
    have he : ((-1 : ℤ) ^ p) * ((-1 : ℤ) ^ p) = 1 := by
      rw [← mul_pow]
      simp
    have h := hrel p q (by omega) hp
    rw [map_zsmul, eq_neg_of_add_eq_zero_left h]
    simp only [smul_neg, smul_smul, neg_mul, he, neg_one_smul, neg_neg]

/-- If the lower E2 rows vanish, a staircase can be corrected to a vertical
cycle without changing its horizontal differential. -/
theorem staircase_cycle (K : Bicomplex R) (n : ℕ)
    (hE : ∀ s t : ℕ, t < n → Subsingleton ((verticalHomologyRow K t).homology s))
    (p q : ℕ) (hq : q ≤ n) (b : (K.X p).X q) (hb : Staircase K p q b) :
    ∃ a : Cycles.Cycle (K.X p) q,
      ((K.d p (p - 1)).f q).hom a.1 = ((K.d p (p - 1)).f q).hom b := by
  induction q generalizing p with
  | zero =>
    have hc : ((K.X p).d 0 (0 - 1)).hom b = 0 := by simp
    exact ⟨Cycles.mk _ _ b hc, rfl⟩
  | succ q ih =>
    obtain ⟨c, hc, hbc⟩ := hb
    obtain ⟨a, ha⟩ := ih (p + 1) (Nat.le_of_succ_le hq) c hc
    have ha' : horizontal K p q a.1 = horizontal K p q c := by
      simpa using ha
    have hx : ∃ y : (K.X ((p + 1) - 1)).X (q + 1),
        ((K.X ((p + 1) - 1)).d (q + 1) q).hom y =
          ((K.d (p + 1) ((p + 1) - 1)).f q).hom a.1 := by
      simpa using
        (show ∃ y : (K.X p).X (q + 1), vertical K p q y = horizontal K p q a.1 from
          ⟨b, hbc.trans ha'.symm⟩)
    obtain ⟨u, v, hv⟩ := e2_decomposition K (p + 1) q
      (hE _ _ (Nat.lt_of_succ_le hq)) a hx
    have hcomm : vertical K p q (horizontal K p (q + 1) v) =
        horizontal K p q (vertical K (p + 1) q v) :=
      congrArg (fun f => f.hom v) (K.d_comm (p + 1) p (q + 1) q)
    have hdd : horizontal K p q (horizontal K (p + 1) q u.1) = 0 :=
      congrArg (fun f => f.hom u.1) (K.d_f_comp_d_f (p + 2) (p + 1) p q)
    have hc' : ((K.X p).d (q + 1) ((q + 1) - 1)).hom
        (b - horizontal K p (q + 1) v) = 0 := by
      change vertical K p q (b - horizontal K p (q + 1) v) = 0
      rw [map_sub, hcomm, hv, map_sub, hdd, sub_zero, ha', hbc, sub_self]
    refine ⟨Cycles.mk _ _ (b - horizontal K p (q + 1) v) hc', ?_⟩
    change ((K.d p (p - 1)).f (q + 1)).hom
      (b - horizontal K p (q + 1) v) = _
    have hdd' : ((K.d p (p - 1)).f (q + 1)).hom
        (horizontal K p (q + 1) v) = 0 :=
      congrArg (fun f => f.hom v) (K.d_f_comp_d_f (p + 1) p (p - 1) (q + 1))
    simp only [map_sub, hdd', sub_zero]

end

end Submission.Obl.hs304_bicomplex_column_one_obstruction
