import Submission.CyclicRigidity
import Submission.Enumeration
import Submission.GeneralizedEnumeration

namespace Submission.Helpers

open MvPolynomial

noncomputable def staircaseExponent (N : ℕ) : Fin N →₀ ℕ :=
  ∑ i : Fin N, Finsupp.single i i.1

@[simp]
lemma staircaseExponent_apply (N : ℕ) (i : Fin N) :
    staircaseExponent N i = i.1 := by
  classical
  calc
    staircaseExponent N i =
        ∑ j : Fin N, (Finsupp.single j j.1) i := by
      unfold staircaseExponent
      exact map_sum (Finsupp.applyAddHom i)
        (fun j : Fin N => Finsupp.single j j.1) Finset.univ
    _ = i.1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        simp only [Finsupp.single_apply]
        rw [if_neg hji]
      · simp

lemma staircaseExponent_degree (N : ℕ) :
    (staircaseExponent N).degree = Nat.choose N 2 := by
  classical
  rw [Finsupp.degree_eq_sum]
  simp only [staircaseExponent_apply]
  rw [show (∑ i : Fin N, i.1) =
      ∑ i ∈ Finset.range N, i by
    simpa using Fin.sum_univ_eq_sum_range (fun i : ℕ => i) N]
  simp [Finset.sum_range_id, Nat.choose_two_right]

lemma exists_perm_staircase
    {N : ℕ} (d : Fin N →₀ ℕ)
    (hinj : Function.Injective d)
    (hdegree : d.degree = Nat.choose N 2) :
    ∃ e : Equiv.Perm (Fin N),
      d = (staircaseExponent N).mapDomain e.symm := by
  classical
  let s : Finset ℕ := Finset.univ.image d
  have hcard : s.card = N := by
    dsimp only [s]
    rw [Finset.card_image_of_injective Finset.univ hinj]
    simp
  let g : Fin N ↪o ℕ := s.orderEmbOfFin hcard
  have hpoint (i : Fin N) : i.1 ≤ g i :=
    fin_val_le_of_strictMono g g.strictMono i
  have hsumg : (∑ i : Fin N, g i) = d.degree := by
    calc
      (∑ i : Fin N, g i) =
          ∑ x : s, (x : ℕ) := by
        simpa [g] using
          (s.orderIsoOfFin hcard).toEquiv.sum_comp
            (fun x : s => (x : ℕ))
      _ = ∑ x ∈ s, x := by
        simpa using Finset.sum_coe_sort s (fun x : ℕ => x)
      _ = ∑ i : Fin N, d i := by
        dsimp only [s]
        rw [Finset.sum_image]
        exact hinj.injOn
      _ = d.degree := by
        rw [Finsupp.degree_eq_sum]
  have hpoint_eq (i : Fin N) : g i = i.1 := by
    by_contra hne
    have hlt : i.1 < g i :=
      lt_of_le_of_ne (hpoint i) (Ne.symm hne)
    have hsumlt :
        (∑ j : Fin N, j.1) < ∑ j : Fin N, g j :=
      Finset.sum_lt_sum (fun j _ => hpoint j)
        ⟨i, Finset.mem_univ i, hlt⟩
    have hsumstandard :
        (∑ j : Fin N, j.1) = Nat.choose N 2 := by
      rw [show (∑ j : Fin N, j.1) =
          ∑ j ∈ Finset.range N, j by
        simpa using Fin.sum_univ_eq_sum_range (fun j : ℕ => j) N]
      simp [Finset.sum_range_id, Nat.choose_two_right]
    rw [hsumstandard, hsumg, hdegree] at hsumlt
    exact (Nat.lt_irrefl _ hsumlt)
  have hdlt (i : Fin N) : d i < N := by
    have hdi : d i ∈ s := by
      dsimp only [s]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    obtain ⟨j, hj⟩ :=
      (s.orderIsoOfFin hcard).surjective ⟨d i, hdi⟩
    have hjval : g j = d i := by
      simpa [g] using congrArg Subtype.val hj
    rw [hpoint_eq] at hjval
    omega
  let φ : Fin N → Fin N := fun i => ⟨d i, hdlt i⟩
  have hφinj : Function.Injective φ := by
    intro i j hij
    apply hinj
    exact congrArg Fin.val hij
  have hφbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφinj, rfl⟩
  let e : Equiv.Perm (Fin N) := Equiv.ofBijective φ hφbij
  refine ⟨e, ?_⟩
  ext i
  simp [Finsupp.mapDomain_equiv_apply, e, φ]

lemma coeff_eq_sign_mul_staircase
    {N : ℕ} (P : MvPolynomial (Fin N) ℚ)
    (hperm : ∀ e : Equiv.Perm (Fin N),
      MvPolynomial.rename e P =
        ((Equiv.Perm.sign e : ℤˣ) : ℤ) • P)
    (u : Fin N →₀ ℕ) (e : Equiv.Perm (Fin N))
    (hu : u = (staircaseExponent N).mapDomain e.symm) :
    P.coeff u =
      ((((Equiv.Perm.sign e : ℤˣ) : ℤ) : ℚ)) *
        P.coeff (staircaseExponent N) := by
  have humap : u.mapDomain e = staircaseExponent N := by
    rw [hu]
    ext i
    simp [Finsupp.mapDomain_equiv_apply]
  have hperm' :
      MvPolynomial.rename e P =
        C (((((Equiv.Perm.sign e : ℤˣ) : ℤ) : ℚ))) * P := by
    simpa [zsmul_eq_mul] using hperm e
  have h := congrArg
    (fun Q : MvPolynomial (Fin N) ℚ =>
      Q.coeff (u.mapDomain e)) hperm'
  rw [MvPolynomial.coeff_rename_mapDomain _ e.injective,
    MvPolynomial.coeff_C_mul] at h
  simpa [humap] using h

lemma homogeneous_alternating_proportional
    (N : ℕ) (H K : MvPolynomial (Fin N) ℚ)
    (hHhom : H.IsHomogeneous (Nat.choose N 2))
    (hKhom : K.IsHomogeneous (Nat.choose N 2))
    (hHperm : ∀ e : Equiv.Perm (Fin N),
      MvPolynomial.rename e H =
        ((Equiv.Perm.sign e : ℤˣ) : ℤ) • H)
    (hKperm : ∀ e : Equiv.Perm (Fin N),
      MvPolynomial.rename e K =
        ((Equiv.Perm.sign e : ℤˣ) : ℤ) • K)
    (hKne : K ≠ 0) :
    ∃ c : ℚ, H = C c * K := by
  have hKsupport : K.support.Nonempty :=
    MvPolynomial.support_nonempty.mpr hKne
  obtain ⟨d, hd⟩ := hKsupport
  have hdcoeff : K.coeff d ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hd
  have hddegree : d.degree = Nat.choose N 2 := by
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using
      hKhom hdcoeff
  have hdinj : Function.Injective d :=
    exponent_injective_of_rename_sign K hKperm hd
  obtain ⟨ed, hed⟩ :=
    exists_perm_staircase d hdinj hddegree
  have hdrelation :=
    coeff_eq_sign_mul_staircase K hKperm d ed hed
  have hKcanonical :
      K.coeff (staircaseExponent N) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hdrelation
    exact hdcoeff hdrelation
  let c : ℚ :=
    H.coeff (staircaseExponent N) /
      K.coeff (staircaseExponent N)
  refine ⟨c, ?_⟩
  ext u
  rw [MvPolynomial.coeff_C_mul]
  by_cases hudegree : u.degree = Nat.choose N 2
  · by_cases huinj : Function.Injective u
    · obtain ⟨e, hue⟩ :=
        exists_perm_staircase u huinj hudegree
      have hHrelation :=
        coeff_eq_sign_mul_staircase H hHperm u e hue
      have hKrelation :=
        coeff_eq_sign_mul_staircase K hKperm u e hue
      rw [hHrelation, hKrelation]
      dsimp only [c]
      field_simp
    · have hHzero : H.coeff u = 0 := by
        by_contra hucoeff
        apply huinj
        exact exponent_injective_of_rename_sign H hHperm
          (MvPolynomial.mem_support_iff.mpr hucoeff)
      have hKzero : K.coeff u = 0 := by
        by_contra hucoeff
        apply huinj
        exact exponent_injective_of_rename_sign K hKperm
          (MvPolynomial.mem_support_iff.mpr hucoeff)
      rw [hHzero, hKzero, mul_zero]
  · have hHzero : H.coeff u = 0 := by
      by_contra hucoeff
      apply hudegree
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using
        hHhom hucoeff
    have hKzero : K.coeff u = 0 := by
      by_contra hucoeff
      apply hudegree
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using
        hKhom hucoeff
    rw [hHzero, hKzero, mul_zero]

lemma fullyShiftAntisymmetricRat_sub_smul :
    ∀ (N : ℕ) (f g : (Fin N → ℤ) → ℚ) (c : ℚ),
      IsFullyShiftAntisymmetricRat N f →
      IsFullyShiftAntisymmetricRat N g →
      IsFullyShiftAntisymmetricRat N (fun row => f row - c * g row)
  | 0, _, _, _, _, _ => trivial
  | 1, _, _, _, _, _ => trivial
  | m + 2, f, g, c, hf, hg => by
      constructor
      · intro x y tail
        have hfxy := hf.1 x y tail
        have hgxy := hg.1 x y tail
        simp only [shiftAntisymValueRat] at hfxy hgxy ⊢
        linear_combination hfxy - c * hgxy
      · intro a
        exact fullyShiftAntisymmetricRat_sub_smul
          (m + 1)
          (fun row => f (Fin.cons a row))
          (fun row => g (Fin.cons a row))
          c (hf.2 a) (hg.2 a)

lemma minimal_fullShift_proportional
    (m : ℕ)
    (p q : MvPolynomial (Fin (m + 1)) ℚ)
    (f g : (Fin (m + 1) → ℤ) → ℚ)
    (hprep : ∀ row, MvPolynomial.eval (intCastFun row) p = f row)
    (hqrep : ∀ row, MvPolynomial.eval (intCastFun row) q = g row)
    (hpfull : IsFullyShiftAntisymmetricRat (m + 1) f)
    (hqfull : IsFullyShiftAntisymmetricRat (m + 1) g)
    (hpdegree : p.totalDegree ≤ Nat.choose (m + 1) 2)
    (hqdegree : q.totalDegree ≤ Nat.choose (m + 1) 2)
    (hqne : q ≠ 0) :
    ∃ c : ℚ, p = C c * q := by
  let D := Nat.choose (m + 1) 2
  have hqmin : D ≤ q.totalDegree :=
    choose_le_totalDegree_of_fullShiftRat (m + 1) q g
      hqrep hqfull hqne
  have hqtotal : q.totalDegree = D := by
    dsimp only [D]
    omega
  let H := MvPolynomial.homogeneousComponent D p
  let K := MvPolynomial.homogeneousComponent D q
  have hKne : K ≠ 0 := by
    have hqsupport : q.support.Nonempty :=
      MvPolynomial.support_nonempty.mpr hqne
    obtain ⟨d, hd, hdegree⟩ :=
      q.support.exists_mem_eq_sup hqsupport (fun e => e.degree)
    have hdegree' : d.degree = q.totalDegree := by
      simpa only [MvPolynomial.totalDegree, Finsupp.degree_apply,
        Finsupp.sum] using hdegree.symm
    have hdK : d ∈ K.support := by
      dsimp only [K]
      rw [MvPolynomial.support_homogeneousComponent]
      exact Finset.mem_filter.mpr
        ⟨hd, hdegree'.trans hqtotal⟩
    exact fun hzero => by simp [hzero] at hdK
  have hHperm (e : Equiv.Perm (Fin (m + 1))) :
      MvPolynomial.rename e H =
        ((Equiv.Perm.sign e : ℤˣ) : ℤ) • H := by
    dsimp only [H, D]
    exact homogeneousComponent_rename_perm_rat m p f
      hprep hpfull (Nat.choose (m + 1) 2) hpdegree e
  have hKperm (e : Equiv.Perm (Fin (m + 1))) :
      MvPolynomial.rename e K =
        ((Equiv.Perm.sign e : ℤˣ) : ℤ) • K := by
    dsimp only [K, D]
    exact homogeneousComponent_rename_perm_rat m q g
      hqrep hqfull (Nat.choose (m + 1) 2) hqdegree e
  obtain ⟨c, htop⟩ :=
    homogeneous_alternating_proportional (m + 1) H K
      (MvPolynomial.homogeneousComponent_isHomogeneous D p)
      (MvPolynomial.homogeneousComponent_isHomogeneous D q)
      hHperm hKperm hKne
  let r := p - C c * q
  have hrtop :
      MvPolynomial.homogeneousComponent D r = 0 := by
    dsimp only [r]
    rw [map_sub, MvPolynomial.homogeneousComponent_C_mul]
    exact sub_eq_zero.mpr htop
  have hrdegree : r.totalDegree ≤ D := by
    dsimp only [r, D]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hpdegree ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hqdegree
  have hrrep : ∀ row,
      MvPolynomial.eval (intCastFun row) r = f row - c * g row := by
    intro row
    dsimp only [r]
    rw [MvPolynomial.eval_sub, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, hprep, hqrep]
  have hrfull :
      IsFullyShiftAntisymmetricRat (m + 1)
        (fun row => f row - c * g row) :=
    fullyShiftAntisymmetricRat_sub_smul
      (m + 1) f g c hpfull hqfull
  have hrzero : r = 0 := by
    by_contra hrne
    have hrmin : D ≤ r.totalDegree :=
      choose_le_totalDegree_of_fullShiftRat (m + 1) r
        (fun row => f row - c * g row)
        hrrep hrfull hrne
    have hrtotal : r.totalDegree = D := by omega
    have hrsupport : r.support.Nonempty :=
      MvPolynomial.support_nonempty.mpr hrne
    obtain ⟨d, hd, hdegree⟩ :=
      r.support.exists_mem_eq_sup hrsupport (fun e => e.degree)
    have hdegree' : d.degree = r.totalDegree := by
      simpa only [MvPolynomial.totalDegree, Finsupp.degree_apply,
        Finsupp.sum] using hdegree.symm
    have hdtop :
        d ∈ (MvPolynomial.homogeneousComponent D r).support := by
      rw [MvPolynomial.support_homogeneousComponent]
      exact Finset.mem_filter.mpr
        ⟨hd, hdegree'.trans hrtotal⟩
    rw [hrtop] at hdtop
    simp at hdtop
  refine ⟨c, ?_⟩
  exact sub_eq_zero.mp hrzero

lemma interlacingCount_pos :
    ∀ n : ℕ, 0 < interlacingCount n
  | 0 => by simp
  | n + 1 => by
      rw [interlacingCount_succ_eq_sum_topRefinedCount]
      have hle :
          topRefinedCount n 0 ≤
            ∑ k : Fin (n + 1), topRefinedCount n k := by
        exact Finset.single_le_sum
          (fun k hk => Nat.zero_le (topRefinedCount n k))
          (Finset.mem_univ (0 : Fin (n + 1)))
      rw [topRefinedCount_zero_eq_interlacingCount] at hle
      exact (interlacingCount_pos n).trans_le hle

lemma generalizedTrianglePolynomialFin_ne_zero
    (n : ℕ) :
    generalizedTrianglePolynomialFin n ≠ 0 := by
  let k : Fin (n + 1) := 0
  let row : Fin n → ℤ := finRowToInt (Fin.succAbove k)
  have htoppos : 0 < topRefinedCount n k := by
    dsimp only [k]
    rw [topRefinedCount_zero_eq_interlacingCount]
    exact interlacingCount_pos n
  have hcount :=
    topRefinedCount_eq_generalizedTriangleCount n k
  have hcountne :
      generalizedTriangleCount n row ≠ 0 := by
    dsimp only [row]
    rw [← hcount]
    exact_mod_cast (Nat.ne_of_gt htoppos)
  intro hzero
  have heval := generalizedTrianglePolynomialFin_eval n row
  rw [hzero] at heval
  apply hcountne
  have hevalZero :
      (generalizedTriangleCount n row : ℚ) = 0 := by
    simpa using heval.symm
  exact_mod_cast hevalZero

lemma cyclicResidualPolynomial_proportional
    (n : ℕ) (s : ℤ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom)) :
    ∃ c : ℚ,
      cyclicResidualPolynomial n s =
        C c * generalizedTrianglePolynomialFin (n + 1) := by
  exact minimal_fullShift_proportional n
    (cyclicResidualPolynomial n s)
    (generalizedTrianglePolynomialFin (n + 1))
    (fun tail => (cyclicResidualValue n s tail : ℚ))
    (fun bottom => (generalizedTriangleCount (n + 1) bottom : ℚ))
    (cyclicResidualPolynomial_eval n s)
    (generalizedTrianglePolynomialFin_eval (n + 1))
    (fullyShiftAntisymmetric_cast (n + 1)
      (cyclicResidualValue n s)
      (cyclicResidualValue_isFullyShiftAntisymmetric n s))
    (fullyShiftAntisymmetric_cast (n + 1)
      (generalizedTriangleCount (n + 1))
      (generalizedTriangleCount_isFullyShiftAntisymmetric (n + 1)))
    (totalDegree_cyclicResidualPolynomial_sharp_le n s hcyclic)
    (totalDegree_generalizedTrianglePolynomialFin_le (n + 1))
    (generalizedTrianglePolynomialFin_ne_zero (n + 1))

end Submission.Helpers
