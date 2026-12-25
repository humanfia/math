import Submission.Obl.Forrelation__gaussian_path_assembly.Basic

namespace Submission.Obl.Forrelation__gaussian_path_assembly

open MeasureTheory ProbabilityTheory
open Submission.Lib.GaussianStein
open Submission.Lib.ForrelationSupport

/-- The selected coordinates in a prefix of the block path. -/
noncomputable def prefixSet (k t n : ℕ) (p : Fin (n + 1) → Fin (4 ^ t)) :
    Finset (Coord k t) :=
  Finset.univ.image (fun h => finProdFinEquiv (Fin.ofNat (k + 2) h.val, p h))

noncomputable def link (k t h : ℕ) (a b : Fin (4 ^ t)) (G : Noise k t) : ℝ :=
  walsh t a b * (cdfSteinKernel (G (Fin.ofNat (k + 1) h, a)) *
    gaussianPDFReal 0 1 (chainRow (walsh t) G (Fin.ofNat (k + 1) h) b))

noncomputable def prefixCoeff (k t n : ℕ) (p : Fin (n + 1) → Fin (4 ^ t))
    (G : Noise k t) : ℝ :=
  ∏ h : Fin n, link k t h.val (p h.castSucc) (p h.succ) G

noncomputable def unmatched (k t n : ℕ) (b : Fin (4 ^ t)) (G : Noise k t) : ℝ :=
  if n = k + 1 then 1 else gaussianCDF (G (Fin.ofNat (k + 1) n, b))

 theorem continuous_link (k t h : ℕ) (a b : Fin (4 ^ t)) :
    Continuous (link k t h a b) := by
  unfold link chainRow
  exact continuous_const.mul ((continuous_q.comp (continuous_apply _)).mul
    (continuous_pdf.comp (continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (continuous_apply _)))))

 theorem continuous_prefixCoeff (k t n : ℕ) (p : Fin (n + 1) → Fin (4 ^ t)) :
    Continuous (prefixCoeff k t n p) := by
  apply continuous_finsetProd
  intro h _
  exact continuous_link k t h.val _ _

 theorem continuous_unmatched (k t n : ℕ) (b : Fin (4 ^ t)) :
    Continuous (unmatched k t n b) := by
  unfold unmatched
  split_ifs
  · exact continuous_const
  · exact continuous_g.comp (continuous_apply _)

 theorem abs_unmatched_le_one (k t n : ℕ) (b : Fin (4 ^ t)) (G : Noise k t) :
    |unmatched k t n b G| ≤ 1 := by
  unfold unmatched
  split_ifs
  · norm_num
  · exact (abs_gaussianCDF_le_half _).trans (by norm_num)

 theorem abs_link_le (k t h : ℕ) (a b : Fin (4 ^ t)) (G : Noise k t) :
    |link k t h a b G| ≤ coeffBound t := by
  rw [link, abs_mul, abs_walsh]
  calc
    _ ≤ (1 / (2 : ℝ) ^ t) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (cdfSteinKernel_mul_standardGaussianPDF_le _ _) (by positivity)
    _ = _ := by simp [coeffBound, pow_succ, mul_comm]

 theorem abs_prefixCoeff_le (k t n : ℕ) (p : Fin (n + 1) → Fin (4 ^ t))
    (G : Noise k t) : |prefixCoeff k t n p G| ≤ coeffBound t ^ n := by
  rw [prefixCoeff, Finset.abs_prod]
  calc
    _ ≤ ∏ _h : Fin n, coeffBound t :=
      Finset.prod_le_prod₀ (fun h _ => abs_nonneg _) (fun h _ => abs_link_le _ _ _ _ _ _)
    _ = _ := by simp

 theorem prefixCoeff_invariant (k t n : ℕ) (hn : n ≤ k)
    (p : Fin (n + 1) → Fin (4 ^ t)) (G : Noise k t) (x : ℝ) :
    prefixCoeff k t n p (Function.update G (Fin.ofNat (k + 1) n, p (Fin.last n)) x) =
      prefixCoeff k t n p G := by
  apply Finset.prod_congr rfl
  intro h _
  have hne : Fin.ofNat (k + 1) h.val ≠ Fin.ofNat (k + 1) n := by
    intro he
    have hv := congrArg Fin.val he
    change h.val % (k + 1) = n % (k + 1) at hv
    rw [Nat.mod_eq_of_lt (by have := h.isLt; omega), Nat.mod_eq_of_lt (by omega)] at hv
    have := h.isLt
    omega
  unfold link chainRow
  have hu (j : Fin (4 ^ t)) :
      Function.update G (Fin.ofNat (k + 1) n, p (Fin.last n)) x
        (Fin.ofNat (k + 1) h.val, j) = G (Fin.ofNat (k + 1) h.val, j) :=
    Function.update_of_ne (fun he => hne (congrArg Prod.fst he)) _ _
  simp only [hu]

 theorem prefixSet_last (k t n : ℕ) (hn : n ≤ k)
    (p : Fin (n + 1) → Fin (4 ^ t)) :
    finProdFinEquiv ((Fin.ofNat (k + 1) n).castSucc, p (Fin.last n)) ∈
      prefixSet k t n p := by
  apply Finset.mem_image.mpr
  refine ⟨Fin.last n, Finset.mem_univ _, ?_⟩
  congr 1
  apply Prod.ext
  · apply Fin.ext
    change n % (k + 2) = n % (k + 1)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rfl

 theorem prefixSet_next_not_mem (k t n : ℕ) (hn : n ≤ k)
    (p : Fin (n + 1) → Fin (4 ^ t)) (b : Fin (4 ^ t)) :
    finProdFinEquiv ((Fin.ofNat (k + 1) n).succ, b) ∉ prefixSet k t n p := by
  intro hm
  obtain ⟨h, _, he⟩ := Finset.mem_image.mp hm
  have hv := congrArg (fun z : Fin (k + 2) × Fin (4 ^ t) => z.1.val)
    (finProdFinEquiv.injective he)
  change h.val % (k + 2) = n % (k + 1) + 1 at hv
  rw [Nat.mod_eq_of_lt (by have := h.isLt; omega), Nat.mod_eq_of_lt (by omega)] at hv
  have := h.isLt
  omega

 theorem prefixSet_snoc (k t n : ℕ) (hn : n ≤ k)
    (p : Fin (n + 1) → Fin (4 ^ t)) (b : Fin (4 ^ t)) :
    prefixSet k t (n + 1) (Fin.snoc p b) =
      insert (finProdFinEquiv ((Fin.ofNat (k + 1) n).succ, b)) (prefixSet k t n p) := by
  classical
  unfold prefixSet
  rw [Fin.univ_castSuccEmb, Finset.cons_eq_insert, Finset.image_insert,
    Finset.map_eq_image, Finset.image_image]
  have hl : Fin.ofNat (k + 2) (n + 1) = (Fin.ofNat (k + 1) n).succ := by
    apply Fin.ext
    change (n + 1) % (k + 2) = n % (k + 1) + 1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [Fin.val_last, Fin.snoc_last, hl, Fin.coe_castSuccEmb, Fin.val_castSucc, Fin.snoc_castSucc,
    Function.comp_def]

 theorem prefixCoeff_snoc (k t n : ℕ) (p : Fin (n + 1) → Fin (4 ^ t))
    (b : Fin (4 ^ t)) (G : Noise k t) :
    prefixCoeff k t (n + 1) (Fin.snoc p b) G =
      prefixCoeff k t n p G * link k t n (p (Fin.last n)) b G := by
  unfold prefixCoeff
  rw [Fin.prod_univ_castSucc]
  refine congrArg₂ (fun x y : ℝ => x * y) ?_ ?_
  · apply Finset.prod_congr rfl
    intro h _
    have he : h.castSucc.succ = h.succ.castSucc := by ext; rfl
    simp only [Fin.val_castSucc, Fin.snoc_castSucc, he]
  · simp only [Fin.val_last, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

 theorem prefixSet_full (k t : ℕ) (p : Fin (k + 2) → Fin (4 ^ t)) :
    prefixSet k t (k + 1) p = Submission.Lib.ForrelationSupport.pathSet p := by
  unfold prefixSet Submission.Lib.ForrelationSupport.pathSet
  simp only [ofNat_val]

 theorem prefixSet_zero (k t : ℕ) (p : Fin 1 → Fin (4 ^ t)) :
    prefixSet k t 0 p = {finProdFinEquiv (0, p 0)} := by
  simp [prefixSet, Finset.univ_unique, Fin.default_eq_zero]

end Submission.Obl.Forrelation__gaussian_path_assembly
