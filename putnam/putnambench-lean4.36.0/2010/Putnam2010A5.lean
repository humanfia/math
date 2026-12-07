import Mathlib

open scoped Matrix

private lemma scalar_multiple_of_cross_eq_zero {x y : Fin 3 → ℝ} (hx : x ≠ 0)
    (hxy : x ⨯₃ y = 0) : ∃ r : ℝ, r • x = y := by
  classical
  have hnotLI : ¬ LinearIndependent ℝ ![x, y] := by
    intro hLI
    exact ((crossProduct_ne_zero_iff_linearIndependent).2 hLI) hxy
  have hnot : ¬ ∀ r : ℝ, r • x ≠ y := by
    simpa [LinearIndependent.pair_iff' hx] using hnotLI
  push_neg at hnot
  exact hnot

private lemma cross_ne_zero_of_dot_eq_zero {x y : Fin 3 → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ⬝ᵥ y = 0) : x ⨯₃ y ≠ 0 := by
  intro hcross
  have hxx_pos : 0 < x ⬝ᵥ x := by
    simpa using (Matrix.dotProduct_self_star_pos_iff (v := x)).2 hx
  have hyy_pos : 0 < y ⬝ᵥ y := by
    simpa using (Matrix.dotProduct_self_star_pos_iff (v := y)).2 hy
  have hyx : y ⬝ᵥ x = 0 := by
    simpa [dotProduct_comm] using hxy
  have hleft : x ⨯₃ y ⬝ᵥ x ⨯₃ y = 0 := by
    simp [hcross]
  have hformula := cross_dot_cross x y x y
  nlinarith

private lemma eq_zero_of_parallel_and_dot_eq_zero {x y : Fin 3 → ℝ} (hx : x ≠ 0)
    (hxy_cross : x ⨯₃ y = 0) (hxy_dot : x ⬝ᵥ y = 0) : y = 0 := by
  obtain ⟨r, hr⟩ := scalar_multiple_of_cross_eq_zero hx hxy_cross
  apply dotProduct_self_eq_zero.mp
  calc
    y ⬝ᵥ y = (r • x) ⬝ᵥ y := by rw [hr]
    _ = 0 := by simp [hxy_dot]

private lemma eq_zero_of_parallel_to_two_orthogonal {x z p : Fin 3 → ℝ} (hx : x ≠ 0)
    (hz : z ≠ 0) (hxz : x ⬝ᵥ z = 0) (hxp : x ⨯₃ p = 0) (hzp : z ⨯₃ p = 0) :
    p = 0 := by
  obtain ⟨r, hr⟩ := scalar_multiple_of_cross_eq_zero hx hxp
  obtain ⟨s, hs⟩ := scalar_multiple_of_cross_eq_zero hz hzp
  apply dotProduct_self_eq_zero.mp
  calc
    p ⬝ᵥ p = (r • x) ⬝ᵥ (s • z) := by rw [hr, hs]
    _ = 0 := by simp [hxz]

private lemma eq_zero_of_cross_eq_self {x y : Fin 3 → ℝ} (hxy : x ⨯₃ y = x) : x = 0 := by
  apply dotProduct_self_eq_zero.mp
  calc
    x ⬝ᵥ x = x ⬝ᵥ (x ⨯₃ y) := by rw [hxy]
    _ = 0 := by simp

private lemma cross_ne_zero_of_smul_left_eq {r : ℝ} {x x' y : Fin 3 → ℝ}
    (hr : r ≠ 0) (hx' : r • x = x') (hxy : x ⨯₃ y ≠ 0) : x' ⨯₃ y ≠ 0 := by
  intro hzero
  have htmp : (r • x) ⨯₃ y = 0 := by
    simpa [hx'] using hzero
  have hscaled : r • (x ⨯₃ y) = 0 := by
    simpa using htmp
  exact hxy ((smul_eq_zero.mp hscaled).resolve_left hr)

private lemma dot_eq_zero_of_smul_left_eq {r : ℝ} {x x' y : Fin 3 → ℝ}
    (hr : r ≠ 0) (hx' : r • x = x') (hxy : x' ⬝ᵥ y = 0) : x ⬝ᵥ y = 0 := by
  have hscaled : r • (x ⬝ᵥ y) = 0 := by
    simpa [← hx'] using hxy
  exact (smul_eq_zero.mp hscaled).resolve_left hr

/--
Let $G$ be a group, with operation $*$. Suppose that \begin{enumerate} \item[(i)] $G$ is a subset of $\mathbb{R}^3$ (but $*$ need not be related to addition of vectors); \item[(ii)] For each $\mathbf{a},\mathbf{b} \in G$, either $\mathbf{a}\times \mathbf{b} = \mathbf{a}*\mathbf{b}$ or $\mathbf{a}\times \mathbf{b} = 0$ (or both), where $\times$ is the usual cross product in $\mathbb{R}^3$. \end{enumerate} Prove that $\mathbf{a} \times \mathbf{b} = 0$ for all $\mathbf{a}, \mathbf{b} \in G$.
-/
theorem putnam_2010_a5
    (G : Type*) [Group G]
    (i : G ↪ (Fin 3 → ℝ))
    (h : ∀ a b, (i a) ⨯₃ (i b) = i (a * b) ∨ (i a) ⨯₃ (i b) = 0)
    (a b : G) :
    (i a) ⨯₃ (i b) = 0 :=
by
  classical
  by_contra hab_nonzero
  have cross_eq_of_ne : ∀ {x y : G}, (i x) ⨯₃ (i y) ≠ 0 → (i x) ⨯₃ (i y) = i (x * y) := by
    intro x y hne
    rcases h x y with hprod | hzero
    · exact hprod
    · exact False.elim (hne hzero)
  have hcross_one : ∀ g : G, (i g) ⨯₃ (i 1) = 0 := by
    intro g
    rcases h g 1 with hprod | hzero
    · have hprod' : (i g) ⨯₃ (i 1) = i g := by simpa using hprod
      have hgzero : i g = 0 := eq_zero_of_cross_eq_self hprod'
      simp [hgzero]
    · exact hzero
  have hone_zero : i (1 : G) = 0 := by
    by_contra hone_ne
    have haone : (i a) ⨯₃ (i 1) = 0 := hcross_one a
    have hbone : (i b) ⨯₃ (i 1) = 0 := hcross_one b
    have honea : (i 1) ⨯₃ (i a) = 0 := by
      rw [← cross_anticomm (i a) (i 1), haone, neg_zero]
    have honeb : (i 1) ⨯₃ (i b) = 0 := by
      rw [← cross_anticomm (i b) (i 1), hbone, neg_zero]
    obtain ⟨ra, hra⟩ := scalar_multiple_of_cross_eq_zero hone_ne honea
    obtain ⟨rb, hrb⟩ := scalar_multiple_of_cross_eq_zero hone_ne honeb
    apply hab_nonzero
    rw [← hra, ← hrb]
    simp
  have inv_cross_zero : ∀ g : G, (i g) ⨯₃ (i g⁻¹) = 0 := by
    intro g
    rcases h g g⁻¹ with hprod | hzero
    · simpa [hone_zero] using hprod
    · exact hzero
  have inv_scalar : ∀ {g : G}, i g ≠ 0 → ∃ r : ℝ, r ≠ 0 ∧ r • i g = i g⁻¹ := by
    intro g hg
    obtain ⟨r, hr⟩ := scalar_multiple_of_cross_eq_zero hg (inv_cross_zero g)
    refine ⟨r, ?_, hr⟩
    intro hrzero
    have hginv_zero : i g⁻¹ = 0 := by
      simpa [hrzero] using hr.symm
    have hginv_one : g⁻¹ = 1 := i.injective (by rw [hginv_zero, hone_zero])
    have hg_one : g = 1 := by
      simpa using congrArg Inv.inv hginv_one
    exact hg (by simp [hg_one, hone_zero])
  have prod_parallel_of_parallel :
      ∀ {g k : G}, i g ≠ 0 → i k ≠ 0 → (i g) ⨯₃ (i k) = 0 →
        (i g) ⨯₃ (i (g * k)) = 0 := by
    intro g k hg hk hgk
    by_contra hgp
    obtain ⟨r, hr_ne, hr⟩ := inv_scalar hg
    have hginv_prod_ne : (i g⁻¹) ⨯₃ (i (g * k)) ≠ 0 := by
      exact cross_ne_zero_of_smul_left_eq hr_ne hr hgp
    have hprod_eq : (i g⁻¹) ⨯₃ (i (g * k)) = i k := by
      have hprod := cross_eq_of_ne hginv_prod_ne
      simpa [mul_assoc] using hprod
    have hperp : (i g) ⬝ᵥ (i k) = 0 := by
      have hperp_inv : (i g⁻¹) ⬝ᵥ (i k) = 0 := by
        rw [← hprod_eq]
        simp
      exact dot_eq_zero_of_smul_left_eq hr_ne hr hperp_inv
    have hk_zero : i k = 0 := eq_zero_of_parallel_and_dot_eq_zero hg hgk hperp
    exact hk hk_zero
  have hx_ne : i a ≠ 0 := by
    intro hzero
    exact hab_nonzero (by simp [hzero])
  have hy_ne : i b ≠ 0 := by
    intro hzero
    exact hab_nonzero (by simp [hzero])
  have hab_eq : (i a) ⨯₃ (i b) = i (a * b) := cross_eq_of_ne hab_nonzero
  have hz_ne : i (a * b) ≠ 0 := by
    rw [← hab_eq]
    exact hab_nonzero
  have hxz_dot : (i a) ⬝ᵥ (i (a * b)) = 0 := by
    rw [← hab_eq]
    simp
  have hxz_cross_ne : (i a) ⨯₃ (i (a * b)) ≠ 0 :=
    cross_ne_zero_of_dot_eq_zero hx_ne hz_ne hxz_dot
  obtain ⟨ra, hra_ne, hra⟩ := inv_scalar hx_ne
  have hainvc_ne : (i a⁻¹) ⨯₃ (i (a * b)) ≠ 0 := by
    exact cross_ne_zero_of_smul_left_eq hra_ne hra hxz_cross_ne
  have hb_cross : (i a⁻¹) ⨯₃ (i (a * b)) = i b := by
    have hprod := cross_eq_of_ne hainvc_ne
    simpa [mul_assoc] using hprod
  have hxy_dot : (i a) ⬝ᵥ (i b) = 0 := by
    have hperp_inv : (i a⁻¹) ⬝ᵥ (i b) = 0 := by
      rw [← hb_cross]
      simp
    exact dot_eq_zero_of_smul_left_eq hra_ne hra hperp_inv
  have hyz_dot : (i b) ⬝ᵥ (i (a * b)) = 0 := by
    rw [← hb_cross]
    simp [dotProduct_comm]
  have hbc_cross_ne : (i b) ⨯₃ (i (a * b)) ≠ 0 :=
    cross_ne_zero_of_dot_eq_zero hy_ne hz_ne hyz_dot
  have hbc_eq : (i b) ⨯₃ (i (a * b)) = i (b * (a * b)) :=
    cross_eq_of_ne hbc_cross_ne
  have hbc_vec : (i b) ⨯₃ (i (a * b)) = ((i b) ⬝ᵥ (i b)) • i a := by
    rw [← hab_eq]
    rw [cross_cross_eq_smul_sub_smul']
    simp [hxy_dot]
  have hbc_parallel_x : (i a) ⨯₃ (i (b * (a * b))) = 0 := by
    rw [← hbc_eq, hbc_vec]
    simp
  have hbc_ne : i (b * (a * b)) ≠ 0 := by
    rw [← hbc_eq]
    exact hbc_cross_ne
  have ha_bcp_parallel_x : (i a) ⨯₃ (i (a * (b * (a * b)))) = 0 :=
    prod_parallel_of_parallel hx_ne hbc_ne hbc_parallel_x
  have hcc_parallel_z : (i (a * b)) ⨯₃ (i ((a * b) * (a * b))) = 0 :=
    prod_parallel_of_parallel hz_ne hz_ne (by simp)
  have habab_zero : i ((a * b) * (a * b)) = 0 := by
    apply eq_zero_of_parallel_to_two_orthogonal hx_ne hz_ne hxz_dot
    · simpa [mul_assoc] using ha_bcp_parallel_x
    · exact hcc_parallel_z
  have habab_one : (a * b) * (a * b) = 1 :=
    i.injective (by rw [habab_zero, hone_zero])
  have hba_cross_ne : (i b) ⨯₃ (i a) ≠ 0 := by
    intro hzero
    have hneg : -((i a) ⨯₃ (i b)) = 0 := by
      simpa [cross_anticomm (i a) (i b)] using hzero
    exact hab_nonzero (neg_eq_zero.mp hneg)
  have hba_eq : (i b) ⨯₃ (i a) = i (b * a) := cross_eq_of_ne hba_cross_ne
  have hba_ne : i (b * a) ≠ 0 := by
    rw [← hba_eq]
    exact hba_cross_ne
  have hba_as_neg_z : i (b * a) = -i (a * b) := by
    rw [← hba_eq, ← hab_eq]
    exact (cross_anticomm (i a) (i b)).symm
  have hba_c_parallel : (i (b * a)) ⨯₃ (i (a * b)) = 0 := by
    simp [hba_as_neg_z]
  have hba_prod_parallel : (i (b * a)) ⨯₃ (i ((b * a) * (a * b))) = 0 :=
    prod_parallel_of_parallel hba_ne hz_ne hba_c_parallel
  have hbac_parallel_z : (i (a * b)) ⨯₃ (i ((b * a) * (a * b))) = 0 := by
    have hneg : (-i (a * b)) ⨯₃ (i ((b * a) * (a * b))) = 0 := by
      simpa [hba_as_neg_z] using hba_prod_parallel
    have hneg' : -((i (a * b)) ⨯₃ (i ((b * a) * (a * b)))) = 0 := by
      simpa only [map_neg, LinearMap.neg_apply] using hneg
    exact neg_eq_zero.mp hneg'
  have hac_eq : (i a) ⨯₃ (i (a * b)) = i (a * (a * b)) :=
    cross_eq_of_ne hxz_cross_ne
  have hac_vec : (i a) ⨯₃ (i (a * b)) = -((i a) ⬝ᵥ (i a)) • i b := by
    rw [← hab_eq]
    rw [cross_cross_eq_smul_sub_smul']
    simp [hxy_dot]
  have hac_parallel_y : (i b) ⨯₃ (i (a * (a * b))) = 0 := by
    rw [← hac_eq, hac_vec]
    simp
  have hac_ne : i (a * (a * b)) ≠ 0 := by
    rw [← hac_eq]
    exact hxz_cross_ne
  have hb_ac_parallel_y : (i b) ⨯₃ (i (b * (a * (a * b)))) = 0 :=
    prod_parallel_of_parallel hy_ne hac_ne hac_parallel_y
  have hbac_parallel_y : (i b) ⨯₃ (i ((b * a) * (a * b))) = 0 := by
    simpa [mul_assoc] using hb_ac_parallel_y
  have hbac_zero : i ((b * a) * (a * b)) = 0 := by
    apply eq_zero_of_parallel_to_two_orthogonal hy_ne hz_ne hyz_dot
    · exact hbac_parallel_y
    · exact hbac_parallel_z
  have hbac_one : (b * a) * (a * b) = 1 :=
    i.injective (by rw [hbac_zero, hone_zero])
  have hab_comm : a * b = b * a := by
    have hsame : (a * b) * (a * b) = (b * a) * (a * b) := by
      rw [habab_one, hbac_one]
    exact mul_right_cancel hsame
  have hba_eq_z : (i b) ⨯₃ (i a) = i (a * b) := by
    simpa [hab_comm] using hba_eq
  have hz_eq_neg : i (a * b) = -i (a * b) := by
    calc
      i (a * b) = (i b) ⨯₃ (i a) := hba_eq_z.symm
      _ = -((i a) ⨯₃ (i b)) := (cross_anticomm (i a) (i b)).symm
      _ = -i (a * b) := by rw [hab_eq]
  have hz_zero : i (a * b) = 0 := by
    ext j
    change i (a * b) j = 0
    have hj : i (a * b) j = -i (a * b) j := by
      simpa using congr_fun hz_eq_neg j
    linarith
  exact hz_ne hz_zero
