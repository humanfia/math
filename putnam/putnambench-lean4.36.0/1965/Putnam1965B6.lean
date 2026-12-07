import Mathlib

set_option maxHeartbeats 1000000

open EuclideanGeometry
open scoped RealInnerProductSpace

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

private lemma first_ne_second_of_ncard_quad
    {α : Type*} {A B C D : α} {S : Set α}
    (hS : S = {A, B, C, D}) (hdistinct : S.ncard = 4) : A ≠ B := by
  have hcard : ({A, B, C, D} : Set α).ncard = 4 := by
    simpa [hS] using hdistinct
  intro hAB
  have hsub : ({A, B, C, D} : Set α) ⊆ ({B, C, D} : Set α) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl hAB
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hle3 : ({B, C, D} : Set α).ncard ≤ 3 := by
    calc
      ({B, C, D} : Set α).ncard ≤ ({C, D} : Set α).ncard + 1 := by
        exact Set.ncard_insert_le B ({C, D} : Set α)
      _ ≤ 2 + 1 := by
        gcongr
        calc
          ({C, D} : Set α).ncard ≤ ({D} : Set α).ncard + 1 := by
            exact Set.ncard_insert_le C ({D} : Set α)
          _ ≤ 1 + 1 := by
            gcongr
            simp
          _ = 2 := by norm_num
      _ = 3 := by norm_num
  have hle : ({A, B, C, D} : Set α).ncard ≤ 3 :=
    (Set.ncard_le_ncard hsub).trans hle3
  omega

private lemma exists_smul_of_inner_rightAngleRotation_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) {w v : E} (hw : w ≠ 0)
    (h : ⟪o.rightAngleRotation w, v⟫ = 0) :
    ∃ a : ℝ, a • w = v := by
  have hmem : v ∈ (ℝ ∙ (o.rightAngleRotation w))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact h
  have hle : ℝ ∙ w ≤ (ℝ ∙ (o.rightAngleRotation w))ᗮ := by
    rw [Submodule.span_singleton_le_iff_mem]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [real_inner_comm]
  have hfin1 : Module.finrank ℝ (ℝ ∙ w : Submodule ℝ E) = 1 := by
    exact finrank_span_singleton hw
  have hJw : o.rightAngleRotation w ≠ 0 := by
    intro h0
    have hz := congrArg (fun x => o.rightAngleRotation.symm x) h0
    exact hw (by simpa using hz)
  have hfin2 : Module.finrank ℝ ((ℝ ∙ (o.rightAngleRotation w))ᗮ : Submodule ℝ E) = 1 := by
    simpa using (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (E := E) (n := 1) hJw)
  have heq : ℝ ∙ w = (ℝ ∙ (o.rightAngleRotation w))ᗮ := by
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin1, hfin2])
  rw [← heq] at hmem
  rwa [Submodule.mem_span_singleton] at hmem

private lemma common_center_of_inner_ne_zero
    (A B C D : EuclideanSpace ℝ (Fin 2)) {u : EuclideanSpace ℝ (Fin 2)}
    (huAB : ⟪u, B -ᵥ A⟫ = 0)
    (hden : ⟪u, D -ᵥ C⟫ ≠ 0) :
    ∃ O, O ∈ AffineSubspace.perpBisector A B ∧
      O ∈ AffineSubspace.perpBisector C D := by
  let M₁ := midpoint ℝ A B
  let M₂ := midpoint ℝ C D
  let den : ℝ := ⟪u, D -ᵥ C⟫
  let num : ℝ := ⟪M₁ -ᵥ M₂, D -ᵥ C⟫
  let t : ℝ := - num / den
  let O := t • u +ᵥ M₁
  refine ⟨O, ?_, ?_⟩
  · rw [AffineSubspace.mem_perpBisector_iff_inner_eq_zero]
    have h : ⟪t • u, B -ᵥ A⟫ = 0 := by
      rw [inner_smul_left, huAB, mul_zero]
    simpa [O, M₁] using h
  · rw [AffineSubspace.mem_perpBisector_iff_inner_eq_zero]
    have hvec : O -ᵥ M₂ = t • u + (M₁ -ᵥ M₂) := by
      dsimp [O]
      abel
    rw [hvec, inner_add_left, inner_smul_left]
    dsimp [t, num, den] at hden ⊢
    simp
    field_simp [hden]
    ring

private lemma collinear_of_normal_midpoint_eq_zero
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    (A B C D : EuclideanSpace ℝ (Fin 2))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (hAB : A ≠ B)
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu_def : u = (‖B -ᵥ A‖)⁻¹ • o.rightAngleRotation (B -ᵥ A))
    (huCD : ⟪u, D -ᵥ C⟫ = 0)
    (hmid : ⟪midpoint ℝ C D -ᵥ midpoint ℝ A B, u⟫ = 0) :
    Collinear ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let w : EuclideanSpace ℝ (Fin 2) := B -ᵥ A
  have hw : w ≠ 0 := by
    dsimp [w]
    exact vsub_ne_zero.mpr hAB.symm
  have hnormw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hJCD : ⟪o.rightAngleRotation w, D -ᵥ C⟫ = 0 := by
    have htmp := huCD
    rw [hu_def] at htmp
    change ⟪(‖w‖)⁻¹ • o.rightAngleRotation w, D -ᵥ C⟫ = 0 at htmp
    rw [inner_smul_left] at htmp
    have hmul : (‖w‖)⁻¹ * ⟪o.rightAngleRotation w, D -ᵥ C⟫ = 0 := by
      simpa using htmp
    exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hnormw)
  have hJmid : ⟪o.rightAngleRotation w, midpoint ℝ C D -ᵥ midpoint ℝ A B⟫ = 0 := by
    have hmid' : ⟪u, midpoint ℝ C D -ᵥ midpoint ℝ A B⟫ = 0 := by
      simpa [real_inner_comm] using hmid
    have htmp := hmid'
    rw [hu_def] at htmp
    change ⟪(‖w‖)⁻¹ • o.rightAngleRotation w, midpoint ℝ C D -ᵥ midpoint ℝ A B⟫ = 0 at htmp
    rw [inner_smul_left] at htmp
    have hmul : (‖w‖)⁻¹ * ⟪o.rightAngleRotation w, midpoint ℝ C D -ᵥ midpoint ℝ A B⟫ = 0 := by
      simpa using htmp
    exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hnormw)
  obtain ⟨a, ha⟩ := exists_smul_of_inner_rightAngleRotation_eq_zero o hw hJCD
  obtain ⟨b, hb⟩ := exists_smul_of_inner_rightAngleRotation_eq_zero o hw hJmid
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := line[ℝ, A, B]
  have hM₁ : midpoint ℝ A B ∈ L := by
    change midpoint ℝ A B ∈ line[ℝ, A, B]
    simpa [midpoint] using (AffineMap.lineMap_mem_affineSpan_pair (⅟2 : ℝ) A B)
  have hdir_w : w ∈ L.direction := by
    dsimp [L, w]
    rw [direction_affineSpan, vectorSpan_pair_rev]
    exact Submodule.mem_span_singleton_self (B -ᵥ A)
  have hM₂ : midpoint ℝ C D ∈ L := by
    rw [← vsub_vadd (midpoint ℝ C D) (midpoint ℝ A B)]
    rw [← hb]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ hdir_w) hM₁
  have hC : C ∈ L := by
    rw [← vsub_vadd C (midpoint ℝ C D)]
    have hv : C -ᵥ midpoint ℝ C D = (⅟2 : ℝ) • (C -ᵥ D) := by
      simp
    rw [hv]
    have hcw : C -ᵥ D = (-a) • w := by
      rw [← neg_vsub_eq_vsub_rev, ← ha, neg_smul]
    rw [hcw]
    exact AffineSubspace.vadd_mem_of_mem_direction (by
      simpa [smul_smul] using Submodule.smul_mem L.direction ((⅟2 : ℝ) * (-a)) hdir_w) hM₂
  have hD : D ∈ L := by
    rw [← vsub_vadd D (midpoint ℝ C D)]
    have hv : D -ᵥ midpoint ℝ C D = (⅟2 : ℝ) • (D -ᵥ C) := by
      simp
    rw [hv, ← ha]
    exact AffineSubspace.vadd_mem_of_mem_direction (by
      simpa [smul_smul] using Submodule.smul_mem L.direction ((⅟2 : ℝ) * a) hdir_w) hM₂
  have hcol : Collinear ℝ ({C, D, A, B} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_insert_of_mem_affineSpan_pair hC hD
  have hset : ({C, D, A, B} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C, D} := by
    ext x
    simp [or_left_comm, or_comm]
  simpa [hset] using hcol

private lemma norm_smul_add_lt_add_of_inner_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (huv : ⟪u, v⟫ = 0)
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hlarge : ‖v‖ ^ 2 < 2 * T * ε + ε ^ 2) :
    ‖T • u + v‖ < T + ε := by
  have horth : ⟪T • u, v⟫ = 0 := by
    rw [inner_smul_left, huv, mul_zero]
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hTu : ‖T • u‖ = T := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hT]
  have hsq' : ‖T • u + v‖ ^ 2 = T ^ 2 + ‖v‖ ^ 2 := by
    simpa [pow_two, hTu] using hsq
  have hsq_lt : ‖T • u + v‖ ^ 2 < (T + ε) ^ 2 := by
    rw [hsq']
    nlinarith [hlarge]
  exact (sq_lt_sq₀ (norm_nonneg _) (le_of_lt (add_pos hT hε))).mp hsq_lt

private lemma exists_pos_large_for_two
    {a b ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ a < 2 * T * ε + ε ^ 2 ∧ b < 2 * T * ε + ε ^ 2 := by
  obtain ⟨T, hT⟩ := exists_gt (max 1 (max (a / (2 * ε)) (b / (2 * ε))))
  refine ⟨T, ?_, ?_, ?_⟩
  · have : (1 : ℝ) < T := lt_of_le_of_lt (le_max_left _ _) hT
    linarith
  · have hquot : a / (2 * ε) < T := by
      exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hT
    have hpos : 0 < 2 * ε := by positivity
    have : a < T * (2 * ε) := by
      rwa [div_lt_iff₀ hpos] at hquot
    nlinarith [sq_nonneg ε]
  · have hquot : b / (2 * ε) < T := by
      exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hT
    have hpos : 0 < 2 * ε := by positivity
    have : b < T * (2 * ε) := by
      rwa [div_lt_iff₀ hpos] at hquot
    nlinarith [sq_nonneg ε]

private lemma exists_separated_centers_of_parallel_chords
    (A B C D : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu_norm : ‖u‖ = 1)
    (huAB : ⟪u, B -ᵥ A⟫ = 0)
    (huCD : ⟪u, D -ᵥ C⟫ = 0)
    (hdelta : 0 < ⟪midpoint ℝ C D -ᵥ midpoint ℝ A B, u⟫) :
    ∃ P Q, P ∈ AffineSubspace.perpBisector A B ∧
      Q ∈ AffineSubspace.perpBisector C D ∧
      dist P A + dist Q C < dist P Q := by
  let M₁ := midpoint ℝ A B
  let M₂ := midpoint ℝ C D
  let δ := ⟪M₂ -ᵥ M₁, u⟫
  have hδ : 0 < δ := by simpa [δ, M₁, M₂] using hdelta
  let ε := δ / 4
  have hε : 0 < ε := by positivity
  obtain ⟨T, hTpos, hlarge₁, hlarge₂⟩ :=
    exists_pos_large_for_two (a := ‖M₁ -ᵥ A‖ ^ 2) (b := ‖M₂ -ᵥ C‖ ^ 2) hε
  let P := (-T) • u +ᵥ M₁
  let Q := T • u +ᵥ M₂
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · rw [AffineSubspace.mem_perpBisector_iff_inner_eq_zero]
    have h : ⟪(-T) • u, B -ᵥ A⟫ = 0 := by
      rw [inner_smul_left, huAB, mul_zero]
    simpa [P, M₁] using h
  · rw [AffineSubspace.mem_perpBisector_iff_inner_eq_zero]
    have h : ⟪T • u, D -ᵥ C⟫ = 0 := by
      rw [inner_smul_left, huCD, mul_zero]
    simpa [Q, M₂] using h
  · have horth₁ : ⟪-u, M₁ -ᵥ A⟫ = 0 := by
      rw [inner_neg_left, midpoint_vsub_left, inner_smul_right, huAB, mul_zero, neg_zero]
    have horth₂ : ⟪u, M₂ -ᵥ C⟫ = 0 := by
      rw [midpoint_vsub_left, inner_smul_right, huCD, mul_zero]
    have hdistPA : dist P A < T + ε := by
      have hnorm : dist P A = ‖T • (-u) + (M₁ -ᵥ A)‖ := by
        rw [dist_eq_norm_vsub (V := EuclideanSpace ℝ (Fin 2))]
        congr 1
        dsimp [P]
        module
      rw [hnorm]
      exact norm_smul_add_lt_add_of_inner_eq_zero (by simpa using hu_norm) horth₁ hε hTpos hlarge₁
    have hdistQC : dist Q C < T + ε := by
      have hnorm : dist Q C = ‖T • u + (M₂ -ᵥ C)‖ := by
        rw [dist_eq_norm_vsub (V := EuclideanSpace ℝ (Fin 2))]
        congr 1
        dsimp [Q]
        abel
      rw [hnorm]
      exact norm_smul_add_lt_add_of_inner_eq_zero hu_norm horth₂ hε hTpos hlarge₂
    have hcenter_lower : 2 * T + δ ≤ dist P Q := by
      have hvec : Q -ᵥ P = (M₂ -ᵥ M₁) + (2 * T) • u := by
        dsimp [P, Q]
        module
      have hinner : ⟪Q -ᵥ P, u⟫ = δ + 2 * T := by
        rw [hvec]
        dsimp [δ]
        simp [inner_add_left, inner_smul_left, hu_norm]
      have habs : |⟪Q -ᵥ P, u⟫| ≤ ‖Q -ᵥ P‖ * ‖u‖ := abs_real_inner_le_norm _ _
      have hproj : δ + 2 * T ≤ ‖Q -ᵥ P‖ := by
        rw [hinner] at habs
        have hpos : 0 ≤ δ + 2 * T := by positivity
        rw [abs_of_nonneg hpos, hu_norm, mul_one] at habs
        exact habs
      have hdist : dist P Q = ‖Q -ᵥ P‖ := by
        rw [dist_comm, dist_eq_norm_vsub (V := EuclideanSpace ℝ (Fin 2))]
      linarith
    have hsum : dist P A + dist Q C < 2 * T + 2 * ε := by linarith
    have hgap : 2 * T + 2 * ε < 2 * T + δ := by
      dsimp [ε]
      linarith
    exact lt_of_lt_of_le (lt_trans hsum hgap) hcenter_lower

private lemma separated_centers_contradict
    (A B C D : EuclideanSpace ℝ (Fin 2))
    (hABCD : ∀ r s : ℝ, ∀ P Q,
      dist P A = r ∧ dist P B = r ∧ dist Q C = s ∧ dist Q D = s →
      ∃ I, dist P I = r ∧ dist Q I = s)
    {P Q : EuclideanSpace ℝ (Fin 2)}
    (hP : P ∈ AffineSubspace.perpBisector A B)
    (hQ : Q ∈ AffineSubspace.perpBisector C D)
    (hsep : dist P A + dist Q C < dist P Q) : False := by
  have hPdist : dist P A = dist P B := AffineSubspace.mem_perpBisector_iff_dist_eq.mp hP
  have hQdist : dist Q C = dist Q D := AffineSubspace.mem_perpBisector_iff_dist_eq.mp hQ
  have hant : dist P A = dist P A ∧ dist P B = dist P A ∧
      dist Q C = dist Q C ∧ dist Q D = dist Q C := by
    exact ⟨rfl, hPdist.symm, rfl, hQdist.symm⟩
  obtain ⟨I, hPI, hQI⟩ := hABCD (dist P A) (dist Q C) P Q hant
  have htri' : dist P Q ≤ dist P A + dist Q C := by
    calc
      dist P Q ≤ dist P I + dist I Q := dist_triangle P I Q
      _ = dist P A + dist Q C := by rw [hPI, dist_comm I Q, hQI]
  linarith

/--
Let $A$, $B$, $C$, and $D$ be four distinct points for which every circle through $A$ and $B$ intersects every circle through $C$ and $D$. Prove that $A$, $B$, $C$ and $D$ are either collinear (all lying on the same line) or cocyclic (all lying on the same circle).
-/
theorem putnam_1965_b6
    (A B C D : EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hS : S = {A, B, C, D})
    (hdistinct : S.ncard = 4)
    (through : (ℝ × (EuclideanSpace ℝ (Fin 2))) → (EuclideanSpace ℝ (Fin 2)) → Prop)
    (through_def : through = fun (r, P) => fun Q => dist P Q = r)
    (hABCD : ∀ r s : ℝ, ∀ P Q,
      through (r, P) A ∧ through (r, P) B ∧ through (s, Q) C ∧ through (s, Q) D →
      ∃ I, through (r, P) I ∧ through (s, Q) I) :
    Collinear ℝ S ∨ ∃ r : ℝ, ∃ P, ∀ Q ∈ S, through (r, P) Q :=
  by
  subst through
  have hAB : A ≠ B := first_ne_second_of_ncard_quad hS hdistinct
  by_cases hcommon : ∃ O, O ∈ AffineSubspace.perpBisector A B ∧
      O ∈ AffineSubspace.perpBisector C D
  · rcases hcommon with ⟨O, hOAB, hOCD⟩
    right
    have hOABdist : dist O A = dist O B :=
      AffineSubspace.mem_perpBisector_iff_dist_eq.mp hOAB
    have hOCDdist : dist O C = dist O D :=
      AffineSubspace.mem_perpBisector_iff_dist_eq.mp hOCD
    have hant : dist O A = dist O A ∧ dist O B = dist O A ∧
        dist O C = dist O C ∧ dist O D = dist O C := by
      exact ⟨rfl, hOABdist.symm, rfl, hOCDdist.symm⟩
    obtain ⟨_, hIA, hIC⟩ := hABCD (dist O A) (dist O C) O O hant
    refine ⟨dist O A, O, ?_⟩
    intro X hXS
    rw [hS] at hXS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hXS
    rcases hXS with rfl | rfl | rfl | rfl
    · rfl
    · exact hOABdist.symm
    · exact hIC.symm.trans hIA
    · exact hOCDdist.symm.trans (hIC.symm.trans hIA)
  · by_cases hcolS : Collinear ℝ S
    · exact Or.inl hcolS
    · exfalso
      let E := EuclideanSpace ℝ (Fin 2)
      have hfin : Module.finrank ℝ E = 2 := by simp [E]
      haveI : Fact (Module.finrank ℝ E = 2) := ⟨hfin⟩
      let o : Orientation ℝ E (Fin 2) :=
        Orientation.reindex ℝ E (finCongr hfin) (stdOrthonormalBasis ℝ E).toBasis.orientation
      let w : E := B -ᵥ A
      have hw : w ≠ 0 := by
        dsimp [w]
        exact vsub_ne_zero.mpr hAB.symm
      let u : E := (‖w‖)⁻¹ • o.rightAngleRotation w
      have hu_def : u = (‖B -ᵥ A‖)⁻¹ • o.rightAngleRotation (B -ᵥ A) := by
        rfl
      have hnormw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, LinearIsometryEquiv.norm_map]
        rw [Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg w)]
        exact inv_mul_cancel₀ hnormw
      have huAB : ⟪u, B -ᵥ A⟫ = 0 := by
        dsimp [u, w]
        rw [inner_smul_left, Orientation.inner_rightAngleRotation_self, mul_zero]
      have huCD : ⟪u, D -ᵥ C⟫ = 0 := by
        by_contra hne
        exact hcommon (common_center_of_inner_ne_zero A B C D huAB hne)
      let M₁ := midpoint ℝ A B
      let M₂ := midpoint ℝ C D
      have hδnz : ⟪M₂ -ᵥ M₁, u⟫ ≠ 0 := by
        intro hδzero
        have hcolquad : Collinear ℝ ({A, B, C, D} : Set E) :=
          collinear_of_normal_midpoint_eq_zero A B C D o hAB hu_def huCD (by
            simpa [M₁, M₂] using hδzero)
        exact hcolS (by simpa [hS] using hcolquad)
      obtain ⟨P, Q, hP, hQ, hsep⟩ : ∃ P Q, P ∈ AffineSubspace.perpBisector A B ∧
          Q ∈ AffineSubspace.perpBisector C D ∧ dist P A + dist Q C < dist P Q := by
        by_cases hδpos : 0 < ⟪M₂ -ᵥ M₁, u⟫
        · exact exists_separated_centers_of_parallel_chords A B C D hu_norm huAB huCD (by
            simpa [M₁, M₂] using hδpos)
        · have hδneg : ⟪M₂ -ᵥ M₁, u⟫ < 0 := by
            exact lt_of_le_of_ne (not_lt.mp hδpos) hδnz
          have hδpos_neg : 0 < ⟪midpoint ℝ C D -ᵥ midpoint ℝ A B, -u⟫ := by
            rw [inner_neg_right]
            simpa [M₁, M₂] using (neg_pos.mpr hδneg)
          exact exists_separated_centers_of_parallel_chords A B C D (u := -u)
            (by simpa using hu_norm) (by simpa using huAB) (by simpa using huCD) hδpos_neg
      exact separated_centers_contradict A B C D hABCD hP hQ hsep
