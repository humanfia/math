import Mathlib
import ChallengeDeps
import Submission.Obl.CD_on_line_MN
import Submission.Obl.P_linear_relations
import Submission.Obl.P_norm_relation
set_option linter.unusedVariables false

/-!
# `Submission.T_mem_circumsphere_BEF`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.T_mem_circumsphere_BEF`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/T_mem_circumsphere_BEF/`
belong to this obligation.

Strategy (Claim 2 of the parent's proof): let `Q` be the circumcentre of `BEF`.  We show that
`Q` lies on the perpendicular bisector of `MN`, hence `QM = QN`; since `B` and
`T = (N - A) + M` are the reflections of one another in that bisector, `QT = QB`, i.e. `T`
lies on the circumsphere.  All of this is proved with inner-product algebra in the
two-dimensional space `V`, using the children `CD_on_line_MN`, `P_linear_relations` and
`P_norm_relation`.
-/

namespace Submission.Obl.T_mem_circumsphere_BEF

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If `z` is equidistant from `x` and `y`, and `‖x‖ = ‖y‖`, then `z` is orthogonal to
`y - x`. -/
lemma inner_eq_zero_of_dist_eq_norm_eq {x y z : V}
    (h : ‖z - x‖ = ‖z - y‖) (hxy : ‖x‖ = ‖y‖) : inner ℝ z (y - x) = 0 := by
  have hsq : ‖z - x‖ ^ 2 = ‖z - y‖ ^ 2 := by rw [h]
  rw [norm_sub_sq_real, norm_sub_sq_real, hxy] at hsq
  rw [inner_sub_right]
  linarith

/-- If `z` is equidistant from `x` and `y`, and `x`, `y` are equidistant from `n`, then
`z - n` is orthogonal to `y - x`. -/
lemma inner_sub_eq_zero_of_dist_eq {x y z n : V}
    (h : ‖z - x‖ = ‖z - y‖) (hxy : ‖x - n‖ = ‖y - n‖) :
    inner ℝ (z - n) (y - x) = 0 := by
  have hsq : ‖z - x‖ ^ 2 = ‖z - y‖ ^ 2 := by rw [h]
  have hsq2 : ‖x - n‖ ^ 2 = ‖y - n‖ ^ 2 := by rw [hxy]
  rw [norm_sub_sq_real, norm_sub_sq_real] at hsq
  rw [norm_sub_sq_real, norm_sub_sq_real] at hsq2
  rw [← real_inner_comm x n, ← real_inner_comm y n] at hsq2
  simp only [inner_sub_left, inner_sub_right]
  linarith [hsq, hsq2]

/-- In a two-dimensional inner product space, a vector orthogonal to two linearly
independent vectors is zero. -/
lemma eq_zero_of_inner_eq_zero {u v w : V} (hV : Module.finrank ℝ V = 2)
    (hli : LinearIndependent ℝ ![u, v]) (hu : inner ℝ w u = 0) (hv : inner ℝ w v = 0) :
    w = 0 := by
  have hspan : Submodule.span ℝ (Set.range ![u, v]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin]; exact hV.symm)
  have hmem : w ∈ Submodule.span ℝ (Set.range ![u, v]) := by
    rw [hspan]; exact Submodule.mem_top
  have hrange : Set.range ![u, v] = ({u, v} : Set V) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  rw [hrange] at hmem
  obtain ⟨c, e, hce⟩ := Submodule.mem_span_pair.mp hmem
  have h : inner ℝ w (c • u + e • v) = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hu, hv]
    ring
  rw [hce] at h
  exact inner_self_eq_zero.mp h

end Submission.Obl.T_mem_circumsphere_BEF

theorem Submission.T_mem_circumsphere_BEF : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)], ∀ {M N A B C D P E F H : Pt} {Ω Γ : EuclideanGeometry.Sphere Pt}, Ω.center = M → Γ.center = N → Ω.radius < Γ.radius → A ∈ (Ω ∩ Γ : Set Pt) → B ∈ (Ω ∩ Γ : Set Pt) → A ≠ B → M ≠ N → C ∈ (line[ℝ, M, N] ∩ Ω : Set Pt) → D ∈ (line[ℝ, M, N] ∩ Γ : Set Pt) → List.Sbtw ℝ [C, M, N, D] → (hACD : AffineIndependent ℝ ![A, C, D]) → P = Affine.Simplex.circumcenter (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt) → E ∈ (line[ℝ, A, P] ∩ Ω : Set Pt) → E ≠ A → F ∈ (line[ℝ, A, P] ∩ Γ : Set Pt) → F ≠ A → (hPMN : AffineIndependent ℝ ![P, M, N]) → H = Affine.Triangle.orthocenter (⟨![P, M, N], hPMN⟩ : Affine.Triangle ℝ Pt) → (hBEF : AffineIndependent ℝ ![B, E, F]) → ((N -ᵥ A) +ᵥ M) ∈ (⟨![B, E, F], hBEF⟩ : Affine.Triangle ℝ Pt).circumsphere := by
  intro V Pt _ _ _ _ hfact M N A B C D P E F H Ω Γ
    hΩc hΓc hRlt hA hB hAB hMN hC hD hSbtw hACD hP hE hEA hF hFA hPMN hH hBEF
  have hV : Module.finrank ℝ V = 2 := hfact.out
  -- ## Notations
  let Q : Pt := Affine.Simplex.circumcenter (⟨![B, E, F], hBEF⟩ : Affine.Triangle ℝ Pt)
  let n : V := N -ᵥ M
  let a : V := A -ᵥ M
  let b : V := B -ᵥ M
  let e : V := E -ᵥ M
  let f : V := F -ᵥ M
  let p : V := P -ᵥ M
  let q : V := Q -ᵥ M
  let v : V := p - a
  let r : ℝ := Ω.radius
  let R : ℝ := Γ.radius
  let d : ℝ := ‖n‖
  let A0 : ℝ := (r ^ 2 + d ^ 2 - R ^ 2) / 2
  -- ## Membership and distance facts
  have hAΩ : A ∈ (Ω : Set Pt) := hA.1
  have hAΓ : A ∈ (Γ : Set Pt) := hA.2
  have hBΩ : B ∈ (Ω : Set Pt) := hB.1
  have hBΓ : B ∈ (Γ : Set Pt) := hB.2
  have hEΩ : E ∈ (Ω : Set Pt) := hE.2
  have hFΓ : F ∈ (Γ : Set Pt) := hF.2
  have hAΩd : dist A M = r := by
    have h := EuclideanGeometry.mem_sphere.mp hAΩ
    rwa [hΩc] at h
  have hAΓd : dist A N = R := by
    have h := EuclideanGeometry.mem_sphere.mp hAΓ
    rwa [hΓc] at h
  have hBΩd : dist B M = r := by
    have h := EuclideanGeometry.mem_sphere.mp hBΩ
    rwa [hΩc] at h
  have hBΓd : dist B N = R := by
    have h := EuclideanGeometry.mem_sphere.mp hBΓ
    rwa [hΓc] at h
  have hEΩd : dist E M = r := by
    have h := EuclideanGeometry.mem_sphere.mp hEΩ
    rwa [hΩc] at h
  have hFΓd : dist F N = R := by
    have h := EuclideanGeometry.mem_sphere.mp hFΓ
    rwa [hΓc] at h
  -- ## Positivity of the radii
  have hr0 : 0 ≤ r := EuclideanGeometry.Sphere.radius_nonneg_of_mem hAΩ
  have hrne : r ≠ 0 := by
    intro h0
    have h0' : Ω.radius = 0 := h0
    have hAM : A = M := by
      have h := EuclideanGeometry.mem_sphere.mp hAΩ
      rw [hΩc, h0', dist_eq_zero] at h
      exact h
    have hBM : B = M := by
      have h := EuclideanGeometry.mem_sphere.mp hBΩ
      rw [hΩc, h0', dist_eq_zero] at h
      exact h
    exact hAB (hAM.trans hBM.symm)
  have hr : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrne)
  have hR : 0 < R := lt_trans hr hRlt
  -- ## `n ≠ 0`, `d > 0`
  have hn0 : n ≠ 0 := by
    intro h0
    have hNM : N = M := by
      have h := congrArg (fun x : V => x +ᵥ M) h0
      simpa [n] using h
    exact hMN hNM.symm
  have hd_pos : 0 < d := by
    have h : d = ‖n‖ := rfl
    rw [h]
    exact norm_pos_iff.mpr hn0
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  -- ## Norms of the vectors from `M`
  have ha_norm : ‖a‖ = r := by
    dsimp only [a, r]
    rw [← dist_eq_norm_vsub V]
    exact hAΩd
  have han_norm : ‖a - n‖ = R := by
    dsimp only [a, n, R]
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V]
    exact hAΓd
  have hb_norm : ‖b‖ = r := by
    dsimp only [b, r]
    rw [← dist_eq_norm_vsub V]
    exact hBΩd
  have hbn_norm : ‖b - n‖ = R := by
    dsimp only [b, n, R]
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V]
    exact hBΓd
  have he_norm : ‖e‖ = r := by
    dsimp only [e, r]
    rw [← dist_eq_norm_vsub V]
    exact hEΩd
  have hf_norm : ‖f - n‖ = R := by
    dsimp only [f, n, R]
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V]
    exact hFΓd
  -- ## Scalar products of `a` and `b` with `n`
  have ha_n : inner ℝ a n = A0 := by
    have h1 : inner ℝ a a = r ^ 2 := by rw [real_inner_self_eq_norm_sq, ha_norm]
    have h2 : inner ℝ (a - n) (a - n) = R ^ 2 := by
      rw [real_inner_self_eq_norm_sq, han_norm]
    have h3 : inner ℝ n n = d ^ 2 := real_inner_self_eq_norm_sq n
    rw [real_inner_sub_sub_self] at h2
    rw [h1, h3] at h2
    dsimp only [A0]
    linarith
  have hb_n : inner ℝ b n = A0 := by
    have h1 : inner ℝ b b = r ^ 2 := by rw [real_inner_self_eq_norm_sq, hb_norm]
    have h2 : inner ℝ (b - n) (b - n) = R ^ 2 := by
      rw [real_inner_self_eq_norm_sq, hbn_norm]
    have h3 : inner ℝ n n = d ^ 2 := real_inner_self_eq_norm_sq n
    rw [real_inner_sub_sub_self] at h2
    rw [h1, h3] at h2
    dsimp only [A0]
    linarith
  have hnab : inner ℝ n (a - b) = 0 := by
    rw [inner_sub_right, ← real_inner_comm n a, ← real_inner_comm n b, ha_n, hb_n]
    ring
  -- ## `a ≠ b`
  have hab_ne : a - b ≠ 0 := by
    intro h0
    have hab : a = b := sub_eq_zero.mp h0
    have hAB' : A = B := by
      have h : a +ᵥ M = b +ᵥ M := by rw [hab]
      simpa [a, b] using h
    exact hAB hAB'
  -- ## Linear independence of `n` and `a - b`
  have hli_na : LinearIndependent ℝ ![n, a - b] := by
    rw [LinearIndependent.pair_iff' hn0]
    intro c hc
    have h : c * inner ℝ n n = 0 := by
      have h' := congrArg (fun z => inner ℝ z n) hc
      simp only [real_inner_smul_left] at h'
      rw [← real_inner_comm (a - b) n, hnab] at h'
      exact h'
    rw [real_inner_self_eq_norm_sq] at h
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact h1
      · exact absurd h1 hd2
    rw [hc0, zero_smul] at hc
    exact hab_ne hc.symm
  -- ## The children
  have hCD := Submission.CD_on_line_MN hΩc hΓc hMN hC hD hSbtw
  have hPlin := Submission.P_linear_relations hΩc hΓc hRlt hA hMN hC hD hSbtw hACD hP
    hCD.1 hCD.2
  have hPnorm := Submission.P_norm_relation hΩc hΓc hRlt hA hMN hC hD hSbtw hACD
    hPlin.1 hPlin.2
  have hp_n : inner ℝ p n = d * (d + R - r) / 2 := hPlin.1
  have hp_a : inner ℝ p a = -(r * (d + R - r)) / 2 := hPlin.2
  have hp_p : inner ℝ p p * (R + r - d) = r * d * (d + R - r) := hPnorm
  -- ## `E` and `F` on the line `AP`
  have hEline : E ∈ line[ℝ, A, P] := hE.1
  have hFline : F ∈ line[ℝ, A, P] := hF.1
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hEline hFline
  obtain ⟨s, hs⟩ := hEline
  obtain ⟨u, hu⟩ := hFline
  have hse : e - a = s • v := by
    have h : E -ᵥ A = s • (P -ᵥ A) := by rw [← hs, AffineMap.lineMap_apply]; simp
    have hv' : v = P -ᵥ A := by
      dsimp only [v, p, a]
      rw [vsub_sub_vsub_cancel_right]
    have he' : e - a = E -ᵥ A := by
      dsimp only [e, a]
      rw [vsub_sub_vsub_cancel_right]
    rw [he', hv']
    exact h
  have hsf : f - a = u • v := by
    have h : F -ᵥ A = u • (P -ᵥ A) := by rw [← hu, AffineMap.lineMap_apply]; simp
    have hv' : v = P -ᵥ A := by
      dsimp only [v, p, a]
      rw [vsub_sub_vsub_cancel_right]
    have hf' : f - a = F -ᵥ A := by
      dsimp only [f, a]
      rw [vsub_sub_vsub_cancel_right]
    rw [hf', hv']
    exact h
  have hs0 : s ≠ 0 := by
    intro h0
    have hEA' : E = A := by
      have h : E -ᵥ A = 0 := by
        rw [← vsub_sub_vsub_cancel_right E A M]
        rw [h0, zero_smul] at hse
        exact hse
      exact vsub_eq_zero_iff_eq.mp h
    exact hEA hEA'
  have hu0 : u ≠ 0 := by
    intro h0
    have hFA' : F = A := by
      have h : F -ᵥ A = 0 := by
        rw [← vsub_sub_vsub_cancel_right F A M]
        rw [h0, zero_smul] at hsf
        exact hsf
      exact vsub_eq_zero_iff_eq.mp h
    exact hFA hFA'
  -- ## The scalar products of `a` and `n` with `v = P - A`
  have ha_v : inner ℝ a v = -r * (d + R + r) / 2 := by
    dsimp only [v]
    rw [inner_sub_right]
    have hpa' : inner ℝ a p = -(r * (d + R - r)) / 2 := by
      rw [real_inner_comm]; exact hp_a
    have haa : inner ℝ a a = r ^ 2 := by rw [real_inner_self_eq_norm_sq, ha_norm]
    rw [hpa', haa]
    ring
  have hnv : inner ℝ n v = (R - r) * (R + r + d) / 2 := by
    dsimp only [v]
    rw [inner_sub_right]
    have hnp : inner ℝ n p = d * (d + R - r) / 2 := by
      rw [real_inner_comm]; exact hp_n
    have hna : inner ℝ n a = A0 := by rw [real_inner_comm]; exact ha_n
    rw [hnp, hna]
    dsimp only [A0]
    ring
  have hnv_ne : inner ℝ n v ≠ 0 := by
    rw [hnv]
    have h1 : 0 < R - r := by linarith
    have h2 : 0 < R + r + d := by linarith
    have h3 : 0 < (R - r) * (R + r + d) / 2 := by
      apply div_pos (mul_pos h1 h2)
      norm_num
    exact h3.ne'
  -- ## Relations from `‖e‖ = ‖a‖` and `‖f - n‖ = ‖a - n‖`
  have he_eq : e = a + s • v := by rw [← hse]; abel
  have hf_eq : f - n = (a - n) + u • v := by rw [← hsf]; abel
  have hsD : s * inner ℝ v v = -2 * inner ℝ a v := by
    have h1 : ‖a + s • v‖ = ‖a‖ := by rw [← he_eq, he_norm, ha_norm]
    have h2 : ‖a + s • v‖ ^ 2 = ‖a‖ ^ 2 := by rw [h1]
    rw [norm_add_sq_real, real_inner_smul_right,
      Submission.Obl.P_linear_relations.norm_smul_sq] at h2
    have hvv : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    rw [hvv]
    have hsum : 2 * (s * inner ℝ a v) + s ^ 2 * ‖v‖ ^ 2 = 0 := by linarith [h2]
    have hfac : s * (2 * inner ℝ a v + s * ‖v‖ ^ 2) = 0 := by
      have : s * (2 * inner ℝ a v + s * ‖v‖ ^ 2)
          = 2 * (s * inner ℝ a v) + s ^ 2 * ‖v‖ ^ 2 := by ring
      rw [this]; exact hsum
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h hs0
    · linarith
  have huD : u * inner ℝ v v = -2 * (inner ℝ a v - inner ℝ n v) := by
    have h1 : ‖(a - n) + u • v‖ = ‖a - n‖ := by rw [← hf_eq, hf_norm, han_norm]
    have h2 : ‖(a - n) + u • v‖ ^ 2 = ‖a - n‖ ^ 2 := by rw [h1]
    rw [norm_add_sq_real, real_inner_smul_right,
      Submission.Obl.P_linear_relations.norm_smul_sq] at h2
    have hvv : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    rw [hvv]
    have hsum : 2 * (u * inner ℝ (a - n) v) + u ^ 2 * ‖v‖ ^ 2 = 0 := by linarith [h2]
    have hfac : u * (2 * inner ℝ (a - n) v + u * ‖v‖ ^ 2) = 0 := by
      have : u * (2 * inner ℝ (a - n) v + u * ‖v‖ ^ 2)
          = 2 * (u * inner ℝ (a - n) v) + u ^ 2 * ‖v‖ ^ 2 := by ring
      rw [this]; exact hsum
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h hu0
    · rw [inner_sub_left] at h
      linarith
  have h_us : (u - s) * inner ℝ v v = 2 * inner ℝ n v := by
    linarith [hsD, huD]
  have hus_ne : u - s ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h_us
    exact hnv_ne (by linarith)
  -- ## `Q` is the circumcentre of `BEF`
  have hcirc := fun i : Fin 3 =>
    Affine.Simplex.dist_circumcenter_eq_circumradius
      (⟨![B, E, F], hBEF⟩ : Affine.Triangle ℝ Pt) i
  have hQB : dist B Q = (⟨![B, E, F], hBEF⟩ : Affine.Triangle ℝ Pt).circumradius := by
    have h := hcirc 0
    simpa [Q] using h
  have hQE : dist E Q = (⟨![B, E, F], hBEF⟩ : Affine.Triangle ℝ Pt).circumradius := by
    have h := hcirc 1
    simpa [Q] using h
  have hQF : dist F Q = (⟨![B, E, F], hBEF⟩ : Affine.Triangle ℝ Pt).circumradius := by
    have h := hcirc 2
    simpa [Q] using h
  have hq_b : ‖q - b‖ = dist B Q := by
    rw [dist_eq_norm_vsub V B Q]
    dsimp only [q, b]
    rw [vsub_sub_vsub_cancel_right, ← neg_vsub_eq_vsub_rev Q B, norm_neg]
  have hq_e : ‖q - e‖ = dist E Q := by
    rw [dist_eq_norm_vsub V E Q]
    dsimp only [q, e]
    rw [vsub_sub_vsub_cancel_right, ← neg_vsub_eq_vsub_rev Q E, norm_neg]
  have hq_f : ‖q - f‖ = dist F Q := by
    rw [dist_eq_norm_vsub V F Q]
    dsimp only [q, f]
    rw [vsub_sub_vsub_cancel_right, ← neg_vsub_eq_vsub_rev Q F, norm_neg]
  -- ## Orthogonality of `q` to the chords
  have hq_eb : inner ℝ q (e - b) = 0 := by
    apply Submission.Obl.T_mem_circumsphere_BEF.inner_eq_zero_of_dist_eq_norm_eq
    · rw [hq_b, hq_e, hQB, hQE]
    · rw [hb_norm, he_norm]
  have hq_nfb : inner ℝ (q - n) (f - b) = 0 := by
    apply Submission.Obl.T_mem_circumsphere_BEF.inner_sub_eq_zero_of_dist_eq
    · rw [hq_b, hq_f, hQB, hQF]
    · rw [hbn_norm, hf_norm]
  -- ## Expanding the two orthogonality relations
  have heb : e - b = (a - b) + s • v := by rw [he_eq]; abel
  have hfb : f - b = (a - b) + u • v := by rw [← hsf]; abel
  have h1 : inner ℝ q (a - b) + s * inner ℝ q v = 0 := by
    have h := hq_eb
    simp only [heb, inner_add_right, real_inner_smul_right] at h
    linarith
  have h2 : inner ℝ q (a - b) + u * (inner ℝ q v - inner ℝ n v) = 0 := by
    have h := hq_nfb
    simp only [hfb, inner_sub_left, inner_add_right, real_inner_smul_right] at h
    linarith [hnab]
  have hsub : (u - s) * inner ℝ q v = u * inner ℝ n v := by
    linarith [h1, h2]
  -- ## The value of `⟪q, v⟫`
  have hq_v : inner ℝ q v = inner ℝ n v - inner ℝ a v := by
    have e3 : (2 * inner ℝ n v) * inner ℝ q v = (u * inner ℝ n v) * inner ℝ v v := by
      have h := hsub
      have h' := h_us
      calc (2 * inner ℝ n v) * inner ℝ q v = ((u - s) * inner ℝ v v) * inner ℝ q v := by rw [← h']
        _ = ((u - s) * inner ℝ q v) * inner ℝ v v := by ring
        _ = (u * inner ℝ n v) * inner ℝ v v := by rw [h]
    have e6 : (2 * inner ℝ n v) * inner ℝ q v
        = (2 * inner ℝ n v) * (inner ℝ n v - inner ℝ a v) := by
      calc (2 * inner ℝ n v) * inner ℝ q v = (u * inner ℝ n v) * inner ℝ v v := e3
        _ = inner ℝ n v * (u * inner ℝ v v) := by ring
        _ = inner ℝ n v * (-2 * (inner ℝ a v - inner ℝ n v)) := by rw [huD]
        _ = (2 * inner ℝ n v) * (inner ℝ n v - inner ℝ a v) := by ring
    have hN2 : (2 * inner ℝ n v) ≠ 0 := by
      intro h0
      apply hnv_ne
      linarith
    exact mul_left_cancel₀ hN2 e6
  have hq_ab : inner ℝ q (a - b) = -s * (inner ℝ n v - inner ℝ a v) := by
    rw [hq_v] at h1
    linarith
  -- ## The norm and scalar product formulas for `a - b`
  have hsum_ab : a + b = (2 * A0 / d ^ 2) • n := by
    have hw_n : inner ℝ (a + b - (2 * A0 / d ^ 2) • n) n = 0 := by
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, ha_n, hb_n,
        real_inner_self_eq_norm_sq]
      dsimp only [A0]
      field_simp
      ring
    have hw_ab : inner ℝ (a + b - (2 * A0 / d ^ 2) • n) (a - b) = 0 := by
      have hsum0 : inner ℝ (a + b) (a - b) = 0 := by
        rw [inner_add_left, inner_sub_right, inner_sub_right]
        have haa : inner ℝ a a = r ^ 2 := by rw [real_inner_self_eq_norm_sq, ha_norm]
        have hbb : inner ℝ b b = r ^ 2 := by rw [real_inner_self_eq_norm_sq, hb_norm]
        rw [haa, hbb, real_inner_comm b a]
        ring
      rw [inner_sub_left, hsum0, real_inner_smul_left, hnab, mul_zero, sub_zero]
    have h0 := Submission.Obl.T_mem_circumsphere_BEF.eq_zero_of_inner_eq_zero hV hli_na
      hw_n hw_ab
    exact sub_eq_zero.mp h0
  have hAa : inner ℝ (a - b) (a - b) = 4 * r ^ 2 - (r ^ 2 + d ^ 2 - R ^ 2) ^ 2 / d ^ 2 := by
    have haa : inner ℝ a a = r ^ 2 := by rw [real_inner_self_eq_norm_sq, ha_norm]
    have hbb : inner ℝ b b = r ^ 2 := by rw [real_inner_self_eq_norm_sq, hb_norm]
    have hsum2 : inner ℝ (a + b) (a + b) = (2 * A0 / d ^ 2) ^ 2 * d ^ 2 := by
      rw [hsum_ab, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rw [real_inner_add_add_self] at hsum2
    have hab_inner : inner ℝ a b = (2 * A0 / d ^ 2) ^ 2 * d ^ 2 / 2 - r ^ 2 := by
      linarith [hsum2, haa, hbb]
    have hAsq : inner ℝ (a - b) (a - b) = 2 * r ^ 2 - 2 * inner ℝ a b := by
      rw [real_inner_sub_sub_self, haa, hbb]
      ring
    rw [hAsq, hab_inner]
    dsimp only [A0]
    field_simp
    ring
  have hBv : inner ℝ (a - b) v
      = -((d + R + r) * (R + r) * (d ^ 2 - (R - r) ^ 2)) / (2 * d ^ 2) := by
    have h1 : a - b = a + a - (2 * A0 / d ^ 2) • n := by rw [← hsum_ab]; abel
    have h2 : inner ℝ (a - b) v = 2 * inner ℝ a v - (2 * A0 / d ^ 2) * inner ℝ n v := by
      conv_lhs => rw [h1]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
      ring
    rw [h2, ha_v, hnv]
    dsimp only [A0]
    field_simp
    ring
  -- ## The key algebraic identity
  have hDv : inner ℝ v v * (R + r - d) = r * R * (d + R + r) := by
    have hpp : inner ℝ p p * (R + r - d) = r * d * (d + R - r) := hp_p
    have hpa : inner ℝ p a = -(r * (d + R - r)) / 2 := hp_a
    have haa : inner ℝ a a = r ^ 2 := by rw [real_inner_self_eq_norm_sq, ha_norm]
    have hv_eq : inner ℝ v v = inner ℝ p p - 2 * inner ℝ p a + inner ℝ a a := by
      dsimp only [v]
      rw [real_inner_sub_sub_self]
    rw [hv_eq, haa]
    have h : (inner ℝ p p - 2 * inner ℝ p a + r ^ 2) * (R + r - d)
        = inner ℝ p p * (R + r - d) - 2 * inner ℝ p a * (R + r - d)
          + r ^ 2 * (R + r - d) := by ring
    rw [h, hpp, hpa]
    ring
  have hsR : s = (R + r - d) / R := by
    have hR0 : R ≠ 0 := ne_of_gt hR
    have h2 : r * (d + R + r) ≠ 0 :=
      (mul_pos hr (by linarith : 0 < d + R + r)).ne'
    have hprod : s * (inner ℝ v v * (R + r - d))
        = -2 * inner ℝ a v * (R + r - d) := by
      rw [show s * (inner ℝ v v * (R + r - d)) = (s * inner ℝ v v) * (R + r - d) by ring,
        hsD]
    have h3 : s * R = R + r - d := by
      have h4 : (s * R) * (r * (d + R + r)) = (R + r - d) * (r * (d + R + r)) := by
        calc (s * R) * (r * (d + R + r))
            = s * (inner ℝ v v * (R + r - d)) := by rw [hDv]; ring
          _ = -2 * inner ℝ a v * (R + r - d) := hprod
          _ = (R + r - d) * (r * (d + R + r)) := by rw [ha_v]; ring
      exact mul_right_cancel₀ h2 h4
    field_simp
    linarith
  have hkey : inner ℝ (a - b) (a - b) * (2 * inner ℝ a v - inner ℝ n v)
      = 2 * s * inner ℝ (a - b) v * (inner ℝ n v - inner ℝ a v) := by
    rw [hAa, hBv, ha_v, hnv, hsR]
    field_simp
    ring
  -- ## `q` lies on the perpendicular bisector of `MN`
  let w : V := q - (1 / 2 : ℝ) • n
  have hw_v : inner ℝ w v = inner ℝ n v / 2 - inner ℝ a v := by
    dsimp only [w]
    rw [inner_sub_left, real_inner_smul_left, hq_v]
    ring
  have hw_ab : inner ℝ w (a - b) = -s * (inner ℝ n v - inner ℝ a v) := by
    dsimp only [w]
    rw [inner_sub_left, real_inner_smul_left, hq_ab, hnab]
    ring
  have hAw_eq : inner ℝ (a - b) (a - b) * inner ℝ w v
      = inner ℝ (a - b) v * inner ℝ w (a - b) := by
    rw [hw_v, hw_ab]
    linear_combination (-1 / 2 : ℝ) * hkey
  have hli_av : LinearIndependent ℝ ![a - b, v] := by
    rw [LinearIndependent.pair_iff' hab_ne]
    intro c hc
    have h : inner ℝ n v = 0 := by
      have h' := congrArg (fun z => inner ℝ z n) hc
      simp only [real_inner_smul_left] at h'
      rw [← real_inner_comm (a - b) n, hnab, mul_zero] at h'
      rw [← real_inner_comm n v]
      exact h'.symm
    exact hnv_ne h
  have hwn : inner ℝ w n = 0 := by
    let Aa : ℝ := inner ℝ (a - b) (a - b)
    let Bb : ℝ := inner ℝ w (a - b)
    have hz : Aa • w - Bb • (a - b) = 0 := by
      apply Submission.Obl.T_mem_circumsphere_BEF.eq_zero_of_inner_eq_zero hV hli_av
      · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
        ring
      · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
        change inner ℝ (a - b) (a - b) * inner ℝ w v
          - inner ℝ w (a - b) * inner ℝ (a - b) v = 0
        rw [hAw_eq]; ring
    have h1 : inner ℝ (Aa • w - Bb • (a - b)) n = 0 := by
      rw [hz]; exact inner_zero_left n
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left] at h1
    have hnab' : inner ℝ (a - b) n = 0 := by rw [real_inner_comm]; exact hnab
    rw [hnab', mul_zero, sub_zero] at h1
    have hA_ne : Aa ≠ 0 := by
      intro h0
      exact hab_ne (inner_self_eq_zero.mp h0)
    exact (mul_eq_zero.mp h1).resolve_left hA_ne
  have hqn : inner ℝ q n = d ^ 2 / 2 := by
    have h1 : inner ℝ (q - (1 / 2 : ℝ) • n) n = 0 := hwn
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    linarith
  -- ## `QT = QB`
  have hab_q : inner ℝ q a + inner ℝ q b = A0 := by
    have h := hsum_ab
    have hq_sum : inner ℝ q (a + b) = inner ℝ q ((2 * A0 / d ^ 2) • n) := by rw [h]
    rw [inner_add_right, real_inner_smul_right, hqn] at hq_sum
    have hcoef : (2 * A0 / d ^ 2) * (d ^ 2 / 2) = A0 := by
      field_simp
    linarith [hq_sum, hcoef]
  have hnorm_sq : ‖q - (n - a)‖ ^ 2 = ‖q - b‖ ^ 2 := by
    conv_lhs => rw [norm_sub_sq_real]
    conv_rhs => rw [norm_sub_sq_real]
    have hna2 : ‖n - a‖ ^ 2 = d ^ 2 - 2 * A0 + r ^ 2 := by
      rw [norm_sub_sq_real, ← real_inner_comm n a, ha_n, ha_norm]
    have hb2 : ‖b‖ ^ 2 = r ^ 2 := by rw [hb_norm]
    rw [hna2, hb2, inner_sub_right]
    linarith [hqn, hab_q]
  have hnorm : ‖q - (n - a)‖ = ‖q - b‖ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hnorm_sq with h | h
    · exact h
    · have h1 : ‖q - (n - a)‖ = 0 := by
        have hx := norm_nonneg (q - (n - a))
        have hy := norm_nonneg (q - b)
        linarith
      have h2 : ‖q - b‖ = 0 := by
        have hx := norm_nonneg (q - (n - a))
        have hy := norm_nonneg (q - b)
        linarith
      rw [h1, h2]
  have hdist : dist ((N -ᵥ A) +ᵥ M) Q = dist B Q := by
    rw [dist_eq_norm_vsub V ((N -ᵥ A) +ᵥ M) Q, dist_eq_norm_vsub V B Q]
    have hTQ : ((N -ᵥ A) +ᵥ M) -ᵥ Q = (n - a) - q := by
      rw [show Q = q +ᵥ M by simp [q]]
      rw [show (N -ᵥ A) = n - a by
        dsimp only [n, a]
        rw [vsub_sub_vsub_cancel_right]]
      rw [vadd_vsub_vadd_cancel_right]
    have hBQ : B -ᵥ Q = b - q := by
      rw [show Q = q +ᵥ M by simp [q]]
      rw [show B = b +ᵥ M by simp [b]]
      rw [vadd_vsub_vadd_cancel_right]
    rw [hTQ, hBQ]
    rw [show (n - a) - q = -(q - (n - a)) by abel, norm_neg]
    rw [show b - q = -(q - b) by abel, norm_neg]
    exact hnorm
  -- ## Conclusion
  rw [EuclideanGeometry.mem_sphere]
  simp only [Affine.Simplex.circumsphere_center, Affine.Simplex.circumsphere_radius]
  change dist ((N -ᵥ A) +ᵥ M) Q = (⟨![B, E, F], hBEF⟩ : Affine.Triangle ℝ Pt).circumradius
  rw [← hQB]
  exact hdist
