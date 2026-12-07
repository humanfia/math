import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.Jet

/-!
# The Ricci–DeTurck operator on 2-jets: quasilinear structure and smoothness

* `rdfJ_affine`: for a symmetric `H0` and a 2-jet `H2` symmetric in the derivative indices and in
  the metric indices, the Ricci–DeTurck operator is affine in `H2`, with principal part the
  Laplacian:
  `rdfJ H0 H1 H2 B0 B1 B2 j k = Σ_{r,s} (H0⁻¹)_{rs} H2_{rsjk} + rdfJ H0 H1 0 B0 B1 B2 j k`.
  This is the index form of `DeTurck.second_order_cancellation` (`-2 Ric + L_W` has principal
  part the Laplacian), proved here directly by symmetrisation (`principal_part_eq`); the
  contraction `Σ_r H0 r k (H0⁻¹) r l = δ_kl` is used when `det H0 ≠ 0`, and for singular `H0` both
  sides have `inv H0 = 0`.
* Smoothness: `inv_contDiffOn`, `deT_inv_contDiffOn`, `rdfJ_contDiffOn` (and all the intermediate
  jet formulas): along jets depending `C^n` on a parameter `x ∈ s`, the formulas are `C^n` on `s`
  as soon as `det H0 ≠ 0` and `det B0 ≠ 0` on `s`; `rdfJ_low_contDiffOn`: the lower-order part
  `(H0, H1, B0, B1, B2) ↦ rdfJ H0 H1 0 B0 B1 B2 j k` is smooth on the open set `lowJetDomain d`.
-/

open scoped BigOperators ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF

variable {d : ℕ}

/-! ### The inverse matrix -/

lemma inv_symm {H0 : Fin d → Fin d → ℝ} (hH0 : ∀ i j, H0 i j = H0 j i) (i j : Fin d) :
    inv H0 i j = inv H0 j i := by
  have hT : (Matrix.of H0).transpose = Matrix.of H0 := by
    ext a c
    simp [hH0]
  have h := congrFun (congrFun (Matrix.transpose_nonsing_inv (Matrix.of H0)) j) i
  rw [hT] at h
  simpa [inv] using h

lemma sum_mul_inv {H0 : Fin d → Fin d → ℝ} (hdet : (Matrix.of H0).det ≠ 0) (i k : Fin d) :
    ∑ j, H0 i j * inv H0 j k = if i = k then 1 else 0 := by
  have h := congrFun (congrFun
    (Matrix.mul_nonsing_inv (Matrix.of H0) (isUnit_iff_ne_zero.2 hdet)) i) k
  simpa [Matrix.mul_apply, Matrix.one_apply, inv] using h

lemma inv_eq_zero {H0 : Fin d → Fin d → ℝ} (hdet : (Matrix.of H0).det = 0) : inv H0 = 0 := by
  funext i j
  have h : ¬IsUnit (Matrix.of H0).det := by simp [hdet]
  simp [inv, Matrix.nonsing_inv_apply_not_isUnit _ h]

/-! ### Splitting off the second derivatives -/

lemma dchrK_zero (r i j l : Fin d) :
    dchrK (0 : Fin d → Fin d → Fin d → Fin d → ℝ) r i j l = 0 := by
  simp [dchrK]

lemma ricJ_eq_add (P : Fin d → Fin d → ℝ) (H1 : Fin d → Fin d → Fin d → ℝ)
    (H2 : Fin d → Fin d → Fin d → Fin d → ℝ) (j k : Fin d) :
    ricJ P H1 H2 j k = ricJ P H1 0 j k +
      ∑ i, ∑ l, P i l * (dchrK H2 i j k l - dchrK H2 j i k l) := by
  simp only [ricJ, riemJ]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [dchrK_zero]
  ring

lemma ddeT_eq_add (P : Fin d → Fin d → ℝ) (H1 : Fin d → Fin d → Fin d → ℝ)
    (H2 : Fin d → Fin d → Fin d → Fin d → ℝ) (Pb : Fin d → Fin d → ℝ)
    (B1 : Fin d → Fin d → Fin d → ℝ) (B2 : Fin d → Fin d → Fin d → Fin d → ℝ) (r k : Fin d) :
    ddeT P H1 H2 Pb B1 B2 r k = ddeT P H1 0 Pb B1 B2 r k +
      ∑ l, P k l * ∑ i, ∑ j, P i j * dchrK H2 r i j l := by
  have h1 : ddeT P H1 H2 Pb B1 B2 r k = ddeT P H1 0 Pb B1 B2 r k +
      ∑ i, ∑ j, P i j * ∑ l, P k l * dchrK H2 r i j l := by
    simp only [ddeT, dchr2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dchrK_zero, mul_zero, add_zero, Finset.sum_add_distrib]
    ring
  rw [h1]
  congr 1
  calc ∑ i, ∑ j, P i j * ∑ l, P k l * dchrK H2 r i j l
      = ∑ i, ∑ j, ∑ l, P i j * (P k l * dchrK H2 r i j l) := by
        simp only [Finset.mul_sum]
    _ = ∑ i, ∑ l, ∑ j, P i j * (P k l * dchrK H2 r i j l) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, P i j * (P k l * dchrK H2 r i j l) := Finset.sum_comm
    _ = ∑ l, P k l * ∑ i, ∑ j, P i j * dchrK H2 r i j l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

lemma lieJ_add_dW (H0 : Fin d → Fin d → ℝ) (H1 : Fin d → Fin d → Fin d → ℝ) (W : Fin d → ℝ)
    (dW dW' : Fin d → Fin d → ℝ) (j k : Fin d) :
    lieJ H0 H1 W (dW + dW') j k = lieJ H0 H1 W dW j k +
      (∑ r, H0 r k * dW' j r + ∑ r, H0 j r * dW' k r) := by
  simp only [lieJ, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Contraction of `H0` against its inverse. -/
lemma sum_contract {H0 : Fin d → Fin d → ℝ} (hdet : (Matrix.of H0).det ≠ 0) (F : Fin d → ℝ)
    (k : Fin d) : ∑ r, H0 k r * ∑ l, inv H0 r l * F l = F k := by
  calc ∑ r, H0 k r * ∑ l, inv H0 r l * F l
      = ∑ r, ∑ l, H0 k r * (inv H0 r l * F l) :=
        Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    _ = ∑ l, ∑ r, H0 k r * (inv H0 r l * F l) := Finset.sum_comm
    _ = ∑ l, (∑ r, H0 k r * inv H0 r l) * F l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
    _ = F k := by
        simp only [sum_mul_inv hdet, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]

/-- A symmetric weight sees only the symmetrisation of a two-index function. -/
lemma sum_symm_eq {P : Fin d → Fin d → ℝ} (hP : ∀ p q, P p q = P q p)
    (F G : Fin d → Fin d → ℝ) (h : ∀ p q, F p q + F q p = G p q + G q p) :
    ∑ p, ∑ q, P p q * F p q = ∑ p, ∑ q, P p q * G p q := by
  have hsw : ∀ K : Fin d → Fin d → ℝ, ∑ p, ∑ q, P p q * K p q = ∑ p, ∑ q, P p q * K q p := by
    intro K
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hP]
  have e : ∀ K : Fin d → Fin d → ℝ, 2 * ∑ p, ∑ q, P p q * K p q =
      ∑ p, ∑ q, P p q * (K p q + K q p) := by
    intro K
    have h1 := hsw K
    calc 2 * ∑ p, ∑ q, P p q * K p q
        = ∑ p, ∑ q, P p q * K p q + ∑ p, ∑ q, P p q * K q p := by rw [← h1]; ring
      _ = ∑ p, ∑ q, P p q * (K p q + K q p) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
  have h2 : 2 * ∑ p, ∑ q, P p q * F p q = 2 * ∑ p, ∑ q, P p q * G p q := by
    rw [e F, e G]
    simp only [h]
  linarith

/-- The second-order part of `-2 Ric + L_W H`, where `W` is the DeTurck field: it is the
Laplacian `Σ_{pq} P^{pq} ∂_p ∂_q H_jk` (`P` symmetric, `H2` symmetric in both index pairs). -/
lemma principal_part_eq {P : Fin d → Fin d → ℝ} (hP : ∀ p q, P p q = P q p)
    (H2 : Fin d → Fin d → Fin d → Fin d → ℝ)
    (hH2 : ∀ a b i j, H2 a b i j = H2 b a i j) (hH2' : ∀ a b i j, H2 a b i j = H2 a b j i)
    (j k : Fin d) :
    -2 * (∑ i, ∑ l, P i l * (dchrK H2 i j k l - dchrK H2 j i k l)) +
      ((∑ p, ∑ q, P p q * dchrK H2 j p q k) + ∑ p, ∑ q, P p q * dchrK H2 k p q j) =
    ∑ p, ∑ q, P p q * H2 p q j k := by
  have hcomb : -2 * (∑ i, ∑ l, P i l * (dchrK H2 i j k l - dchrK H2 j i k l)) +
      ((∑ p, ∑ q, P p q * dchrK H2 j p q k) + ∑ p, ∑ q, P p q * dchrK H2 k p q j) =
      ∑ p, ∑ q, P p q * (-2 * (dchrK H2 p j k q - dchrK H2 j p k q) +
        dchrK H2 j p q k + dchrK H2 k p q j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hcomb]
  apply sum_symm_eq hP
  intro p q
  simp only [dchrK]
  have e1 := hH2 q p j k
  have e2 := hH2 k j p q
  have e3 := hH2' j k q p
  have e4 := hH2 k j q p
  have e5 := hH2 j p k q
  have e6 := hH2 j p q k
  have e7 := hH2' p j q k
  have e8 := hH2 k p q j
  have e9 := hH2' p k q j
  have e10 := hH2 q j k p
  have e11 := hH2' j q k p
  have e12 := hH2 q k j p
  have e13 := hH2' k q j p
  linarith

/-- **The Ricci–DeTurck operator is affine in the second derivatives**, with principal part the
Laplacian `Σ_{rs} H^{rs} ∂_r ∂_s H_jk` (for a symmetric `H0` and a 2-jet `H2` symmetric in
the derivative indices and in the metric indices). No invertibility is needed: for singular `H0`
both sides have `inv H0 = 0`. -/
theorem rdfJ_affine (H0 : Fin d → Fin d → ℝ) (hH0 : ∀ i j, H0 i j = H0 j i)
    (H1 : Fin d → Fin d → Fin d → ℝ) (H2 : Fin d → Fin d → Fin d → Fin d → ℝ)
    (hH2 : ∀ a b i j, H2 a b i j = H2 b a i j) (hH2' : ∀ a b i j, H2 a b i j = H2 a b j i)
    (B0 : Fin d → Fin d → ℝ) (B1 : Fin d → Fin d → Fin d → ℝ)
    (B2 : Fin d → Fin d → Fin d → Fin d → ℝ) (j k : Fin d) :
    rdfJ H0 H1 H2 B0 B1 B2 j k =
      (∑ r, ∑ s, inv H0 r s * H2 r s j k) + rdfJ H0 H1 0 B0 B1 B2 j k := by
  set P := inv H0 with hPdef
  set Q : Fin d → Fin d → ℝ := fun r l => ∑ i, ∑ j, P i j * dchrK H2 r i j l with hQ
  have hdd : ddeT P H1 H2 (inv B0) B1 B2 =
      ddeT P H1 0 (inv B0) B1 B2 + fun r k => ∑ l, P k l * Q r l := by
    funext r k
    rw [Pi.add_apply, Pi.add_apply, ddeT_eq_add]
  have hsplit : rdfJ H0 H1 H2 B0 B1 B2 j k = rdfJ H0 H1 0 B0 B1 B2 j k +
      (-2 * (∑ i, ∑ l, P i l * (dchrK H2 i j k l - dchrK H2 j i k l)) +
        (∑ r, H0 r k * ∑ l, P r l * Q j l + ∑ r, H0 j r * ∑ l, P r l * Q k l)) := by
    simp only [rdfJ]
    rw [← hPdef, hdd, lieJ_add_dW, ricJ_eq_add P H1 H2 j k]
    ring
  rw [hsplit]
  suffices key : -2 * (∑ i, ∑ l, P i l * (dchrK H2 i j k l - dchrK H2 j i k l)) +
      (∑ r, H0 r k * ∑ l, P r l * Q j l + ∑ r, H0 j r * ∑ l, P r l * Q k l) =
      ∑ r, ∑ s, P r s * H2 r s j k by linarith
  by_cases hdet : (Matrix.of H0).det = 0
  · have hP0 : P = 0 := inv_eq_zero hdet
    simp [hQ, hP0]
  · have h1 : ∑ r, H0 r k * ∑ l, P r l * Q j l = Q j k := by
      rw [← sum_contract hdet (Q j) k]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hH0 r k]
    have h2 : ∑ r, H0 j r * ∑ l, P r l * Q k l = Q k j := sum_contract hdet (Q k) j
    rw [h1, h2]
    exact principal_part_eq (inv_symm hH0) H2 hH2 hH2' j k

/-! ### Smoothness of the jet formulas -/

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} {n : WithTop ℕ∞}

lemma contDiffOn_det_of {A : X → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ a c, ContDiffOn ℝ n (fun x => A x a c) s) :
    ContDiffOn ℝ n (fun x => (A x).det) s := by
  simp only [Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ => ?_
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hA (σ i) i)

/-- The inverse matrix is smooth where the determinant does not vanish. -/
lemma inv_contDiffOn {H0 : X → Fin d → Fin d → ℝ}
    (hH0 : ∀ a c, ContDiffOn ℝ n (fun x => H0 x a c) s)
    (hdet : ∀ x ∈ s, (Matrix.of (H0 x)).det ≠ 0) (i j : Fin d) :
    ContDiffOn ℝ n (fun x => inv (H0 x) i j) s := by
  have h1 : ContDiffOn ℝ n (fun x => (Matrix.of (H0 x)).det) s :=
    contDiffOn_det_of (fun a c => by simpa using hH0 a c)
  have h2 : ContDiffOn ℝ n (fun x => (Matrix.of (H0 x)).adjugate i j) s := by
    simp only [Matrix.adjugate_apply]
    refine contDiffOn_det_of (fun a c => ?_)
    by_cases h : a = j
    · simp only [h, Matrix.updateRow_apply, ite_true]
      exact contDiffOn_const
    · simpa [h, Matrix.updateRow_apply] using hH0 a c
  have h3 : (fun x => inv (H0 x) i j) = fun x => ((Matrix.of (H0 x)).det)⁻¹ *
      (Matrix.of (H0 x)).adjugate i j := by
    funext x
    simp [inv, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h3]
  exact (h1.inv hdet).mul h2

variable {H0 P Pb : X → Fin d → Fin d → ℝ} {H1 B1 : X → Fin d → Fin d → Fin d → ℝ}
  {H2 B2 : X → Fin d → Fin d → Fin d → Fin d → ℝ} {W : X → Fin d → ℝ}
  {dW : X → Fin d → Fin d → ℝ}

lemma chrK_contDiffOn (hH1 : ∀ a b c, ContDiffOn ℝ n (fun x => H1 x a b c) s) (i j l : Fin d) :
    ContDiffOn ℝ n (fun x => chrK (H1 x) i j l) s := by
  unfold chrK
  fun_prop

lemma dchrK_contDiffOn (hH2 : ∀ a b c e, ContDiffOn ℝ n (fun x => H2 x a b c e) s)
    (r i j l : Fin d) : ContDiffOn ℝ n (fun x => dchrK (H2 x) r i j l) s := by
  unfold dchrK
  fun_prop

lemma chr2_contDiffOn (hP : ∀ a b, ContDiffOn ℝ n (fun x => P x a b) s)
    (hH1 : ∀ a b c, ContDiffOn ℝ n (fun x => H1 x a b c) s) (k i j : Fin d) :
    ContDiffOn ℝ n (fun x => chr2 (P x) (H1 x) k i j) s := by
  have hK := chrK_contDiffOn hH1
  unfold chr2
  fun_prop

lemma riemJ_contDiffOn (hP : ∀ a b, ContDiffOn ℝ n (fun x => P x a b) s)
    (hH1 : ∀ a b c, ContDiffOn ℝ n (fun x => H1 x a b c) s)
    (hH2 : ∀ a b c e, ContDiffOn ℝ n (fun x => H2 x a b c e) s) (i j k l : Fin d) :
    ContDiffOn ℝ n (fun x => riemJ (P x) (H1 x) (H2 x) i j k l) s := by
  have hK := chrK_contDiffOn hH1
  have hdK := dchrK_contDiffOn hH2
  unfold riemJ
  fun_prop

lemma ricJ_contDiffOn (hP : ∀ a b, ContDiffOn ℝ n (fun x => P x a b) s)
    (hH1 : ∀ a b c, ContDiffOn ℝ n (fun x => H1 x a b c) s)
    (hH2 : ∀ a b c e, ContDiffOn ℝ n (fun x => H2 x a b c e) s) (j k : Fin d) :
    ContDiffOn ℝ n (fun x => ricJ (P x) (H1 x) (H2 x) j k) s := by
  have hR := riemJ_contDiffOn hP hH1 hH2
  unfold ricJ
  fun_prop

lemma dinv_contDiffOn (hP : ∀ a b, ContDiffOn ℝ n (fun x => P x a b) s)
    (hH1 : ∀ a b c, ContDiffOn ℝ n (fun x => H1 x a b c) s) (r i j : Fin d) :
    ContDiffOn ℝ n (fun x => dinv (P x) (H1 x) r i j) s := by
  unfold dinv
  fun_prop

lemma dchr2_contDiffOn (hP : ∀ a b, ContDiffOn ℝ n (fun x => P x a b) s)
    (hH1 : ∀ a b c, ContDiffOn ℝ n (fun x => H1 x a b c) s)
    (hH2 : ∀ a b c e, ContDiffOn ℝ n (fun x => H2 x a b c e) s) (r k i j : Fin d) :
    ContDiffOn ℝ n (fun x => dchr2 (P x) (H1 x) (H2 x) r k i j) s := by
  have hK := chrK_contDiffOn hH1
  have hdK := dchrK_contDiffOn hH2
  have hdP := dinv_contDiffOn hP hH1
  unfold dchr2
  fun_prop

set_option maxHeartbeats 20000000 in
lemma deT_contDiffOn (hP : ∀ a b, ContDiffOn ℝ n (fun x => P x a b) s)
    (hH1 : ∀ a b c, ContDiffOn ℝ n (fun x => H1 x a b c) s)
    (hPb : ∀ a b, ContDiffOn ℝ n (fun x => Pb x a b) s)
    (hB1 : ∀ a b c, ContDiffOn ℝ n (fun x => B1 x a b c) s) (k : Fin d) :
    ContDiffOn ℝ n (fun x => deT (P x) (H1 x) (Pb x) (B1 x) k) s := by
  have hC := chr2_contDiffOn hP hH1
  have hCb := chr2_contDiffOn hPb hB1
  unfold deT
  fun_prop

lemma ddeT_contDiffOn (hP : ∀ a b, ContDiffOn ℝ n (fun x => P x a b) s)
    (hH1 : ∀ a b c, ContDiffOn ℝ n (fun x => H1 x a b c) s)
    (hH2 : ∀ a b c e, ContDiffOn ℝ n (fun x => H2 x a b c e) s)
    (hPb : ∀ a b, ContDiffOn ℝ n (fun x => Pb x a b) s)
    (hB1 : ∀ a b c, ContDiffOn ℝ n (fun x => B1 x a b c) s)
    (hB2 : ∀ a b c e, ContDiffOn ℝ n (fun x => B2 x a b c e) s) (r k : Fin d) :
    ContDiffOn ℝ n (fun x => ddeT (P x) (H1 x) (H2 x) (Pb x) (B1 x) (B2 x) r k) s := by
  have hC := chr2_contDiffOn hP hH1
  have hCb := chr2_contDiffOn hPb hB1
  have hdC := dchr2_contDiffOn hP hH1 hH2
  have hdCb := dchr2_contDiffOn hPb hB1 hB2
  have hdP := dinv_contDiffOn hP hH1
  unfold ddeT
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  exact ((hdP r i j).mul ((hC k i j).sub (hCb k i j))).add
    ((hP i j).mul ((hdC r k i j).sub (hdCb r k i j)))

lemma lieJ_contDiffOn (hH0 : ∀ a b, ContDiffOn ℝ n (fun x => H0 x a b) s)
    (hH1 : ∀ a b c, ContDiffOn ℝ n (fun x => H1 x a b c) s)
    (hW : ∀ r, ContDiffOn ℝ n (fun x => W x r) s)
    (hdW : ∀ a r, ContDiffOn ℝ n (fun x => dW x a r) s) (j k : Fin d) :
    ContDiffOn ℝ n (fun x => lieJ (H0 x) (H1 x) (W x) (dW x) j k) s := by
  unfold lieJ
  fun_prop

/-- The DeTurck vector field is smooth in the jets, where both metrics are nondegenerate. -/
lemma deT_inv_contDiffOn {B0 : X → Fin d → Fin d → ℝ}
    (hH0 : ∀ a b, ContDiffOn ℝ n (fun x => H0 x a b) s)
    (hH1 : ∀ a b c, ContDiffOn ℝ n (fun x => H1 x a b c) s)
    (hB0 : ∀ a b, ContDiffOn ℝ n (fun x => B0 x a b) s)
    (hB1 : ∀ a b c, ContDiffOn ℝ n (fun x => B1 x a b c) s)
    (hdetH : ∀ x ∈ s, (Matrix.of (H0 x)).det ≠ 0) (hdetB : ∀ x ∈ s, (Matrix.of (B0 x)).det ≠ 0)
    (k : Fin d) :
    ContDiffOn ℝ n (fun x => deT (inv (H0 x)) (H1 x) (inv (B0 x)) (B1 x) k) s :=
  deT_contDiffOn (P := fun x => inv (H0 x)) (Pb := fun x => inv (B0 x))
    (inv_contDiffOn hH0 hdetH) hH1 (inv_contDiffOn hB0 hdetB) hB1 k

/-- **Smoothness of the Ricci–DeTurck operator in the jets**, on the set where both metrics are
nondegenerate. -/
theorem rdfJ_contDiffOn {B0 : X → Fin d → Fin d → ℝ}
    (hH0 : ∀ a b, ContDiffOn ℝ n (fun x => H0 x a b) s)
    (hH1 : ∀ a b c, ContDiffOn ℝ n (fun x => H1 x a b c) s)
    (hH2 : ∀ a b c e, ContDiffOn ℝ n (fun x => H2 x a b c e) s)
    (hB0 : ∀ a b, ContDiffOn ℝ n (fun x => B0 x a b) s)
    (hB1 : ∀ a b c, ContDiffOn ℝ n (fun x => B1 x a b c) s)
    (hB2 : ∀ a b c e, ContDiffOn ℝ n (fun x => B2 x a b c e) s)
    (hdetH : ∀ x ∈ s, (Matrix.of (H0 x)).det ≠ 0) (hdetB : ∀ x ∈ s, (Matrix.of (B0 x)).det ≠ 0)
    (j k : Fin d) :
    ContDiffOn ℝ n (fun x => rdfJ (H0 x) (H1 x) (H2 x) (B0 x) (B1 x) (B2 x) j k) s := by
  have hP := inv_contDiffOn hH0 hdetH
  have hPb := inv_contDiffOn hB0 hdetB
  have hR := ricJ_contDiffOn (P := fun x => inv (H0 x)) hP hH1 hH2 j k
  have hW := deT_contDiffOn (P := fun x => inv (H0 x)) (Pb := fun x => inv (B0 x)) hP hH1 hPb hB1
  have hdW := ddeT_contDiffOn (P := fun x => inv (H0 x)) (Pb := fun x => inv (B0 x))
    hP hH1 hH2 hPb hB1 hB2
  have hL := lieJ_contDiffOn (W := fun x => deT (inv (H0 x)) (H1 x) (inv (B0 x)) (B1 x))
    (dW := fun x => ddeT (inv (H0 x)) (H1 x) (H2 x) (inv (B0 x)) (B1 x) (B2 x)) hH0 hH1 hW hdW j k
  unfold rdfJ
  exact (contDiffOn_const.mul hR).add hL

/-- The lower-order part `rdfJ H0 H1 0 B0 B1 B2` along smooth jets. -/
theorem rdfJ_zero_contDiffOn {B0 : X → Fin d → Fin d → ℝ}
    (hH0 : ∀ a b, ContDiffOn ℝ n (fun x => H0 x a b) s)
    (hH1 : ∀ a b c, ContDiffOn ℝ n (fun x => H1 x a b c) s)
    (hB0 : ∀ a b, ContDiffOn ℝ n (fun x => B0 x a b) s)
    (hB1 : ∀ a b c, ContDiffOn ℝ n (fun x => B1 x a b c) s)
    (hB2 : ∀ a b c e, ContDiffOn ℝ n (fun x => B2 x a b c e) s)
    (hdetH : ∀ x ∈ s, (Matrix.of (H0 x)).det ≠ 0) (hdetB : ∀ x ∈ s, (Matrix.of (B0 x)).det ≠ 0)
    (j k : Fin d) :
    ContDiffOn ℝ n (fun x => rdfJ (H0 x) (H1 x) 0 (B0 x) (B1 x) (B2 x) j k) s :=
  rdfJ_contDiffOn (H2 := fun _ => 0) hH0 hH1 (fun _ _ _ _ => contDiffOn_const) hB0 hB1 hB2
    hdetH hdetB j k

end Smooth

/-! ### The lower-order part on the jet space -/

/-- The set of jets `(H0, H1, B0, B1, B2)` with `H0` and `B0` nondegenerate; it is open. -/
def lowJetDomain (d : ℕ) : Set ((Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) ×
    (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → Fin d → ℝ)) :=
  {p | (Matrix.of p.1).det ≠ 0 ∧ (Matrix.of p.2.2.1).det ≠ 0}

lemma isOpen_lowJetDomain : IsOpen (lowJetDomain d) := by
  have h1 : Continuous (fun p : (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) ×
      (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → Fin d → ℝ) =>
        (Matrix.of p.1).det) :=
    (contDiffOn_univ.mp (contDiffOn_det_of (n := 0) (s := Set.univ)
      (fun a c => by simp only [Matrix.of_apply]; fun_prop))).continuous
  have h2 : Continuous (fun p : (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) ×
      (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → Fin d → ℝ) =>
        (Matrix.of p.2.2.1).det) :=
    (contDiffOn_univ.mp (contDiffOn_det_of (n := 0) (s := Set.univ)
      (fun a c => by simp only [Matrix.of_apply]; fun_prop))).continuous
  exact (isOpen_ne_fun h1 continuous_const).inter (isOpen_ne_fun h2 continuous_const)

/-- The lower-order part `(H0, H1, B0, B1, B2) ↦ rdfJ H0 H1 0 B0 B1 B2 j k` is smooth on the open
set `lowJetDomain d`. -/
theorem rdfJ_low_contDiffOn (j k : Fin d) :
    ContDiffOn ℝ ∞ (fun p : (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) ×
      (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → Fin d → ℝ) =>
        rdfJ p.1 p.2.1 0 p.2.2.1 p.2.2.2.1 p.2.2.2.2 j k) (lowJetDomain d) := by
  have h0 : ∀ a b, ContDiffOn ℝ ∞ (fun p : (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) ×
      (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → Fin d → ℝ) =>
        p.1 a b) (lowJetDomain d) := fun a b => by fun_prop
  have h1 : ∀ a b c, ContDiffOn ℝ ∞ (fun p : (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) ×
      (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → Fin d → ℝ) =>
        p.2.1 a b c) (lowJetDomain d) := fun a b c => by fun_prop
  have h2 : ∀ a b, ContDiffOn ℝ ∞ (fun p : (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) ×
      (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → Fin d → ℝ) =>
        p.2.2.1 a b) (lowJetDomain d) := fun a b => by fun_prop
  have h3 : ∀ a b c, ContDiffOn ℝ ∞ (fun p : (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) ×
      (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → Fin d → ℝ) =>
        p.2.2.2.1 a b c) (lowJetDomain d) := fun a b c => by fun_prop
  have h4 : ∀ a b c e, ContDiffOn ℝ ∞ (fun p : (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) ×
      (Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → ℝ) × (Fin d → Fin d → Fin d → Fin d → ℝ) =>
        p.2.2.2.2 a b c e) (lowJetDomain d) := fun a b c e => by fun_prop
  exact rdfJ_zero_contDiffOn h0 h1 h2 h3 h4 (fun _ hp => hp.1) (fun _ hp => hp.2) j k

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF
