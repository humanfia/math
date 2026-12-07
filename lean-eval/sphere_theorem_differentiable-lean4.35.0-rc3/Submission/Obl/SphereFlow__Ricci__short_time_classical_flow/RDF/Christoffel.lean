import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.Quasi

/-!
# Christoffel symbols: transformation law and derivatives (index form)

Pure algebra and one-variable calculus for the jet formulas of `RDF/Jet.lean`.

* `pull0 a G = aᵀ G a` and `pull1 a s G G1` are the 0- and 1-jets (in a basis `b`) of the
  pulled-back metric `z ↦ G(Φ z)(DΦ(z) ·, DΦ(z) ·)` at a point, where `a` is the matrix of `DΦ`
  and `s m c i` the components of `D²Φ(b_c, b_i)` (chain and product rule).
* `chrK_pull1`: `K(Φ^*G)(u,v,w) = K(G)(au,av,aw) + G(s(u,v), aw)`;
  `chr2_pull`: the transformation law `a Γ(Φ^*G)(u,v) = Γ(G)(au,av) + s(u,v)` of the
  Christoffel symbols of the second kind;
  `deT_pull`: hence the DeTurck vector `W = tr_G (Γ(G) − Γ(B))` transforms as a vector,
  `a W(Φ^*G, Φ^*B) = W(G, B)` (the `D²Φ` terms cancel in the difference and the trace is
  basis independent: `a (aᵀ G a)⁻¹ aᵀ = G⁻¹`, `sum_mul_pull0_inv`).
* `hasDerivAt_inv_entry`: `(H⁻¹)' = −H⁻¹ H' H⁻¹` along a curve; `hasDerivAt_deT`,
  `hasDerivAt_deT_ddeT`: the derivative of `deT` along a curve of 2-jets is `ddeT`.
-/

open scoped BigOperators Matrix ContDiff Topology
open Filter

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF

variable {d : ℕ}

private lemma sum_comm3 (f : Fin d → Fin d → Fin d → ℝ) :
    ∑ q, ∑ r, ∑ p, f p q r = ∑ p, ∑ q, ∑ r, f p q r :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

private lemma sum_comm3' (f : Fin d → Fin d → Fin d → ℝ) :
    ∑ k, ∑ i, ∑ j, f k i j = ∑ i, ∑ j, ∑ k, f k i j :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

private lemma sum_comm22 (f : Fin d → Fin d → Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, ∑ p, ∑ q, f i j p q = ∑ p, ∑ q, ∑ i, ∑ j, f i j p q :=
  (Finset.sum_congr rfl fun i _ => sum_comm3' (f i)).trans
    (sum_comm3' fun i p q => ∑ j, f i j p q)

/-- `(aᵀ G a)_ij`: the bilinear form with matrix `G` pulled back by the matrix `a`. -/
def pull0 (a G : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => ∑ p, ∑ q, a p i * a q j * G p q

/-- The first derivatives `∂_c` of `z ↦ G(Φ z)(DΦ(z) b_i, DΦ(z) b_j)`, where `a` is the matrix of
`DΦ(z)`, `s p c i` are the components of `D²Φ(z)(b_c, b_i)` and `G1 r p q = ∂_r G_pq (Φ z)`. -/
def pull1 (a : Fin d → Fin d → ℝ) (s : Fin d → Fin d → Fin d → ℝ) (G : Fin d → Fin d → ℝ)
    (G1 : Fin d → Fin d → Fin d → ℝ) : Fin d → Fin d → Fin d → ℝ :=
  fun c i j => ∑ p, ∑ q, ((s p c i * a q j + a p i * s q c j) * G p q +
    a p i * a q j * ∑ r, a r c * G1 r p q)

lemma of_pull0 (a G : Fin d → Fin d → ℝ) :
    Matrix.of (pull0 a G) = (Matrix.of a)ᵀ * Matrix.of G * Matrix.of a := by
  ext i j
  simp only [pull0, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

lemma inv_mul_sum {H0 : Fin d → Fin d → ℝ} (hdet : (Matrix.of H0).det ≠ 0) (i k : Fin d) :
    ∑ j, inv H0 i j * H0 j k = if i = k then 1 else 0 := by
  have h := congrFun (congrFun
    (Matrix.nonsing_inv_mul (Matrix.of H0) (isUnit_iff_ne_zero.2 hdet)) i) k
  simpa [Matrix.mul_apply, Matrix.one_apply, inv] using h

/-- `a (aᵀ G a)⁻¹ aᵀ = G⁻¹`. -/
lemma sum_mul_pull0_inv (a G : Fin d → Fin d → ℝ) (ha : (Matrix.of a).det ≠ 0) (p q : Fin d) :
    ∑ i, ∑ j, a p i * inv (pull0 a G) i j * a q j = inv G p q := by
  have hA : IsUnit (Matrix.of a).det := isUnit_iff_ne_zero.2 ha
  have hAt : IsUnit (Matrix.of a)ᵀ.det := by rwa [Matrix.det_transpose]
  have key : Matrix.of a * (Matrix.of (pull0 a G))⁻¹ * (Matrix.of a)ᵀ = (Matrix.of G)⁻¹ := by
    rw [of_pull0, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hA, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hAt, Matrix.mul_one]
  have e := congrFun (congrFun key p) q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul] at e
  simp only [inv]
  rw [← e, Finset.sum_comm]

/-- Christoffel symbols of the first kind of the pulled-back 1-jet. -/
lemma chrK_pull1 (a : Fin d → Fin d → ℝ) (s : Fin d → Fin d → Fin d → ℝ)
    (G : Fin d → Fin d → ℝ) (G1 : Fin d → Fin d → Fin d → ℝ)
    (hs : ∀ m i j, s m i j = s m j i) (hG : ∀ i j, G i j = G j i) (i j l : Fin d) :
    chrK (pull1 a s G G1) i j l =
      ∑ p, ∑ q, a p i * a q j * ∑ r, a r l * chrK G1 p q r +
        ∑ p, ∑ q, s p i j * a q l * G p q := by
  set X1 : Fin d → Fin d → Fin d → ℝ := fun c i j => ∑ p, ∑ q, s p c i * a q j * G p q
    with hX1
  set X2 : Fin d → Fin d → Fin d → ℝ := fun c i j => ∑ p, ∑ q, a p i * s q c j * G p q
    with hX2
  set Y : Fin d → Fin d → Fin d → ℝ := fun c i j => ∑ p, ∑ q, a p i * a q j *
    ∑ r, a r c * G1 r p q with hY
  have hsplit : ∀ c i j, pull1 a s G G1 c i j = X1 c i j + X2 c i j + Y c i j := by
    intro c i j
    simp only [pull1, hX1, hX2, hY, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  -- the second-derivative terms
  have e1 : X1 j i l = X1 i j l := by
    simp only [hX1]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hs p j i]
  have e2 : X2 l i j = X2 j i l := by
    simp only [hX2]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hs q l j]
  have e3 : X1 l i j = X2 i j l := by
    simp only [hX1, hX2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hs q l i, hG q p]
    ring
  -- the first-derivative terms
  have f1 : Y i j l = ∑ p, ∑ q, ∑ r, a p i * a q j * a r l * G1 p q r := by
    rw [← sum_comm3]
    simp only [hY, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun p _ => ?_
    ring
  have f2 : Y j i l = ∑ p, ∑ q, ∑ r, a p i * a q j * a r l * G1 q p r := by
    simp only [hY, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  have f3 : Y l i j = ∑ p, ∑ q, ∑ r, a p i * a q j * a r l * G1 r p q := by
    simp only [hY, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => ?_
    ring
  have hT : ∑ p, ∑ q, a p i * a q j * ∑ r, a r l * chrK G1 p q r =
      (1 / 2 : ℝ) * ((∑ p, ∑ q, ∑ r, a p i * a q j * a r l * G1 p q r) +
        (∑ p, ∑ q, ∑ r, a p i * a q j * a r l * G1 q p r) -
        ∑ p, ∑ q, ∑ r, a p i * a q j * a r l * G1 r p q) := by
    simp only [chrK, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => ?_
    ring
  have hS : ∑ p, ∑ q, s p i j * a q l * G p q = X1 i j l := rfl
  rw [hT, hS]
  simp only [chrK, hsplit]
  rw [e1, e3, ← e2, f1, f2, f3]
  ring

/-- Contraction of the inverse with the matrix (left inverse, symmetric version). -/
lemma sum_inv_mul_symm {G : Fin d → Fin d → ℝ} (hG : ∀ i j, G i j = G j i)
    (hdet : (Matrix.of G).det ≠ 0) (m p : Fin d) :
    ∑ q, inv G m q * G p q = if m = p then 1 else 0 := by
  rw [← inv_mul_sum hdet m p]
  exact Finset.sum_congr rfl fun q _ => by rw [hG p q]

/-- **Transformation law of the Christoffel symbols** (index form): with `a` the matrix of `DΦ`
and `s` the components of `D²Φ`, `a Γ(Φ^*G)(b_i, b_j) = Γ(G)(a b_i, a b_j) + s(b_i, b_j)`. -/
lemma chr2_pull (a : Fin d → Fin d → ℝ) (s : Fin d → Fin d → Fin d → ℝ)
    (G : Fin d → Fin d → ℝ) (G1 : Fin d → Fin d → Fin d → ℝ)
    (ha : (Matrix.of a).det ≠ 0) (hs : ∀ m i j, s m i j = s m j i)
    (hG : ∀ i j, G i j = G j i) (hGdet : (Matrix.of G).det ≠ 0) (m i j : Fin d) :
    ∑ k, a m k * chr2 (inv (pull0 a G)) (pull1 a s G G1) k i j =
      ∑ p, ∑ q, a p i * a q j * chr2 (inv G) G1 m p q + s m i j := by
  set P' := inv (pull0 a G) with hP'
  set C : Fin d → ℝ := fun l => ∑ k, a m k * P' k l with hC
  have hM : ∀ r, ∑ l, C l * a r l = inv G m r := by
    intro r
    rw [← sum_mul_pull0_inv a G ha m r]
    simp only [hC, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h1 : ∑ k, a m k * chr2 P' (pull1 a s G G1) k i j =
      ∑ l, C l * chrK (pull1 a s G G1) i j l := by
    simp only [chr2, hC, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1]
  simp only [chrK_pull1 a s G G1 hs hG, mul_add, Finset.sum_add_distrib]
  congr 1
  · -- the tensorial part
    calc ∑ l, C l * ∑ p, ∑ q, a p i * a q j * ∑ r, a r l * chrK G1 p q r
        = ∑ l, ∑ p, ∑ q, ∑ r, C l * (a p i * a q j * (a r l * chrK G1 p q r)) := by
          simp only [Finset.mul_sum]
      _ = ∑ p, ∑ q, ∑ r, ∑ l, C l * (a p i * a q j * (a r l * chrK G1 p q r)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ p, ∑ q, ∑ r, a p i * a q j * ((∑ l, C l * a r l) * chrK G1 p q r) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
      _ = ∑ p, ∑ q, a p i * a q j * chr2 (inv G) G1 m p q := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp only [hM, chr2, Finset.mul_sum]
  · -- the second-derivative part
    calc ∑ l, C l * ∑ p, ∑ q, s p i j * a q l * G p q
        = ∑ l, ∑ p, ∑ q, C l * (s p i j * a q l * G p q) := by
          simp only [Finset.mul_sum]
      _ = ∑ p, ∑ q, ∑ l, C l * (s p i j * a q l * G p q) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ p, s p i j * ∑ q, (∑ l, C l * a q l) * G p q := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
      _ = s m i j := by
          simp only [hM, sum_inv_mul_symm hG hGdet, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Transformation law of the DeTurck vector** (index form): the DeTurck vector of the pulled-back
2-jets is `a⁻¹` times the DeTurck vector of the original ones. -/
theorem deT_pull (a : Fin d → Fin d → ℝ) (s : Fin d → Fin d → Fin d → ℝ)
    (G B : Fin d → Fin d → ℝ) (G1 B1 : Fin d → Fin d → Fin d → ℝ)
    (ha : (Matrix.of a).det ≠ 0) (hs : ∀ m i j, s m i j = s m j i)
    (hG : ∀ i j, G i j = G j i) (hGdet : (Matrix.of G).det ≠ 0)
    (hB : ∀ i j, B i j = B j i) (hBdet : (Matrix.of B).det ≠ 0) (m : Fin d) :
    ∑ k, a m k * deT (inv (pull0 a G)) (pull1 a s G G1) (inv (pull0 a B)) (pull1 a s B B1) k =
      deT (inv G) G1 (inv B) B1 m := by
  have h1 : ∀ i j, ∑ k, a m k * (chr2 (inv (pull0 a G)) (pull1 a s G G1) k i j -
        chr2 (inv (pull0 a B)) (pull1 a s B B1) k i j) =
      ∑ p, ∑ q, a p i * a q j * (chr2 (inv G) G1 m p q - chr2 (inv B) B1 m p q) := by
    intro i j
    have e1 := chr2_pull a s G G1 ha hs hG hGdet m i j
    have e2 := chr2_pull a s B B1 ha hs hB hBdet m i j
    rw [Finset.sum_congr rfl (fun k _ => mul_sub (a m k) _ _), Finset.sum_sub_distrib, e1, e2,
      Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => mul_sub _ _ _))]
    simp only [Finset.sum_sub_distrib]
    ring
  calc ∑ k, a m k * deT (inv (pull0 a G)) (pull1 a s G G1) (inv (pull0 a B)) (pull1 a s B B1) k
      = ∑ i, ∑ j, inv (pull0 a G) i j * ∑ k, a m k *
          (chr2 (inv (pull0 a G)) (pull1 a s G G1) k i j -
            chr2 (inv (pull0 a B)) (pull1 a s B B1) k i j) := by
        simp only [deT, Finset.mul_sum]
        rw [sum_comm3']
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = ∑ i, ∑ j, inv (pull0 a G) i j * ∑ p, ∑ q, a p i * a q j *
          (chr2 (inv G) G1 m p q - chr2 (inv B) B1 m p q) := by
        simp only [h1]
    _ = ∑ i, ∑ j, ∑ p, ∑ q, inv (pull0 a G) i j * (a p i * a q j *
          (chr2 (inv G) G1 m p q - chr2 (inv B) B1 m p q)) := by
        simp only [Finset.mul_sum]
    _ = ∑ p, ∑ q, ∑ i, ∑ j, inv (pull0 a G) i j * (a p i * a q j *
          (chr2 (inv G) G1 m p q - chr2 (inv B) B1 m p q)) := by
        exact sum_comm22 _
    _ = ∑ p, ∑ q, (∑ i, ∑ j, a p i * inv (pull0 a G) i j * a q j) *
          (chr2 (inv G) G1 m p q - chr2 (inv B) B1 m p q) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = deT (inv G) G1 (inv B) B1 m := by
        simp only [sum_mul_pull0_inv a G ha, deT]

/-! ### Derivatives along curves -/


lemma isOpen_det_ne_zero : IsOpen {H : Fin d → Fin d → ℝ | (Matrix.of H).det ≠ 0} := by
  have hc : Continuous (fun H : Fin d → Fin d → ℝ => (Matrix.of H).det) :=
    (contDiffOn_univ.mp (contDiffOn_det_of (n := 0) (s := Set.univ)
      (fun a c => by simp only [Matrix.of_apply]; fun_prop))).continuous
  exact isOpen_ne_fun hc continuous_const

/-- Derivative of the entries of the inverse matrix along a curve: `(H⁻¹)' = -H⁻¹ H' H⁻¹`. -/
lemma hasDerivAt_inv_entry {H : ℝ → Fin d → Fin d → ℝ} {H₀ H' : Fin d → Fin d → ℝ} {t : ℝ}
    (ht : H t = H₀) (hH : ∀ i j, HasDerivAt (fun τ => H τ i j) (H' i j) t)
    (hdet : (Matrix.of H₀).det ≠ 0) (i j : Fin d) :
    HasDerivAt (fun τ => inv (H τ) i j) (-∑ a, ∑ c, inv H₀ i a * H' a c * inv H₀ c j) t := by
  subst ht
  have hHd : HasDerivAt H H' t := hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun c => hH a c
  have hinvd : ∀ a c, DifferentiableAt ℝ (fun M : Fin d → Fin d → ℝ => inv M a c) (H t) := by
    intro a c
    have hcd : ContDiffOn ℝ 1 (fun M : Fin d → Fin d → ℝ => inv M a c)
        {M | (Matrix.of M).det ≠ 0} :=
      inv_contDiffOn (H0 := fun M => M) (fun a c => by fun_prop) (fun M hM => hM) a c
    exact (hcd.contDiffAt (isOpen_det_ne_zero.mem_nhds hdet)).differentiableAt one_ne_zero
  set P' : Fin d → Fin d → ℝ := fun a c => fderiv ℝ (fun M => inv M a c) (H t) H' with hP'
  have hP : ∀ a c, HasDerivAt (fun τ => inv (H τ) a c) (P' a c) t := fun a c =>
    (hinvd a c).hasFDerivAt.comp_hasDerivAt t hHd
  have hev : ∀ᶠ τ in 𝓝 t, (Matrix.of (H τ)).det ≠ 0 :=
    hHd.continuousAt.preimage_mem_nhds (isOpen_det_ne_zero.mem_nhds hdet)
  have hzero : ∀ a k, ∑ c, (H' a c * inv (H t) c k + H t a c * P' c k) = 0 := by
    intro a k
    have hd : HasDerivAt (fun τ => ∑ c, H τ a c * inv (H τ) c k)
        (∑ c, (H' a c * inv (H t) c k + H t a c * P' c k)) t :=
      HasDerivAt.fun_sum fun c _ => (hH a c).mul (hP c k)
    have hconst : HasDerivAt (fun τ => ∑ c, H τ a c * inv (H τ) c k) 0 t := by
      apply (hasDerivAt_const t (if a = k then (1 : ℝ) else 0)).congr_of_eventuallyEq
      filter_upwards [hev] with τ hτ
      exact sum_mul_inv hτ a k
    exact hd.unique hconst
  have key : P' i j = -∑ a, ∑ c, inv (H t) i a * H' a c * inv (H t) c j := by
    calc P' i j = ∑ a, (∑ c, inv (H t) i c * H t c a) * P' a j := by
          simp only [inv_mul_sum hdet, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
      _ = ∑ c, inv (H t) i c * ∑ a, H t c a * P' a j := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
          ring
      _ = ∑ c, inv (H t) i c * (-∑ a, H' c a * inv (H t) a j) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          congr 1
          have h0 := hzero c j
          rw [Finset.sum_add_distrib] at h0
          linarith
      _ = -∑ a, ∑ c, inv (H t) i a * H' a c * inv (H t) c j := by
          simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          ring
  rw [← key]
  exact hP i j

lemma hasDerivAt_chrK {H1 : ℝ → Fin d → Fin d → Fin d → ℝ} {H1' : Fin d → Fin d → Fin d → ℝ}
    {t : ℝ} (hH1 : ∀ a i j, HasDerivAt (fun τ => H1 τ a i j) (H1' a i j) t) (i j l : Fin d) :
    HasDerivAt (fun τ => chrK (H1 τ) i j l) (chrK H1' i j l) t := by
  unfold chrK
  exact (((hH1 i j l).add (hH1 j i l)).sub (hH1 l i j)).const_mul (1 / 2 : ℝ)

lemma hasDerivAt_chr2 {P : ℝ → Fin d → Fin d → ℝ} {H1 : ℝ → Fin d → Fin d → Fin d → ℝ}
    {P₀ P' : Fin d → Fin d → ℝ} {H1₀ H1' : Fin d → Fin d → Fin d → ℝ} {t : ℝ}
    (hP0 : P t = P₀) (hH0 : H1 t = H1₀)
    (hP : ∀ i j, HasDerivAt (fun τ => P τ i j) (P' i j) t)
    (hH1 : ∀ a i j, HasDerivAt (fun τ => H1 τ a i j) (H1' a i j) t) (k i j : Fin d) :
    HasDerivAt (fun τ => chr2 (P τ) (H1 τ) k i j)
      (∑ l, (P' k l * chrK H1₀ i j l + P₀ k l * chrK H1' i j l)) t := by
  subst hP0 hH0
  unfold chr2
  exact HasDerivAt.fun_sum fun l _ => (hP k l).mul (hasDerivAt_chrK hH1 i j l)

/-- Derivative of the DeTurck vector along a curve of 1-jets. -/
lemma hasDerivAt_deT {P Pb : ℝ → Fin d → Fin d → ℝ} {H1 B1 : ℝ → Fin d → Fin d → Fin d → ℝ}
    {P₀ P' Pb₀ Pb' : Fin d → Fin d → ℝ} {H1₀ H1' B1₀ B1' : Fin d → Fin d → Fin d → ℝ} {t : ℝ}
    (hP0 : P t = P₀) (hH0 : H1 t = H1₀) (hPb0 : Pb t = Pb₀) (hB0 : B1 t = B1₀)
    (hP : ∀ i j, HasDerivAt (fun τ => P τ i j) (P' i j) t)
    (hH1 : ∀ a i j, HasDerivAt (fun τ => H1 τ a i j) (H1' a i j) t)
    (hPb : ∀ i j, HasDerivAt (fun τ => Pb τ i j) (Pb' i j) t)
    (hB1 : ∀ a i j, HasDerivAt (fun τ => B1 τ a i j) (B1' a i j) t) (k : Fin d) :
    HasDerivAt (fun τ => deT (P τ) (H1 τ) (Pb τ) (B1 τ) k)
      (∑ i, ∑ j, (P' i j * (chr2 P₀ H1₀ k i j - chr2 Pb₀ B1₀ k i j) +
        P₀ i j * (∑ l, (P' k l * chrK H1₀ i j l + P₀ k l * chrK H1' i j l) -
          ∑ l, (Pb' k l * chrK B1₀ i j l + Pb₀ k l * chrK B1' i j l)))) t := by
  have hC := hasDerivAt_chr2 hP0 hH0 hP hH1
  have hCb := hasDerivAt_chr2 hPb0 hB0 hPb hB1
  subst hP0 hH0 hPb0 hB0
  unfold deT
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hP i j).mul ((hC k i j).sub (hCb k i j))

/-- The derivative of the DeTurck vector along a curve of 2-jets, in the form `ddeT`. -/
lemma hasDerivAt_deT_ddeT {H0 B0 : ℝ → Fin d → Fin d → ℝ} {H1 B1 : ℝ → Fin d → Fin d → Fin d → ℝ}
    {H0₀ B0₀ : Fin d → Fin d → ℝ} {H1₀ B1₀ : Fin d → Fin d → Fin d → ℝ}
    {H2 B2 : Fin d → Fin d → Fin d → Fin d → ℝ} {t : ℝ} (r : Fin d)
    (hH0t : H0 t = H0₀) (hH1t : H1 t = H1₀) (hB0t : B0 t = B0₀) (hB1t : B1 t = B1₀)
    (hH0 : ∀ i j, HasDerivAt (fun τ => H0 τ i j) (H1₀ r i j) t)
    (hH1 : ∀ a i j, HasDerivAt (fun τ => H1 τ a i j) (H2 r a i j) t)
    (hB0 : ∀ i j, HasDerivAt (fun τ => B0 τ i j) (B1₀ r i j) t)
    (hB1 : ∀ a i j, HasDerivAt (fun τ => B1 τ a i j) (B2 r a i j) t)
    (hdetH : (Matrix.of H0₀).det ≠ 0) (hdetB : (Matrix.of B0₀).det ≠ 0) (k : Fin d) :
    HasDerivAt (fun τ => deT (inv (H0 τ)) (H1 τ) (inv (B0 τ)) (B1 τ) k)
      (ddeT (inv H0₀) H1₀ H2 (inv B0₀) B1₀ B2 r k) t := by
  have hP := hasDerivAt_inv_entry hH0t hH0 hdetH
  have hPb := hasDerivAt_inv_entry hB0t hB0 hdetB
  have h := hasDerivAt_deT (P := fun τ => inv (H0 τ)) (Pb := fun τ => inv (B0 τ))
    (by rw [hH0t]) hH1t (by rw [hB0t]) hB1t hP hH1 hPb hB1 k
  exact h

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF
