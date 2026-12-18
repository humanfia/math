import Submission.Lib.CliffordElliptic.Energy
/-! A cutoff maximum principle for the sum of two successive jet energies. -/
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
noncomputable section
namespace Submission.Lib.CliffordElliptic

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {f g : E → ℝ}

theorem max_dd (hf : ContDiffAt ℝ ∞ f x) (hm : IsLocalMax f x) (v : E) :
    dd f x v v ≤ 0 := by
  let γ := fun t : ℝ => x + t • v
  have he : γ 0 = x := by simp [γ]
  have hd (t : ℝ) : HasDerivAt γ v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hs : ContDiffAt ℝ ∞ γ 0 := by unfold γ; fun_prop
  have h := Submission.Lib.CliffordJacobi.along (F := f) (c := γ) (by rwa [he]) hs (hd 0)
  have h₂ : deriv γ = fun _ => v := funext fun t => (hd t).deriv
  have hm' : IsLocalMax f (γ 0) := he.symm ▸ hm
  have hf' : ContDiffAt ℝ ∞ f (γ 0) := by rwa [he]
  have := second_test (hf'.comp _ hs) (hm'.comp_continuous hs.continuousAt) h
  rw [he,h₂,deriv_const',dir_dir hf] at this
  simpa [dir] using this

theorem cross_le (L : Symb E) (z w : Dual E) :
    -(‖L‖ * (‖z‖ * ‖w‖)) ≤ L (z.smulRight w) := by
  apply neg_le_of_abs_le
  simpa only [Real.norm_eq_abs,ContinuousLinearMap.norm_smulRight_apply] using
    L.le_opNorm (z.smulRight w)

theorem young {b : ℝ} (hb : 0 < b) (r s : ℝ) :
    r*s ≤ b*s^2 + r^2/(4*b) := by
  field_simp
  nlinarith [sq_nonneg (r - 2*b*s)]

theorem absorb {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r s : ℝ,
      b/2 * s^2 - D * (1+r^2) ≤ b*s^2 - C*r*(1+r+s) := by
  refine ⟨2*C+C^2/(4*(b/2)),by positivity,fun r s => ?_⟩
  have h₁ := young (show 0 < b/2 by positivity) (C*r) s
  have h₂ := mul_le_mul_of_nonneg_left (show r+r^2 ≤ 2*(1+r^2) by
    nlinarith [sq_nonneg (r-1)]) hC
  have h₃ : 0 ≤ C^2 / (4*(b/2)) := by positivity
  simp only [div_eq_mul_inv] at h₁ h₃ ⊢
  linarith only [h₁,h₂,h₃]

variable {A : I → E → Symb E} {K : Set E} {c : ℝ} {n : ℕ}
  {u P Q : I → E → ℝ} {a b C : ℝ}

theorem cutoff (hk : IsCompact K) (ha : Uniform A K c)
    (hp : Energy A K u n P a b C) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hr : ∀ x, φ x ∈ Icc (0:ℝ) 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i, ∀ x ∈ K,
      -(D*(1 + size n (u i) x ^ 2)) ≤ op (A i) (fun y => (φ y * φ y) * P i y) x := by
  obtain ⟨M,hM,hA⟩ := ha.upper
  let ψ := fun y => φ y * φ y
  have hψ : ContDiff ℝ ∞ ψ := hφ.mul hφ
  obtain ⟨N,hN,hN'⟩ := UJ.bound ((UJ.fixed Unit 1 hk (fun x _ => hφ.contDiffAt (x := x))).diff
    (m := 0) le_rfl) 0 le_rfl
  obtain ⟨R,hR,hR'⟩ := UJ.bound (((UJ.fixed Unit 2 hk (fun x _ => hψ.contDiffAt (x := x))).diff
    (m := 1) le_rfl).diff (m := 0) le_rfl) 0 le_rfl
  obtain ⟨D,hD,h⟩ := absorb hp.grad hp.const
  let B := 4*M*N*C
  have hC := hp.const
  have hb := hp.grad
  let L := C*(M*R)+B^2/(4*(b/2))
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨D+L,by positivity,fun i x hx => ?_⟩
  let r := size n (u i) x
  let s := size (n+1) (u i) x
  have hr' : 0 ≤ r := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  have h0 : 0 ≤ P i x := (mul_nonneg hp.pos.le (sq_nonneg _)).trans (hp.lo i x hx)
  have h₁ : b/2*s^2 - D*(1+r^2) ≤ op (A i) (P i) x :=
    (h r s).trans (hp.est i x hx)
  have h₂ : ‖fderiv ℝ ψ x‖ ≤ 2*φ x*N := by
    have h₃ : ‖fderiv ℝ φ x‖ ≤ N := by simpa using hN' () x hx
    unfold ψ
    rw [fderiv_fun_mul (hφ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hr x).1]
    linarith only [mul_le_mul_of_nonneg_left h₃ (hr x).1]
  have h₃ : -(M*R) ≤ A i x (dd ψ x) := by
    apply neg_le_of_abs_le
    have h₄ : ‖dd ψ x‖ ≤ R := by simpa [dd] using hR' () x hx
    exact ((A i x).le_opNorm _).trans (mul_le_mul (hA i x hx) h₄ (by positivity) hM)
  have h₄ := mul_le_mul_of_nonneg_left h₃ h0
  have h₅ := mul_le_mul_of_nonneg_right (hp.hi i x hx) (mul_nonneg hM hR)
  have h₆ := mul_le_mul_of_nonneg_left h₁ (mul_self_nonneg (φ x))
  have h₇ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hr x).1
    (hr x).2 |>.trans (hr x).2) (show 0 ≤ D*(1+r^2) by positivity)
  have h₈ := mul_le_mul (hA i x hx) (mul_le_mul h₂ (hp.der i x hx) (by positivity)
    (by have := (hr x).1; positivity)) (by positivity) hM
  have h₉ := cross_le (A i x) (fderiv ℝ ψ x) (fderiv ℝ (P i) x)
  have h₁₀ := cross_le (A i x) (fderiv ℝ (P i) x) (fderiv ℝ ψ x)
  have hy : B*r*(φ x*s) ≤ b/2*(φ x*s)^2+(B*r)^2/(4*(b/2)) :=
    young (by positivity) _ _
  change _ ≤ A i x (dd (fun y => ψ y * P i y) x)
  rw [dd_mul hψ.contDiffAt (hp.sm i x hx)]
  simp only [map_add,map_smul,smul_eq_mul]
  dsimp only [L,B,ψ,r,s,op] at *
  simp only [div_eq_mul_inv] at h₆ hy hL ⊢
  linarith only [h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,hy,hL]

variable [FiniteDimensional ℝ E] {L : Set E} {a' b' C' : ℝ}

open scoped Manifold in
theorem bump (hl : IsCompact L) (hk : L ⊆ interior K) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, φ x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ L, φ x = 1) ∧ (∀ x ∉ interior K, φ x = 0) := by
  obtain ⟨φ,h0,h1,h⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,E)
    (n := ⊤) isOpen_interior.isClosed_compl hl.isClosed
    (disjoint_right.mpr fun _ hx hn => hn (hk hx))
  exact ⟨φ,contMDiff_iff_contDiff.mp φ.contMDiff,h,h1.self_of_nhdsSet,h0.self_of_nhdsSet⟩

set_option maxHeartbeats 500000 in
theorem bernstein (hk : IsCompact K) (hl : IsCompact L) (hlk : L ⊆ interior K)
    (ha : Uniform A K c) (hp : Energy A K u (n+1) P a b C)
    (hq : Energy A K u n Q a' b' C') (h : UJ K n u) : UJ L (n+1) u := by
  obtain ⟨φ,hφ,hr,h1,h0⟩ := bump hl hlk
  obtain ⟨D,hD,ht⟩ := cutoff hk ha hp hφ hr
  obtain ⟨B,hB,hb⟩ := absorb hq.grad hq.const
  obtain ⟨M,hM,hm⟩ := UJ.bound h n le_rfl
  have hb' := hq.grad
  let t := (D+1) / (b'/2)
  have ht' : 0 ≤ t := by unfold t; positivity
  have ht'' : t*(b'/2) = D+1 := div_mul_cancel₀ _ (by positivity)
  let R := D + t * (B * (1 + M^2))
  have hR : 0 ≤ R := by unfold R; positivity
  let G := fun i y => φ y * φ y * P i y + t * Q i y
  have hsm (i) (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ (G i) x :=
    ((hφ.contDiffAt.mul hφ.contDiffAt).mul (hp.sm i x hx)).add
      (contDiffAt_const.mul (hq.sm i x hx))
  have hC := hp.const
  have hC' := hq.const
  have hpos := hp.pos
  have hL := hlk.trans interior_subset
  refine ⟨(h.restrict hL).sm,fun j hj => ?_⟩
  rcases Nat.eq_or_lt_of_le hj with he|he
  · subst j
    refine ⟨Real.sqrt ((C*R + t*(C'*M^2))/a), Real.sqrt_nonneg _,fun i x hx => ?_⟩
    obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn ⟨x,hL hx⟩
      (show ContinuousOn (G i) K from fun z hz => (hsm i z hz).continuousAt.continuousWithinAt)
    have hmy : size n (u i) y ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hm i y hy) 2
    have hy' : φ y * φ y * P i y ≤ C*R := by
      by_cases hy' : y ∈ interior K
      · have ha' := ha.max i y hy _ (max_dd (hsm i y hy)
          (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hy')))
        change op (A i) (G i) y ≤ 0 at ha'
        unfold G at ha'
        rw [op_add ((hφ.contDiffAt.mul hφ.contDiffAt).mul (hp.sm i y hy)) (hq.sm i y hy)] at ha'
        have hq' := (hb _ _).trans (hq.est i y hy)
        have hq'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add_right hmy (1:ℝ)) hB) ht'
        have hm' : size (n+1) (u i) y ^ 2 ≤ R := by
          unfold R
          linarith only [ha', ht i y hy, mul_le_mul_of_nonneg_left hq' ht', hq'',
            congrArg (fun r => r * size (n+1) (u i) y ^ 2) ht'']
        exact (mul_le_of_le_one_left ((mul_nonneg hpos.le (sq_nonneg _)).trans (hp.lo i y hy))
          ((mul_le_of_le_one_right (hr y).1 (hr y).2).trans (hr y).2)).trans
          ((hp.hi i y hy).trans (mul_le_mul_of_nonneg_left hm' hC))
      · rw [h0 y hy',zero_mul,zero_mul]
        positivity
    have hxy : G i x ≤ G i y := hmax (hL hx)
    unfold G at hxy
    rw [h1 _ hx,one_mul,one_mul] at hxy
    have hq₁ := mul_nonneg ht' ((mul_nonneg hq.pos.le (sq_nonneg _)).trans (hq.lo i x (hL hx)))
    have hq₂ := mul_le_mul_of_nonneg_left ((hq.hi i y hy).trans
      (mul_le_mul_of_nonneg_left hmy hC')) ht'
    simp only [Pi.one_apply,mul_one]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hpos,mul_comm]
    exact (hp.lo i x (hL hx)).trans (by linarith only [hxy,hy',hq₁,hq₂])
  · exact (h.restrict hL).bd j (Nat.le_of_lt_succ he)

theorem bootstrap {U : Set E} (ho : IsOpen U)
    (h3 : ∀ K, IsCompact K → K ⊆ U → UJ K 3 u)
    (h : ∀ K, IsCompact K → K ⊆ U → ∀ n, 4 ≤ n → UJ K (n-1) u →
      (∃ c, Uniform A K c) ∧ J K n (weight u n) A ∧
        J K n (weight u n) (fun i => op (A i) (u i))) (n : ℕ) :
    ∀ L, IsCompact L → L ⊆ U → UJ L n u := by
  induction n with
  | zero => exact fun L hl hs => (h3 L hl hs).mono (by omega)
  | succ n ih =>
    intro L hl hs
    by_cases hn : n+1 ≤ 3
    · exact (h3 L hl hs).mono hn
    obtain ⟨K,hk,hlk,hku⟩ := exists_compact_between hl ho hs
    have h' := ih K hk hku
    obtain ⟨⟨c,ha⟩,hj,hf⟩ := h K hk hku (n+1) (by omega) h'
    have hsm (i) (x) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (u i) y := by
      filter_upwards [ho.mem_nhds (hku hx)] with y hy
      exact (h3 {y} isCompact_singleton (singleton_subset_iff.mpr hy)).sm i _ rfl
    have hd := differentiated (n := n+1) (by omega) hsm h' hj hf
    obtain ⟨P,a,b,C,hp⟩ := energy (n := n+1) ha h'.sm (by simpa [weight] using hd (n+1) le_rfl)
    obtain ⟨Q,a',b',C',hq⟩ := energy (n := n) ha h'.sm (by
      intro z
      obtain ⟨D,hD,hb⟩ := hd n (by omega) z
      refine ⟨D,hD,fun i x hx => (hb i x hx).trans (mul_le_mul_of_nonneg_left ?_ hD)⟩
      simp [weight]
      unfold size
      positivity)
    exact bernstein hk hl hlk ha hp hq h'

end Submission.Lib.CliffordElliptic
