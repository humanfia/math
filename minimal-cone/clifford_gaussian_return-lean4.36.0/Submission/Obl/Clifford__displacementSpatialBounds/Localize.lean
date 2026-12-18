import Submission.Obl.Clifford__displacementSpatialBounds.Squares

/-! # Localizing a parabolic estimate on a time slice -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordElliptic
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__displacementSpatialBounds.Flow

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : I → E → Symb E} {u v : I → E → ℝ} {K : Set E} {n : ℕ}
    {a b c C N : ℝ} {S : Finset (Fin n → E)} {φ ψ : I → E → ℝ}

def product (f g : E → ℝ) : E → ℝ := fun x => (f x * f x) * g x

def velocityProduct (f w g h : E → ℝ) : E → ℝ :=
  fun x => w x * g x + (f x * f x) * h x

theorem product_heat {f g : E → ℝ} (w h : E → ℝ) (B : E → Symb E) {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    heat B (product f g) (velocityProduct f w g h) x =
    g x * heat B (fun y => f y * f y) w x + (f x * f x) * heat B g h x +
    B x ((fderiv ℝ (fun y => f y * f y) x).smulRight (fderiv ℝ g x)) +
    B x ((fderiv ℝ g x).smulRight (fderiv ℝ (fun y => f y * f y) x)) := by
  unfold product
  simp only [heat,op,velocityProduct,Pi.add_apply,
    dd_mul (hf.mul hf) hg,map_add,map_smul,smul_eq_mul]
  ring

/-- ψ is the time component of the squared cutoff. -/
structure Localizer (A : I → E → Symb E) (K : Set E) (φ ψ : I → E → ℝ) (N : ℝ) : Prop where
  nonneg : 0 ≤ N
  sm : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (φ i) x
  range : ∀ i, ∀ x ∈ K, φ i x ∈ Icc (0:ℝ) 1
  der : ∀ i, ∀ x ∈ K, ‖fderiv ℝ (φ i) x‖ ≤ N
  est : ∀ i, ∀ x ∈ K, -N ≤ heat (A i) (fun y => φ i y * φ i y) (ψ i) x

theorem Localizer.gradient (h : Localizer A K φ ψ N) (i : I) (x : E) (hx : x ∈ K) :
    ‖fderiv ℝ (fun y => φ i y * φ i y) x‖ ≤ 2*φ i x*N := by
  have hd := (h.sm i x hx).differentiableAt (by simp)
  rw [fderiv_fun_mul hd hd]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (h.range i x hx).1]
  linarith only [mul_le_mul_of_nonneg_left (h.der i x hx) (h.range i x hx).1]

theorem Control.localize (hp : Control A K u v S a b C) (hu : Near K u)
    (hA : Uniform A K c) (hl : Localizer A K φ ψ N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i, ∀ x ∈ K,
    -(D * (1 + size n (u i) x ^ 2)) ≤
      heat (A i) (product (φ i) (squares S (u i)))
        (velocityProduct (φ i) (ψ i) (squares S (u i)) (velocitySum S (u i) (v i))) x := by
  obtain ⟨M,hM,hA'⟩ := hA.upper
  have hb := hp.grad
  have hC := hp.const
  have hN := hl.nonneg
  let R := 4*M*N*C
  let L := N*C + R^2/(4*b)
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨C + L,by positivity,fun i x hx => ?_⟩
  let P := squares S (u i)
  let f := fun y => φ i y * φ i y
  let r := size n (u i) x
  let t := size (n+1) (u i) x
  have h0 : 0 ≤ r := norm_nonneg _
  have h1 : 0 ≤ t := norm_nonneg _
  obtain ⟨h2,h3⟩ := hl.range i x hx
  have h4 : 0 ≤ P x := (mul_nonneg hp.pos.le (sq_nonneg _)).trans (hp.lo i x hx)
  rw [product_heat _ _ _ (hl.sm i x hx) (squares_sm S (hu i x hx).self_of_nhds)]
  have h5 := mul_le_mul_of_nonneg_left (hl.est i x hx) h4
  have h6 := mul_le_mul_of_nonneg_left (hp.hi i x hx) hN
  have h7 := mul_le_mul_of_nonneg_left (hp.est i x hx) (mul_self_nonneg (φ i x))
  have h8 := mul_le_of_le_one_left (by positivity : 0 ≤ C * (1 + r^2))
    ((mul_le_of_le_one_right h2 h3).trans h3)
  have h9 := mul_le_mul (hA' i x hx)
    (mul_le_mul (hl.gradient i x hx) (hp.der i x hx) (norm_nonneg _) (by positivity))
    (by positivity) hM
  have hc₁ := cross_le (A i x) (fderiv ℝ f x) (fderiv ℝ P x)
  have hc₂ := cross_le (A i x) (fderiv ℝ P x) (fderiv ℝ f x)
  have hy := young hb (R*r) (φ i x*t)
  dsimp only [L,R,r,t,f,P] at *
  simp only [div_eq_mul_inv] at hL hy ⊢
  linarith only [h5,h6,h7,h8,h9,hc₁,hc₂,hy,hL]

variable {T : Finset (Fin (n+1) → E)} {a' b' C' : ℝ}

def test (T : Finset (Fin (n+1) → E)) (S : Finset (Fin n → E)) (t : ℝ)
    (f g : E → ℝ) (x : E) :=
  product f (squares T g) x + t * squares S g x

def testSpeed (T : Finset (Fin (n+1) → E)) (S : Finset (Fin n → E)) (t : ℝ)
    (f w g h : E → ℝ) (x : E) :=
  velocityProduct f w (squares T g) (velocitySum T g h) x + t * velocitySum S g h x

structure Barrier (A : I → E → Symb E) (K : Set E) (u v φ ψ : I → E → ℝ)
    (T : Finset (Fin (n+1) → E)) (S : Finset (Fin n → E)) (t a R : ℝ) : Prop where
  pos : 0 < a
  nonneg : 0 ≤ R
  lo : ∀ i, ∀ x ∈ K, (φ i x * φ i x) * (a * size (n+1) (u i) x ^ 2) ≤
    test T S t (φ i) (u i) x
  hi : ∀ i, ∀ x ∈ K,
    (φ i x = 0 ∨ heat (A i) (test T S t (φ i) (u i)) (testSpeed T S t (φ i) (ψ i) (u i) (v i)) x ≤ 0) →
    test T S t (φ i) (u i) x ≤ R

theorem barrier (hp : Control A K u v T a b C) (hq : Control A K u v S a' b' C')
    (hA : Uniform A K c) (hu : Near K u) (hj : UJ K n u) (hl : Localizer A K φ ψ N) :
    ∃ t R : ℝ, Barrier A K u v φ ψ T S t a R := by
  obtain ⟨D,hD,hd⟩ := hp.localize hu hA hl
  obtain ⟨M,hM,hm⟩ := UJ.bound hj n le_rfl
  have hb' := hq.grad
  have hC := hp.const
  have hC' := hq.const
  let t := (D+1)/b'
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t*b' = D+1 := div_mul_cancel₀ _ hb'.ne'
  let V := D + t*(C'*(1+M^2))
  have hV : 0 ≤ V := by unfold V; positivity
  refine ⟨t,C*V + t*(C'*M^2),hp.pos,by positivity,?_,?_⟩
  · intro i x hx
    apply le_add_of_le_of_nonneg
    · exact mul_le_mul_of_nonneg_left (hp.lo i x hx) (mul_self_nonneg _)
    · exact mul_nonneg ht ((mul_nonneg hq.pos.le (sq_nonneg _)).trans (hq.lo i x hx))
  intro i x hx he
  have hm' : size n (u i) x ^ 2 ≤ M^2 := pow_le_pow_left₀ (norm_nonneg _) (hm i x hx) 2
  apply add_le_add _ (mul_le_mul_of_nonneg_left
    ((hq.hi i x hx).trans (mul_le_mul_of_nonneg_left hm' hC')) ht)
  rcases he with he | he
  · rw [product,he,zero_mul,zero_mul]
    positivity
  have hs := (hu i x hx).self_of_nhds
  have hf := hl.sm i x hx
  have hg : ContDiffAt ℝ ∞ (product (φ i) (squares T (u i))) x :=
    (hf.mul hf).mul (squares_sm T hs)
  have he' :
      heat (A i) (product (φ i) (squares T (u i)))
          (velocityProduct (φ i) (ψ i) (squares T (u i)) (velocitySum T (u i) (v i))) x +
      t * heat (A i) (squares S (u i)) (velocitySum S (u i) (v i)) x ≤ 0 := by
    unfold test testSpeed at he
    rw [heat,Pi.add_apply,op_add hg (squares_sm S hs)] at he
    simp only [heat,Pi.add_apply]
    linarith only [he]
  have hq' := mul_le_mul_of_nonneg_left (hq.est i x hx) ht
  have hm'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_right hm' 1) hC') ht
  have hr : size (n+1) (u i) x ^ 2 ≤ V := by
    unfold V
    linarith only [he',hd i x hx,hq',hm'',congrArg (fun r => r * size (n+1) (u i) x ^ 2) ht']
  obtain ⟨h0,h1⟩ := hl.range i x hx
  exact (mul_le_of_le_one_left ((mul_nonneg hp.pos.le (sq_nonneg _)).trans (hp.lo i x hx))
    ((mul_le_of_le_one_right h0 h1).trans h1)).trans ((hp.hi i x hx).trans
      (mul_le_mul_of_nonneg_left hr hC))

theorem spatial_barrier [FiniteDimensional ℝ E] (hn : 4 ≤ n+1)
    (hu : Near K u) (hv : Near K v) (hl : UJ K n u)
    (hA : Uniform A K c) (ha : J K (n+1) (weight u (n+1)) A)
    (he : J K (n+1) (weight u (n+1)) (fun i => heat (A i) (u i) (v i)))
    (hc : Localizer A K φ ψ N) :
    ∃ (T : Finset (Fin (n+1) → E)) (S : Finset (Fin n → E)) (t a R : ℝ),
      Barrier A K u v φ ψ T S t a R := by
  obtain ⟨T,a,b,C,hp⟩ := control hA hu
    (commutation hn hu hv hl ha he (Nat.sub_le _ 1) le_rfl)
  obtain ⟨S,_,_,_,hq⟩ := control hA hu
    (commutation hn hu hv hl ha he (Nat.le_refl n) (Nat.le_succ n))
  obtain ⟨t,R,h⟩ := barrier hp hq hA hu hl hc
  exact ⟨T,S,t,a,R,h⟩

end Submission.Obl.Clifford__displacementSpatialBounds.Flow
