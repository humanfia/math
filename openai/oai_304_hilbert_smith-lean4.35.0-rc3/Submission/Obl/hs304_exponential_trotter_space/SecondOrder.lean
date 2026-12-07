import Submission.Obl.hs304_exponential_trotter_space.Analytic

namespace Submission.Obl.hs304_exponential_trotter_space

open Filter
open scoped Topology

variable {G : Type*} [Group G]

/-- Two curves have a quadratically small displacement near zero. -/
def SecondOrder (l : GroupNorm G) (φ ψ : ℝ → G) : Prop :=
  ∃ M δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → l ((φ t)⁻¹ * ψ t) ≤ M * t ^ 2

theorem SecondOrder.refl (l : GroupNorm G) (φ : ℝ → G) : SecondOrder l φ φ := by
  refine ⟨0, 1, zero_lt_one, ?_⟩
  intro t ht
  simp

theorem SecondOrder.symm {l : GroupNorm G} {φ ψ : ℝ → G} (h : SecondOrder l φ ψ) :
    SecondOrder l ψ φ := by
  obtain ⟨M, δ, hδ, h⟩ := h
  exact ⟨M, δ, hδ, fun t ht => (norm_symm l (ψ t) (φ t)) ▸ h t ht⟩

theorem SecondOrder.trans {l : GroupNorm G} {φ ψ χ : ℝ → G}
    (h : SecondOrder l φ ψ) (h' : SecondOrder l ψ χ) : SecondOrder l φ χ := by
  obtain ⟨M, δ, hδ, h⟩ := h
  obtain ⟨M', δ', hδ', h'⟩ := h'
  refine ⟨M + M', min δ δ', lt_min hδ hδ', ?_⟩
  intro t ht
  have h1 := h t (ht.trans (min_le_left _ _))
  have h2 := h' t (ht.trans (min_le_right _ _))
  exact (norm_triangle l (φ t) (ψ t) (χ t)).trans (by nlinarith only [h1, h2])

theorem SecondOrder.mul_left {l : GroupNorm G} {φ ψ : ℝ → G}
    (h : SecondOrder l φ ψ) (χ : ℝ → G) :
    SecondOrder l (fun t => χ t * φ t) (fun t => χ t * ψ t) := by
  obtain ⟨M, δ, hδ, h⟩ := h
  refine ⟨M, δ, hδ, ?_⟩
  intro t ht
  convert h t ht using 1
  group

theorem SecondOrder.mul_right {l : GroupNorm G} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hcomm : CommEstimate l R C) {φ ψ : ℝ → G} (h : SecondOrder l φ ψ)
    (χ : ℝ → G) {L : ℝ} (hχ : SpeedLE l χ L) :
    SecondOrder l (fun t => φ t * χ t) (fun t => ψ t * χ t) := by
  obtain ⟨M, δ, hδ, h⟩ := h
  let B := |L|
  let K := max C (2 / R)
  let δ' := min δ (R / (2 * (B + 1)))
  have hB : 0 ≤ B := abs_nonneg L
  have hK : 0 ≤ K := le_trans hC (le_max_left _ _)
  have hδ' : 0 < δ' := by dsimp [δ']; positivity
  have hχ' : SpeedLE l χ B := hχ.mono (le_abs_self L)
  have hsmall : B * δ' < R := by
    have hden : 0 < 2 * (B + 1) := by positivity
    have heq : 2 * (B + 1) * (R / (2 * (B + 1))) = R := by field_simp
    have hpos : 0 < R / (2 * (B + 1)) := by positivity
    have hbound := mul_le_mul_of_nonneg_left (min_le_right δ (R / (2 * (B + 1)))) hB
    dsimp [δ']
    nlinarith [mul_nonneg hB hpos.le]
  refine ⟨Real.exp (K * B * δ') * |M|, δ', hδ', ?_⟩
  intro t ht
  have hχR : l (χ t) < R :=
    (hχ' t).trans_lt ((mul_le_mul_of_nonneg_left ht hB).trans_lt hsmall)
  have hconj : ConjBound l (χ t)⁻¹ (Real.exp (K * B * δ')) := by
    have hconj : ConjBound l (χ t)⁻¹ (Real.exp (K * l (χ t))) := by
      simpa only [map_inv_eq_map] using conjBound_exp l hR hcomm (g := (χ t)⁻¹) (by simpa using hχR)
    apply hconj.mono
    apply Real.exp_le_exp.mpr
    have hb := (hχ' t).trans (mul_le_mul_of_nonneg_left ht hB)
    have hmul := mul_le_mul_of_nonneg_left hb hK
    nlinarith only [hmul]
  have herr : l ((φ t)⁻¹ * ψ t) ≤ |M| * t ^ 2 :=
    (h t (ht.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg t))
  calc
    _ ≤ Real.exp (K * B * δ') * l ((φ t)⁻¹ * ψ t) := hconj.right_mul _ _
    _ ≤ Real.exp (K * B * δ') * (|M| * t ^ 2) :=
      mul_le_mul_of_nonneg_left herr (Real.exp_nonneg _)
    _ = _ := by ring

theorem secondOrder_comm (l : GroupNorm G) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hcomm : CommEstimate l R C) (φ ψ : ℝ → G) {L : ℝ}
    (hφ : SpeedLE l φ L) (hψ : SpeedLE l ψ L) :
    SecondOrder l (fun t => φ t * ψ t) (fun t => ψ t * φ t) := by
  let B := |L|
  let δ := R / (2 * (B + 1))
  have hB : 0 ≤ B := abs_nonneg L
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have heq : 2 * (B + 1) * δ = R := by dsimp [δ]; field_simp
  have hsmall : B * δ < R := by nlinarith [mul_nonneg hB hδ.le]
  have hφ' : SpeedLE l φ B := hφ.mono (le_abs_self L)
  have hψ' : SpeedLE l ψ B := hψ.mono (le_abs_self L)
  refine ⟨C * B ^ 2, δ, hδ, ?_⟩
  intro t ht
  have hφR : l ((φ t)⁻¹) < R := by
    rw [map_inv_eq_map]
    exact (hφ' t).trans_lt ((mul_le_mul_of_nonneg_left ht hB).trans_lt hsmall)
  have hψR : l ((ψ t)⁻¹) < R := by
    rw [map_inv_eq_map]
    exact (hψ' t).trans_lt ((mul_le_mul_of_nonneg_left ht hB).trans_lt hsmall)
  have h := hcomm ((ψ t)⁻¹) ((φ t)⁻¹) hψR hφR
  simp only [inv_inv, map_inv_eq_map] at h
  calc
    _ = l ((ψ t)⁻¹ * (φ t)⁻¹ * ψ t * φ t) := by congr 1; group
    _ ≤ C * l (ψ t) * l (φ t) := h
    _ ≤ C * (B * |t|) * (B * |t|) := by
      gcongr
      · exact hψ' t
      · exact hφ' t
    _ = (C * B ^ 2) * |t| ^ 2 := by ring
    _ = (C * B ^ 2) * t ^ 2 := by simp only [sq_abs]

theorem SecondOrder.eq_of_oneParam {l : GroupNorm G} (hsep : EqOfTangentStatement l)
    {φ ψ : ℝ → G} (h : SecondOrder l φ ψ) (hφ : OneParam φ) (hψ : OneParam ψ)
    {L : ℝ} (hspeed : SpeedLE l ψ L) : φ = ψ := by
  obtain ⟨M, δ, hδ, h⟩ := h
  exact hsep φ ψ hφ hψ L hspeed M δ hδ h

theorem associative_of_tangent (l : GroupNorm G) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hcomm : CommEstimate l R C) (hsep : EqOfTangentStatement l)
    {X : Type*} (v : X → ℝ → G) (hinj : Function.Injective v) (A : X → X → X)
    (hone : ∀ x : X, OneParam (v x))
    (hspeed : ∀ x : X, ∃ L : ℝ, SpeedLE l (v x) L)
    (htangent : ∀ x y : X, SecondOrder l (v (A x y)) (fun t => v x t * v y t)) :
    ∀ x y z : X, A (A x y) z = A x (A y z) := by
  intro x y z
  apply hinj
  obtain ⟨Lz, hspeedz⟩ := hspeed z
  obtain ⟨Lr, hspeedr⟩ := hspeed (A x (A y z))
  apply SecondOrder.eq_of_oneParam hsep _ (hone _) (hone _) hspeedr
  have hleft : SecondOrder l (v (A (A x y) z)) (fun t => (v x t * v y t) * v z t) :=
    (htangent (A x y) z).trans
      (SecondOrder.mul_right hR hC hcomm (htangent x y) (v z) hspeedz)
  have hright : SecondOrder l (v (A x (A y z))) (fun t => v x t * (v y t * v z t)) :=
    (htangent x (A y z)).trans ((htangent y z).mul_left (v x))
  have hident : (fun t => (v x t * v y t) * v z t) = (fun t => v x t * (v y t * v z t)) :=
    funext (fun t => mul_assoc _ _ _)
  rw [hident] at hleft
  exact hleft.trans hright.symm

theorem commutative_of_tangent (l : GroupNorm G) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hcomm : CommEstimate l R C) (hsep : EqOfTangentStatement l)
    {X : Type*} (v : X → ℝ → G) (hinj : Function.Injective v) (A : X → X → X)
    (hone : ∀ x : X, OneParam (v x))
    (hspeed : ∀ x : X, ∃ L : ℝ, SpeedLE l (v x) L)
    (htangent : ∀ x y : X, SecondOrder l (v (A x y)) (fun t => v x t * v y t)) :
    ∀ x y : X, A x y = A y x := by
  intro x y
  apply hinj
  obtain ⟨Lx, hspeedx⟩ := hspeed x
  obtain ⟨Ly, hspeedy⟩ := hspeed y
  obtain ⟨Lr, hspeedr⟩ := hspeed (A y x)
  apply SecondOrder.eq_of_oneParam hsep _ (hone _) (hone _) hspeedr
  exact (htangent x y).trans ((secondOrder_comm l hR hC hcomm (v x) (v y)
    (hspeedx.mono (le_max_left Lx Ly)) (hspeedy.mono (le_max_right Lx Ly))).trans
      (htangent y x).symm)

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem secondOrder_of_trotter_limit (l : GroupNorm G) (hl : Continuous l)
    (htan : TrotterTangentStatement l) (φ ψ F : ℝ → G) (hφ : OneParam φ) (hψ : OneParam ψ)
    {L : ℝ} (hspeedφ : SpeedLE l φ L) (hspeedψ : SpeedLE l ψ L)
    (hlim : ∀ t : ℝ, Tendsto (fun n : ℕ => trotter φ ψ t (n + 1)) atTop (𝓝 (F t))) :
    SecondOrder l F (fun t => φ t * ψ t) := by
  obtain ⟨M, δ, hδ, h⟩ := htan L
  refine ⟨M, δ, hδ, ?_⟩
  intro t ht
  have hnorm : Tendsto (fun n : ℕ => l ((trotter φ ψ t (n + 1))⁻¹ * (φ t * ψ t)))
      atTop (𝓝 (l ((F t)⁻¹ * (φ t * ψ t)))) :=
    hl.continuousAt.tendsto.comp ((hlim t).inv.mul_const (φ t * ψ t))
  apply le_of_tendsto hnorm
  exact Eventually.of_forall (fun n => h φ ψ hφ hψ hspeedφ hspeedψ t ht (n + 1) (Nat.succ_pos n))

end Topology

end Submission.Obl.hs304_exponential_trotter_space
