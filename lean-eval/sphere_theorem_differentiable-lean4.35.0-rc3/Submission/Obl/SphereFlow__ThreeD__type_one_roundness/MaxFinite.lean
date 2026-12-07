import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.MaxEvolution

/-! The scalar maximum inequality for the supplied finite-time flow:
`∂ₜ S ≤ (2/3) S² + 18 ρ²` at a spatial maximum, where `ρ` bounds the spread of the unit Ricci
values at that point. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

/-- The sum of squares of a square matrix whose diagonal entries spread by at most `ρ` and
whose off-diagonal entries are at most `ρ`. -/
theorem sum_sq_le_of_spread {n : ℕ} (hn : 0 < n) (B : Fin n → Fin n → ℝ) (ρ : ℝ)
    (hdiag : ∀ i j, |B i i - B j j| ≤ ρ) (hoff : ∀ i j, i ≠ j → |B i j| ≤ ρ) :
    ∑ i, ∑ j, B i j ^ 2 ≤ (∑ i, B i i) ^ 2 / n + n ^ 2 * ρ ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set S := ∑ i, B i i with hSdef
  set c := S / n with hcdef
  let D : Fin n → Fin n → ℝ := fun i j => B i j - if i = j then c else 0
  have hD : ∀ i j, |D i j| ≤ ρ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hval : D i i = (∑ j, (B i i - B j j)) / n := by
        simp only [D, ite_true]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hcdef, hSdef]
        field_simp
      rw [hval, abs_div, abs_of_pos hn', div_le_iff₀ hn']
      calc |∑ j, (B i i - B j j)| ≤ ∑ j, |B i i - B j j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, ρ := Finset.sum_le_sum fun j _ => hdiag i j
        _ = ρ * n := by simp [mul_comm]
    · simp only [D, hij, ite_false, sub_zero]
      exact hoff i j hij
  have hpoint : ∀ i j, B i j ^ 2 = D i j ^ 2 + if i = j then 2 * c * D i i + c ^ 2 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [D, ite_true]; ring
    · simp only [D, hij, ite_false, sub_zero, add_zero]
  have htrace : ∑ i, D i i = 0 := by
    simp only [D, ite_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hcdef]
    field_simp
    ring
  have hsum : ∑ i, ∑ j, B i j ^ 2 = ∑ i, ∑ j, D i j ^ 2 + S ^ 2 / n := by
    simp only [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, htrace, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hcdef]
    field_simp
    ring
  have hbound : ∑ i, ∑ j, D i j ^ 2 ≤ ∑ _i : Fin n, ∑ _j : Fin n, ρ ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      have := hD i j
      have h0 : 0 ≤ |D i j| := abs_nonneg _
      calc D i j ^ 2 = |D i j| ^ 2 := (sq_abs _).symm
        _ ≤ ρ ^ 2 := pow_le_pow_left₀ h0 this 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
  rw [hsum]
  nlinarith [hbound]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A spread bound for unit Ricci values controls the squared Ricci form in an orthonormal
frame. -/
theorem ricci_sq_le_of_spread
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) (hn : 0 < Module.finrank ℝ E)
    (e : Fin (Module.finrank ℝ E) → E)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hsym : ∀ i j, ricInt R x (e i) (e j) = ricInt R x (e j) (e i)) (ρ : ℝ)
    (hρ : ∀ v w : TangentSpace I x, g.inner x v v = 1 → g.inner x w w = 1 →
      |LinearMap.trace ℝ E (((R x).flip v).flip v) -
        LinearMap.trace ℝ E (((R x).flip w).flip w)| ≤ ρ) :
    ∑ i, ∑ j, ricInt R x (e i) (e j) ^ 2 ≤
      (∑ i, ricInt R x (e i) (e i)) ^ 2 / (Module.finrank ℝ E) +
        (Module.finrank ℝ E) ^ 2 * ρ ^ 2 := by
  have hunit : ∀ i, g.inner x (e i) (e i) = 1 := fun i => by simpa using he i i
  apply sum_sq_le_of_spread hn (fun i j => ricInt R x (e i) (e j)) ρ
  · intro i j
    exact hρ (e i) (e j) (hunit i) (hunit j)
  · intro i j hij
    have hij0 : g.inner x (e i) (e j) = 0 := by simpa [hij] using he i j
    have hji0 : g.inner x (e j) (e i) = 0 := by
      have := he j i; rw [if_neg (Ne.symm hij)] at this; exact this
    set r := Real.sqrt 2 with hr
    have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr0 : r ≠ 0 := by positivity
    let u : TangentSpace I x := r⁻¹ • (e i + e j)
    let w : TangentSpace I x := r⁻¹ • (e i - e j)
    have hu : g.inner x u u = 1 := by
      simp only [u, map_smul, map_add, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply, smul_eq_mul, hunit, hij0, hji0]
      field_simp
      linarith
    have hw : g.inner x w w = 1 := by
      simp only [w, map_smul, map_sub, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, smul_eq_mul, hunit, hij0, hji0]
      field_simp
      linarith
    have hdiff := hρ u w hu hw
    have hexp : LinearMap.trace ℝ E (((R x).flip u).flip u) -
        LinearMap.trace ℝ E (((R x).flip w).flip w) = 2 * ricInt R x (e i) (e j) := by
      change ricBil R x u u - ricBil R x w w = 2 * ricBil R x (e i) (e j)
      have hs : ricBil R x (e j) (e i) = ricBil R x (e i) (e j) := (hsym i j).symm
      simp only [u, w, map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.sub_apply, smul_eq_mul, hs]
      field_simp
      rw [hr2]
      ring
    rw [hexp, abs_mul, abs_two] at hdiff
    have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hρ (e i) (e i) (hunit i) (hunit i))
    linarith [abs_nonneg (ricInt R x (e i) (e j))]

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- The supplied Ricci-flow equation gives `∂ₜ S ≤ 2 |Ric|²` at a spatial maximum, together with
the symmetry of the Ricci form in the orthonormal frame. -/
theorem FlowGeometry.scalar_maximum_frame
    (F : FlowGeometry T g c R) (hT : 0 < T)
    (hev : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    (hmax : ∀ y, scalarTrace (g t) (R t) y ≤ scalarTrace (g t) (R t) x)
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (he : ∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0) :
    (∃ d, HasDerivWithinAt (fun s => scalarTrace (g s) (R s) x) d (Ico 0 T) t ∧
      d ≤ 2 * ∑ i, ∑ j, ricInt (R t) x (e i) (e j) ^ 2) ∧
    ∀ i j, ricInt (R t) x (e i) (e j) = ricInt (R t) x (e j) (e i) := by
  let a : ℝ → ℝ := fun s => Real.exp s / T
  have ha : ContDiff ℝ ∞ a := Real.contDiff_exp.div_const T
  have hnew : ∀ s, 0 ≤ s → ∀ y (v : TangentSpace I y), ∃ d,
      HasDerivWithinAt (fun r => (g (reparam T r)).inner y v v) d (Ici 0) s ∧
        a s * d = -2 * LinearMap.trace ℝ E (((R (reparam T s) y).flip v).flip v) := by
    intro s hs y v
    let q := LinearMap.trace ℝ E (((R (reparam T s) y).flip v).flip v)
    refine ⟨(-2 * q) * (T * Real.exp (-s)), ?_, ?_⟩
    · exact (hev _ (reparam_mem hT hs) y v).comp s
        (reparam_hasDerivAt T s).hasDerivWithinAt (fun z hz => reparam_mem hT hz)
    · have hspeed := reciprocal_speed_mul hT s
      change a s * (T * Real.exp (-s)) = 1 at hspeed
      calc
        _ = (-2 * q) * (a s * (T * Real.exp (-s))) := by ring
        _ = _ := by rw [hspeed, mul_one]
  let s := unparam T t
  have hback : reparam T s = t := reparam_unparam hT ht.2
  have hs0 : 0 ≤ s := unparam_nonneg hT ⟨ht.1.le, ht.2⟩
  have hs : 0 < s := by
    by_contra h
    have hs' : s = 0 := le_antisymm (le_of_not_gt h) hs0
    have ht' : t = 0 := by simpa [hs', reparam] using hback.symm
    linarith [ht.1]
  have hmax' : ∀ y, scalarTrace (g (reparam T s)) (R (reparam T s)) y ≤
      scalarTrace (g (reparam T s)) (R (reparam T s)) x := by simpa only [hback] using hmax
  have he' : ∀ i j, (g (reparam T s)).inner x (e i) (e j) = if i = j then 1 else 0 := by
    simpa only [hback] using he
  obtain ⟨⟨d, hd, hbound⟩, hsym⟩ :=
    (F.toIci hT).scalar_maximum (fun s => a s) ha hnew hs x hmax' e he'
  rw [hback] at hbound hsym
  refine ⟨?_, hsym⟩
  have horig := (F.scalar_differentiableAt hT ht x).hasDerivAt
  have horig' : HasDerivAt (fun r => scalarTrace (g r) (R r) x)
      (deriv (fun r => scalarTrace (g r) (R r) x) t) (reparam T s) := by
    simpa only [hback] using horig
  have hcomp := horig'.comp s (reparam_hasDerivAt T s)
  have heq := hd.unique hcomp
  have hspeed : a s * (T * Real.exp (-s)) = 1 := reciprocal_speed_mul hT s
  refine ⟨_, horig.hasDerivWithinAt, ?_⟩
  calc
    deriv (fun r => scalarTrace (g r) (R r) x) t =
        deriv (fun r => scalarTrace (g r) (R r) x) t * (a s * (T * Real.exp (-s))) := by
      rw [hspeed, mul_one]
    _ = a s * d := by rw [heq]; ring
    _ ≤ _ := hbound

/-- At a spatial maximum, `∂ₜ S ≤ (2/3) S² + 18 ρ²` when the unit Ricci values at the point
spread by at most `ρ`. -/
theorem FlowGeometry.scalar_maximum
    (F : FlowGeometry T g c R) (hT : 0 < T) (hdim : Module.finrank ℝ E = 3)
    (hev : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    (hmax : ∀ y, scalarTrace (g t) (R t) y ≤ scalarTrace (g t) (R t) x) (ρ : ℝ)
    (hρ : ∀ v w : TangentSpace I x, (g t).inner x v v = 1 → (g t).inner x w w = 1 →
      |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
        LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤ ρ) :
    ∃ d, HasDerivWithinAt (fun s => scalarTrace (g s) (R s) x) d (Ico 0 T) t ∧
      d ≤ (2 / 3 : ℝ) * scalarTrace (g t) (R t) x ^ 2 + 18 * ρ ^ 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, (g t).inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite
  let e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := b.toBasis
  have he : ∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0 := fun i j => by
    simp only [e, OrthonormalBasis.coe_toBasis]
    exact hb i j
  obtain ⟨⟨d, hd, hbound⟩, hsym⟩ := F.scalar_maximum_frame hT hev ht x hmax e he
  refine ⟨d, hd, ?_⟩
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; norm_num
  have hsq := ricci_sq_le_of_spread (g t) (R t) x hn (fun i => e i) he hsym ρ hρ
  have hS : scalarTrace (g t) (R t) x = ∑ i, ricInt (R t) x (e i) (e i) :=
    scalarTrace_eq_sum (g t) (R t) x (fun i => e i) he
  have hn3 : ((Module.finrank ℝ E : ℕ) : ℝ) = 3 := by exact_mod_cast hdim
  rw [hn3] at hsq
  rw [hS]
  nlinarith [hsq, hbound]

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
