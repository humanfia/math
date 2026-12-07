import Submission.Obl.k4_scalar_guarded_tangent_preparation.Interface

/-!
# One stage of the guarded tangent diagonal

`GuardedPrepared` is asymptotic in the stage index `k`. This file isolates what one
stage has to provide: one original exact parent at one original sample, one tangent
scale, finitely many true layers, the prepared incidence laws and palettes, and every
bound of the frozen package with an explicit compact range `[R⁻¹, R]` of tangent depths
and an explicit vanishing exponent `δ`. `Stage.assemble` turns a sequence of good stages
with `R → ∞` and `δ → 0` into the literal `GuardedPrepared`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Submission.Obl.k4_scalar_guarded_tangent_preparation

open Submission.Obl.k4_scalar_linear_critical_extremizers
open MeasureTheory Filter
open scoped Topology

noncomputable section

/-- The data of one stage. -/
structure Stage where
  p : Code
  sample : ℕ
  scale : ℝ
  H : ℝ
  buffer : ℝ
  K : ℝ
  M : ℕ
  count : ℕ
  node : ℝ → Fin count
  depth : Fin count → ℝ
  time : Fin count → ℝ
  layers : Fin count → Layer (p.1 sample)
  ρ : Fin (p.1 sample) → Measure Incidence
  π : Fin (p.1 sample) → Measure ℝ

namespace Stage

variable (st : Stage)

/-- The original resolution of the stage. -/
abbrev N₀ : ℝ := st.p.N st.sample

/-- The tangent resolution of the stage. -/
abbrev N : ℝ := st.N₀ ^ st.scale

/-- The actual allowance `(H log N₀) ^ (k + 1)` at stage index `k`. -/
abbrev actual (k : ℕ) : ℝ := (st.H * Real.log st.N₀) ^ (k + 1)

/-- The guard's slack exponent. -/
abbrev loss (k : ℕ) : ℝ := Real.log (st.actual k) / Real.log st.N₀

/-- The predeclared complexity guard. -/
abbrev guard (k : ℕ) : ℕ := 2 ^ ((st.M + k + 1) ^ 2)

/-- The world count of the stage. -/
abbrev W : ℕ := st.p.1 st.sample

/-- Numerical budgets of the stage. -/
def Budgets : Prop :=
  0 < st.scale ∧ st.scale ≤ 1 ∧ 2 ≤ st.H ∧ 0 < st.buffer ∧
    1 ≤ st.M ∧ st.p.M ≤ st.M ∧ st.p.D ≤ st.M ∧ st.p.L ≤ (st.M : ℝ) ∧
    st.p.K st.sample ≤ st.H ∧ (st.count : ℝ) ≤ st.H ∧
    st.H ≤ st.N₀ ^ (st.M : ℝ)

/-- The true-layer clause for one layer. -/
def LayerGood (ℓ : Fin st.count) : Prop :=
  let f := st.layers ℓ
  0 ≤ st.depth ℓ ∧ st.scale * st.depth ℓ < st.p.L ∧
    Split.ChartData st.p st.M (st.scale * st.depth ℓ) st.p.L
      (st.scale * st.time ℓ) (Real.log st.H / Real.log st.N₀) true st.sample
      f.T f.n f.world f.block f.assignment f.witness f.u f.v f.width f.graph f.list ∧
    (∀ i, (st.H * (2 : ℝ) ^ f.T)⁻¹ ≤ f.width i) ∧
    (∀ g, st.ρ g {z | ∃ i, f.world i = g ∧ z ∈ f.witness i}ᶜ = 0)

/-- The global (non-asymptotic) clause of the tangent input at this stage. -/
def Global : Prop :=
  (∀ g, 0 ≤ st.p.weight st.sample g) ∧ (∑ g, st.p.weight st.sample g) = 1 ∧
    (∀ g, IsProbabilityMeasure (st.p.prior st.sample g) ∧ IsProbabilityMeasure (st.π g) ∧
      (∀ᵐ l ∂st.p.prior st.sample g, ∀ e, |l.2 e| ≤ st.K) ∧
      st.ρ g ≤ ENNReal.ofReal st.K • ((st.p.prior st.sample g).prod volume) ∧
      st.ρ g (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0) ∧
    ENNReal.ofReal st.K⁻¹ ≤ ∑ g, ENNReal.ofReal (st.p.weight st.sample g) * st.ρ g Set.univ

/-- The pure and joint caps of the tangent input on the depth range `[R⁻¹, R]`. -/
def Caps (d S R : ℝ) : Prop :=
  ∀ (g : Fin st.W) (r s b : ℝ),
    R⁻¹ ≤ r → r ≤ R → R⁻¹ ≤ s → s ≤ R → R⁻¹ ≤ b → b ≤ R →
    (∀ c : ℤ, st.π g {v | velocityBin st.N b v = c} ≤
      ENNReal.ofReal (st.K * st.N ^ (-S * b))) ∧
    (∀ (q : Fin 2 → ℤ) (c : ℤ), st.ρ g
      {p | baseBin st.N r p = q ∧ hiddenBin st.N s p = c} ≤
      ENNReal.ofReal (st.K * st.N ^ (-2 * r - d * s))) ∧
    (∀ (q : Fin 2 → ℤ) (c e : ℤ), st.ρ g
      {p | baseBin st.N r p = q ∧ hiddenBin st.N s p = c ∧
        velocityBin st.N b (p.1.2 1) = e} ≤
      ENNReal.ofReal (st.K * st.N ^ (-2 * r - d * s)) *
        st.π g {v | velocityBin st.N b v = e})

/-- The chart clause of the tangent input at one tangent depth `s`, for the layer
`node s`. -/
def ChartsAt (d κ s : ℝ) : Prop :=
  let f := st.layers (st.node s)
  st.N ^ (κ * s) / st.K ≤ (2 : ℝ) ^ f.T ∧
    (2 : ℝ) ^ f.T ≤ st.K * st.N ^ (κ * s) ∧
    (∀ i, MeasurableSet (f.assignment i)) ∧
    (∀ i i', i ≠ i' → f.world i = f.world i' →
      f.block i = f.block i' → Disjoint (f.assignment i) (f.assignment i')) ∧
    (∀ i, ENNReal.ofReal (st.N ^ (-d * s) / (st.K * (2 : ℝ) ^ f.T)) ≤
        st.p.prior st.sample (f.world i) (f.assignment i) ∧
      st.p.prior st.sample (f.world i) (f.assignment i) ≤
        ENNReal.ofReal (st.K * st.N ^ (-d * s) / (2 : ℝ) ^ f.T) ∧
      ENNReal.ofReal ((st.K * (2 : ℝ) ^ f.T)⁻¹) *
        st.p.prior st.sample (f.world i) (f.assignment i) ≤
        st.ρ (f.world i) (f.assignment i ×ˢ Split.I f.T (f.block i)) ∧
      |f.u i| + |f.v i| ≤ st.K ∧ (f.graph i).totalDegree ≤ 2 ∧
      (∀ t ∈ Split.I f.T (f.block i), ∀ w ∈ Set.Icc (-2 : ℝ) 2,
        |MvPolynomial.eval ![t, f.u i + t * f.v i + w / (2 : ℝ) ^ f.T]
          (f.graph i)| ≤ st.K) ∧
      (∀ l ∈ f.assignment i, ∀ t ∈ Split.I f.T (f.block i),
        |Split.y l t - f.u i - t * f.v i| ≤ st.K / (2 : ℝ) ^ f.T ∧
        |Split.x l t - MvPolynomial.eval ![t, Split.y l t] (f.graph i)| ≤
          st.K * st.N ^ (-s))) ∧
    (∀ g : Fin st.W, st.ρ g
      {p | ∃ i, f.world i = g ∧ p.1 ∈ f.assignment i ∧
        p.2 ∈ Split.I f.T (f.block i)}ᶜ = 0)

/-- The buffered finite original-resolution guard on the depth range `[R⁻¹, R]`, at
stage index `k`. -/
def Guard (κ R : ℝ) (k : ℕ) : Prop :=
  ∀ r h : ℝ, R⁻¹ ≤ r → r ≤ R → h ≤ κ * r - st.buffer →
    ¬Split.Chart st.p (st.guard k) (st.scale * r) st.p.L (st.scale * h)
      (st.loss k) false st.sample

/-- Everything one stage has to provide, at stage index `k`, with tangent-depth range
`[R⁻¹, R]` and vanishing exponent `δ`. -/
structure Good (d κ S : ℝ) (k : ℕ) (R δ : ℝ) : Prop where
  exact : Split.Exact st.p
  budgets : st.Budgets
  scale_le : st.scale ≤ δ
  buffer_le : st.buffer ≤ δ
  actual_le : st.actual k ≤ st.N ^ δ
  length_gt : st.scale * R < st.p.L
  rho_le : ∀ g, st.ρ g ≤ Split.mu st.p st.sample g
  rho_mass : ENNReal.ofReal st.H⁻¹ ≤
    ∑ g, ENNReal.ofReal (st.p.weight st.sample g) * st.ρ g Set.univ
  layer_good : ∀ ℓ, st.LayerGood ℓ
  resolution_ge : (k : ℝ) + 2 ≤ st.N
  K_ge_one : 1 ≤ st.K
  K_le : st.K ≤ st.N ^ δ
  global : st.Global
  caps : st.Caps d S R
  charts : ∀ s : ℝ, R⁻¹ ≤ s → s ≤ R → st.ChartsAt d κ s
  guard : st.Guard κ R k

end Stage

/-- Global constants of the package. -/
def PackageConstants (d κ S : ℝ) : Prop :=
  0 ≤ d ∧ d < 1 ∧ 0 < κ ∧ κ ≤ 1 ∧ 0 < S

private theorem rpow_le_rpow_of_exponent_le' {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

/-- From `R k → ∞`, every fixed compact range is eventually inside `[R k⁻¹, R k]`. -/
theorem eventually_range_subset {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {R₀ : ℝ} (hR₀ : 1 < R₀) :
    ∀ᶠ k in atTop, ∀ x : ℝ, R₀⁻¹ ≤ x → x ≤ R₀ → (R k)⁻¹ ≤ x ∧ x ≤ R k := by
  filter_upwards [hR.eventually_ge_atTop R₀] with k hk x hx1 hx2
  have hR₀pos : 0 < R₀ := by linarith
  refine ⟨le_trans (inv_anti₀ hR₀pos hk) hx1, hx2.trans hk⟩

/-- A sequence of good stages gives the literal prepared package. -/
theorem Stage.assemble {d κ S : ℝ} (hc : PackageConstants d κ S)
    (st : ℕ → Stage) (R δ : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hgood : ∀ k, (st k).Good d κ S k (R k) (δ k)) :
    GuardedPrepared := by
  obtain ⟨hd0, hd1, hκ0, hκ1, hS0⟩ := hc
  -- elementary consequences
  have hN1 : ∀ k, 1 ≤ (st k).N := fun k => by
    have := (hgood k).resolution_ge
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hsc_pos : ∀ k, 0 < (st k).scale := fun k => (hgood k).budgets.1
  have hbf_pos : ∀ k, 0 < (st k).buffer := fun k => (hgood k).budgets.2.2.2.1
  -- eventual smallness of `δ`
  have hδ_small : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, δ k ≤ ε := fun ε hε =>
    (hδ.eventually (ge_mem_nhds hε))
  refine ⟨fun k => (st k).p, fun k => (st k).sample, fun k => (st k).scale,
    fun k => (st k).H, fun k => (st k).buffer, fun k => (st k).K,
    fun k => (st k).M, fun k => (st k).count, fun k => (st k).node,
    fun k => (st k).depth, fun k => (st k).time, fun k => (st k).layers,
    fun k => (st k).ρ, fun k => (st k).π, d, κ, S, ?_⟩
  intro N₀ N actual loss guard
  refine ⟨fun k => (hgood k).exact, fun k => (hgood k).budgets, ?_, ?_, ?_, ?_,
    fun k => (hgood k).rho_le, fun k => (hgood k).rho_mass,
    fun k ℓ => (hgood k).layer_good ℓ, ?_, ?_⟩
  · -- scale → 0
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
    · exact fun k => (hsc_pos k).le
    · exact fun k => (hgood k).scale_le
  · -- buffer → 0
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
    · exact fun k => (hbf_pos k).le
    · exact fun k => (hgood k).buffer_le
  · -- actual allowance is subpower in the tangent resolution
    intro ε hε
    filter_upwards [hδ_small ε hε] with k hk
    exact ((hgood k).actual_le).trans (rpow_le_rpow_of_exponent_le' (hN1 k) hk)
  · -- the length exceeds every fixed multiple of the scale
    intro R₀ hR₀
    filter_upwards [hR.eventually_ge_atTop R₀] with k hk
    have := (hgood k).length_gt
    have hsc := hsc_pos k
    calc (st k).scale * R₀ ≤ (st k).scale * R k := by gcongr
      _ < (st k).p.L := this
  · -- the literal tangent input
    refine ⟨fun k => ?_, ?_, ⟨fun k => (hgood k).K_ge_one, ?_⟩, hd0, hd1, hκ0, hκ1, hS0,
      fun k => (hgood k).global, ?_, ?_⟩
    · have := (hgood k).resolution_ge
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      show 2 ≤ (st k).N
      linarith
    · apply tendsto_atTop_mono (fun k => (hgood k).resolution_ge)
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    · intro ε hε
      filter_upwards [hδ_small ε hε] with k hk
      exact ((hgood k).K_le).trans (rpow_le_rpow_of_exponent_le' (hN1 k) hk)
    · intro R₀ hR₀
      filter_upwards [eventually_range_subset hR hR₀] with k hk g r s b hr1 hr2 hs1 hs2 hb1 hb2
      exact (hgood k).caps g r s b (hk r hr1 hr2).1 (hk r hr1 hr2).2 (hk s hs1 hs2).1
        (hk s hs1 hs2).2 (hk b hb1 hb2).1 (hk b hb1 hb2).2
    · intro R₀ hR₀
      filter_upwards [eventually_range_subset hR hR₀] with k hk s hs1 hs2
      exact (hgood k).charts s (hk s hs1 hs2).1 (hk s hs1 hs2).2
  · -- the guard
    intro R₀ hR₀
    filter_upwards [eventually_range_subset hR hR₀] with k hk r h hr1 hr2 hh
    exact (hgood k).guard r h (hk r hr1 hr2).1 (hk r hr1 hr2).2 hh

end

end Submission.Obl.k4_scalar_guarded_tangent_preparation
