import Submission.Obl.k4_profile_adapted_degree_reduction.LargeTailAtlas
import Submission.Obl.k4_finite_affine_parent_sources.SourceWindowGeometry
import Submission.Obl.k4_fixed_budget_quadratic_recovery.Numerics

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Filter

noncomputable section

/-- The literal large-tail lower bound makes the finer original fit error
small relative to the actual higher-part mass.  No ambient coefficient budget
is used; the decay is the extra half of the original time gain. -/
theorem large_tail_fit_bound {N r e z α aFit M : ℝ} {q : ℕ}
    (hN : 1 ≤ N)
    (hlarge : δ N (r+(e/2)*z) < 4*2^q*N^((2*q : ℝ)*α)*M) :
    N^aFit*δ N (r+e*z) <
      8*2^q*M*N^((2*q : ℝ)*α+aFit-(e/2)*z) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hδ : 0 < δ N (r+(e/2)*z) := by dsimp only [δ]; positivity
  have hratio := Submission.Obl.k4_finite_affine_parent_sources.delta_ratio_le_power
    (a := r+(e/2)*z) (b := r+e*z) (unit := 1) (L := 1)
    (R := (e/2)*z) hN (by nlinarith)
  simp only [one_mul, Real.rpow_one] at hratio
  have hh := (div_le_iff₀ hδ).mp hratio
  have he : N^((2*q : ℝ)*α+aFit-(e/2)*z) =
      N^aFit*N^((2*q : ℝ)*α)*N^(-((e/2)*z)) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    ring
  calc
    _ ≤ N^aFit*(2*N^(-((e/2)*z))*δ N (r+(e/2)*z)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ < N^aFit*(2*N^(-((e/2)*z))*(4*2^q*N^((2*q : ℝ)*α)*M)) := by
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlarge (by positivity)) (by positivity)
    _ = _ := by rw [he]; ring

/-- The finite slope palette resolves the actual native mesh. -/
theorem narrow_palette_mesh_bound {N α g h : ℝ} (hN : 1 ≤ N) (hαg : α ≤ g) :
    0 < ⌈N^(h+g)⌉₊ ∧
      N^α*(⌈N^(h+g)⌉₊ : ℝ)⁻¹ ≤ N^(-h) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hn : 0 < N^(h+g) := Real.rpow_pos_of_pos hN0 _
  have hn' : 0 < (⌈N^(h+g)⌉₊ : ℝ) := hn.trans_le (Nat.le_ceil _)
  refine ⟨Nat.cast_pos.mp hn', ?_⟩
  calc
    _ ≤ N^g*(N^(h+g))⁻¹ := by
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN hαg)
        (inv_le_inv₀ hn' hn |>.mpr (Nat.le_ceil _))
        (inv_nonneg.mpr hn'.le) (by positivity)
    _ = N^(-h) := by
      rw [← Real.rpow_neg hN0.le, ← Real.rpow_add hN0]
      congr 1
      ring

/-- This power pays the global plane menu and mesh approximation costs. -/
def narrowPowerCost (q : ℕ) : ℕ := 6*q*(q+1)+11*q+10

set_option maxHeartbeats 1000000 in
/-- The actual fine original fit and a fixed polynomially fine mesh imply
the nonflatness inequality required by the global terminal plane menu.
All cutoffs are uniform over atlases, chart coefficients and later slacks. -/
theorem eventually_narrow_nonflat (q : ℕ) (hq : 2 ≤ q)
    {Cmenu g t : ℝ} (hCmenu : 0 < Cmenu) (hg : 0 < g)
    (hgap : (narrowPowerCost q : ℝ)*g < t) :
    ∀ᶠ N : ℝ in atTop, ∀ {W C : ℕ} (d : AtlasData W C)
      (r : ℕ → ℝ) (T : ℕ → ℕ) (j : Fin C → ℕ) {α e u : ℝ},
      0 ≤ α → α ≤ g → 0 ≤ u → u ≤ g →
      t ≤ (e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log N) →
      ∀ b : Fin d.C₂,
      δ N (r d.i+(e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log N)) <
        4*2^q*N^((2*q : ℝ)*α)*d.higherMass T j b →
      Cmenu*(N^(2*g))^(2*q*(q+1))*(1+2*N^α)^(2*q*(q+1))*
        d.narrowError q hq N α e r T j (N^(3*u))
          (N^(-(narrowPowerCost q : ℝ)*g)) (N^(-(narrowPowerCost q : ℝ)*g))
          ⌈N^(((narrowPowerCost q : ℝ)+1)*g)⌉₊ b < d.higherMass T j b := by
  let A := 2*q*(q+1)
  let D := 3*A+9*q
  let Ccert := narrowCertificateConstant q hq
  let Cweight := Cmenu*Ccert*3^A
  let fitExp := ((D : ℝ)+2*q+1)*g-t
  let tailExp := ((D : ℝ)+q-(narrowPowerCost q : ℝ))*g
  have hCcert : 0 < Ccert := narrowCertificateConstant_pos q hq
  have hCweight : 0 < Cweight := by positivity
  have hfitExp : fitExp < 0 := by
    dsimp only [fitExp, D, A, narrowPowerCost] at *
    push_cast at *
    nlinarith
  have htailExp : tailExp < 0 := by
    dsimp only [tailExp, D, A, narrowPowerCost]
    push_cast
    nlinarith
  have hfitEvent :=
    Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le
      (4*(8*2^q*Cweight)) hfitExp
  have htailEvent :=
    Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le
      (4*(18*5^q*Cweight)) htailExp
  filter_upwards [eventually_ge_atTop (2 : ℝ), hfitEvent, htailEvent]
    with N hN2 hfitEvent htailEvent
  have hN : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  simp only [Real.rpow_zero] at hfitEvent htailEvent
  intro W C d r T j α e u hα hαg hu hug hclock b hlarge
  let M := d.higherMass T j b
  let Efit := d.originalFitError N r T α e
  let h := (narrowPowerCost q : ℝ)*g
  let n := ⌈N^(((narrowPowerCost q : ℝ)+1)*g)⌉₊
  let mesh := N^(-(narrowPowerCost q : ℝ)*g)
  let err := mesh+4*mesh+4*N^α*(n : ℝ)⁻¹
  have hM : 0 < M := by
    have hδ : 0 < δ N (r d.i+(e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log N)) := by
      dsimp only [δ]; positivity
    exact pos_of_mul_pos_right (hδ.trans hlarge) (by positivity)
  have hE0 : 0 ≤ Efit := by dsimp only [Efit, AtlasData.originalFitError, δ]; positivity
  have hE : Efit ≤ 8*2^q*M*N^((2*q+1 : ℝ)*g-t) := by
    apply (large_tail_fit_bound hN hlarge).le.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hN
    have hh := mul_le_mul_of_nonneg_left hαg (show (0 : ℝ) ≤ 2*q+1 by positivity)
    nlinarith
  have hmesh := (narrow_palette_mesh_bound (h := h) hN hαg).2
  have hnexp : h+g = ((narrowPowerCost q : ℝ)+1)*g := by dsimp only [h]; ring
  have hexp : -h = -(narrowPowerCost q : ℝ)*g := by dsimp only [h]; ring
  rw [hnexp, hexp] at hmesh
  have herr : err ≤ 9*mesh := by dsimp only [err]; nlinarith [hmesh]
  have hNg : 1 ≤ N^g := Real.one_le_rpow hN hg.le
  have hNαg : N^α ≤ N^g := Real.rpow_le_rpow_of_exponent_le hN hαg
  have hsum : 1+2*N^α ≤ 3*N^g := by linarith
  have hsum' : 1+4*N^α ≤ 5*N^g := by linarith
  have hrow : N^(3*u) ≤ N^(3*g) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hweight : Cmenu*(N^(2*g))^A*(1+2*N^α)^A*(Ccert*(N^(3*u))^(3*q)) ≤
      Cweight*N^((D : ℝ)*g) := by
    calc
      _ ≤ Cmenu*(N^(2*g))^A*(3*N^g)^A*(Ccert*(N^(3*g))^(3*q)) := by gcongr
      _ = _ := by
        dsimp only [Cweight, D]
        rw [mul_pow, ← Real.rpow_mul_natCast hN0.le,
          ← Real.rpow_mul_natCast hN0.le, ← Real.rpow_mul_natCast hN0.le]
        have he : N^((↑(3*A+9*q) : ℝ)*g) =
            N^((2*g)*A)*N^(g*A)*N^((3*g)*(3*q : ℕ)) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
          congr 1
          push_cast
          ring
        rw [he]
        ring
  have htail : 2*M*(1+4*N^α)^q*err ≤ 18*5^q*M*N^(((q : ℝ)-(narrowPowerCost q : ℝ))*g) := by
    calc
      _ ≤ 2*M*(5*N^g)^q*(9*mesh) := by gcongr
      _ = _ := by
        dsimp only [mesh, h]
        rw [mul_pow, ← Real.rpow_mul_natCast hN0.le]
        have he : N^(((q : ℝ)-(narrowPowerCost q : ℝ))*g) =
            N^(g*q)*N^(-(narrowPowerCost q : ℝ)*g) := by
          rw [← Real.rpow_add hN0]
          congr 1
          ring
        rw [he]
        ring
  have htotal : Cweight*N^((D : ℝ)*g)*(Efit+2*M*(1+4*N^α)^q*err) ≤ M/2 := by
    calc
      _ ≤ Cweight*N^((D : ℝ)*g)*
          (8*2^q*M*N^((2*q+1 : ℝ)*g-t)+
            18*5^q*M*N^(((q : ℝ)-(narrowPowerCost q : ℝ))*g)) := by gcongr
      _ = M*((8*2^q*Cweight)*N^fitExp+(18*5^q*Cweight)*N^tailExp) := by
        have he1 : N^fitExp = N^((D : ℝ)*g)*N^((2*q+1 : ℝ)*g-t) := by
          rw [← Real.rpow_add hN0]
          congr 1
          dsimp only [fitExp]
          ring
        have he2 : N^tailExp = N^((D : ℝ)*g)*N^(((q : ℝ)-(narrowPowerCost q : ℝ))*g) := by
          rw [← Real.rpow_add hN0]
          congr 1
          dsimp only [tailExp]
          ring
        rw [he1, he2]
        ring
      _ ≤ M/2 := by nlinarith [hfitEvent, htailEvent]
  change Cmenu*(N^(2*g))^A*(1+2*N^α)^A*
    (Ccert*(N^(3*u))^(3*q)*(Efit+2*M*(1+4*N^α)^q*err)) < M
  calc
    _ = (Cmenu*(N^(2*g))^A*(1+2*N^α)^A*(Ccert*(N^(3*u))^(3*q)))*
        (Efit+2*M*(1+4*N^α)^q*err) := by ring
    _ ≤ Cweight*N^((D : ℝ)*g)*(Efit+2*M*(1+4*N^α)^q*err) :=
      mul_le_mul_of_nonneg_right hweight (by positivity)
    _ ≤ M/2 := htotal
    _ < M := by linarith

end
end Submission.Obl.k4_profile_adapted_degree_reduction
