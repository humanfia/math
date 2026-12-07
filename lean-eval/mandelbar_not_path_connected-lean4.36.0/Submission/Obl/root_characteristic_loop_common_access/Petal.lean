import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.root_characteristic_loop_common_access.InteriorOrbits
import Submission.Obl.parabolic_basin_covering_of_jordan.PetalAbsorption
import Submission.Obl.parabolic_basin_jordan_boundary.Postcritical
import Submission.Obl.parabolic_characteristic_component_properties

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.root_characteristic_loop_common_access

open normalized_fatou_coordinates_five parabolic_basin_covering_of_jordan
open parabolic_basin_jordan_boundary

/-- The attracting petal `Re kap > R` in reciprocal coordinates at `z`. -/
def petal (a z : ℂ) (R : ℝ) : Set ℂ := {v | v ≠ z ∧ R < (kap a z v).re}

lemma isOpen_petal {a z : ℂ} (ha : a ≠ 0) (R : ℝ) : IsOpen (petal a z R) :=
  (continuousOn_kap ha).isOpen_inter_preimage isOpen_ne
    (isOpen_lt continuous_const Complex.continuous_re)

lemma petal_eq_image {a z : ℂ} (ha : a ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    petal a z R = kapInv a z '' {u : ℂ | R < u.re} := by
  ext v
  constructor
  · rintro ⟨hv, hre⟩
    exact ⟨kap a z v, hre, kapInv_kap ha hv⟩
  · rintro ⟨u, hu, rfl⟩
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp only [mem_ofPred_eq, Complex.zero_re] at hu
      linarith
    exact ⟨kapInv_ne ha hu0, by rw [kap_kapInv ha hu0]; exact hu⟩

lemma isPreconnected_petal {a z : ℂ} (ha : a ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected (petal a z R) := by
  rw [petal_eq_image ha hR]
  have hconv : Convex ℝ {u : ℂ | R < u.re} :=
    convex_halfSpace_re_gt R
  refine hconv.isPreconnected.image _ (continuousOn_kapInv.mono ?_)
  intro u hu h0
  rw [h0] at hu
  simp only [mem_ofPred_eq, Complex.zero_re] at hu
  linarith

lemma mem_closure_petal {a z : ℂ} (ha : a ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    z ∈ closure (petal a z R) := by
  rw [petal_eq_image ha hR]
  have hlim : Tendsto (fun t : ℝ => kapInv a z ((t : ℂ))) atTop (𝓝 z) :=
    (tendsto_kapInv ha).comp (tendsto_cocompact_of_norm (by
      simpa [Complex.norm_real] using tendsto_abs_atTop_atTop))
  apply mem_closure_of_tendsto hlim
  filter_upwards [eventually_gt_atTop R] with t ht
  exact ⟨(t : ℂ), by simpa using ht, rfl⟩

/-- **Attracting petals of a simple parabolic polynomial fixed point.** For all large `R`
the petal `Re kap > R` (with `a = p''(z)/2`) is forward invariant, lies in the basin, and
absorbs every orbit converging to `z` without landing on it. -/
theorem polynomial_petal {p : Polynomial ℂ} {z : ℂ}
    (hfix : p.eval z = z) (hd : p.derivative.eval z = 1)
    (hd2 : p.derivative.derivative.eval z ≠ 0) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R, R₀ ≤ R →
      MapsTo p.eval (petal (p.derivative.derivative.eval z / 2) z R)
        (petal (p.derivative.derivative.eval z / 2) z R) ∧
      (∀ v ∈ petal (p.derivative.derivative.eval z / 2) z R,
        Tendsto (fun n => p.eval^[n] v) atTop (𝓝 z)) ∧
      ∀ w, Tendsto (fun n => p.eval^[n] w) atTop (𝓝 z) → (∀ n, p.eval^[n] w ≠ z) →
        ∃ N, p.eval^[N] w ∈ petal (p.derivative.derivative.eval z / 2) z R := by
  obtain ⟨Rp, hRp, he⟩ := parabolic_polynomial_factor hfix hd hd2
  have hpoly : p = Polynomial.X + (Polynomial.X - Polynomial.C z) ^ 2 * Rp :=
    Polynomial.funext fun w => by simp [he w]
  have haR : Rp.eval z = p.derivative.derivative.eval z / 2 := by
    rw [hpoly]
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  set a := p.derivative.derivative.eval z / 2 with ha_def
  have ha : a ≠ 0 := haR ▸ hRp
  have htrans := parabolic_coordinate_increment ha haR he
  let G : ℂ → ℂ := fun u => kap a z (p.eval (kapInv a z u))
  have hfar : ∀ᶠ u : ℂ in Bornology.cobounded ℂ, u.re + 1 / 2 ≤ (G u).re := by
    have hh := ((Complex.continuous_re.tendsto (1 : ℂ)).comp htrans).eventually
      (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re))
    rw [Metric.cobounded_eq_cocompact]
    filter_upwards [hh] with u hu
    change 1 / 2 < (G u - u).re at hu
    simp only [Complex.sub_re] at hu
    linarith
  obtain ⟨R₁, _, hR₁⟩ := (Metric.hasBasis_cobounded_compl_ball (0 : ℂ)).mem_iff.mp hfar
  have hgrowth (u : ℂ) (hu : R₁ ≤ ‖u‖) : u.re + 1 / 2 ≤ (G u).re := by
    apply hR₁
    simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hu
  refine ⟨max R₁ 1, le_trans zero_le_one (le_max_right _ _), fun R hR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hstep (u : ℂ) (hu : R < u.re) : R < (G u).re ∧ u.re + 1 / 2 ≤ (G u).re := by
    have hh := hgrowth u ((le_max_left R₁ 1).trans (hR.trans (hu.le.trans (Complex.re_le_norm u))))
    exact ⟨by linarith, hh⟩
  have hconj (v : ℂ) (hv : v ≠ z) : kap a z (p.eval v) = G (kap a z v) := by
    simp only [G]; rw [kapInv_kap ha hv]
  have hPm : MapsTo p.eval (petal a z R) (petal a z R) := by
    intro v hv
    have h1 := (hstep _ hv.2).1
    rw [← hconj v hv.1] at h1
    refine ⟨fun hvz => ?_, h1⟩
    change Polynomial.eval v p = z at hvz
    rw [hvz, kap_self, Complex.zero_re] at h1
    linarith
  have hiter (u : ℂ) (hu : R < u.re) (n : ℕ) : R < (G^[n] u).re := by
    induction n with
    | zero => exact hu
    | succ n ih => simpa only [Function.iterate_succ_apply'] using (hstep _ ih).1
  have hescape (u : ℂ) (hu : R < u.re) :
      Tendsto (fun n : ℕ => G^[n] u) atTop (cocompact ℂ) := by
    apply tendsto_cocompact_of_norm
    have hlow (n : ℕ) : u.re + n / 2 ≤ ‖G^[n] u‖ := by
      apply (real_growth_of_half_step (s := fun n => (G^[n] u).re) (fun n => ?_) n).trans
        (Complex.re_le_norm _)
      simpa only [Function.iterate_succ_apply'] using (hstep _ (hiter u hu n)).2
    apply tendsto_atTop_mono hlow
    exact tendsto_atTop_add_const_left _ u.re
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  refine ⟨hPm, ?_, ?_⟩
  · intro v hv
    have hi (n : ℕ) : kap a z (p.eval^[n] v) = G^[n] (kap a z v) := by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', hconj _ (hPm.iterate n hv).1,
            ih, Function.iterate_succ_apply']
    have hh := (tendsto_kapInv (z := z) ha).comp (hescape _ hv.2)
    apply hh.congr
    intro n
    change kapInv a z (G^[n] (kap a z v)) = p.eval^[n] v
    rw [← hi n, kapInv_kap ha (hPm.iterate n hv).1]
  · intro w ht hne
    have htne : Tendsto (fun n : ℕ => p.eval^[n] w) atTop (𝓝[≠] z) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall hne)
    let s : ℕ → ℂ := fun n => kap a z (p.eval^[n] w)
    have hs : Tendsto s atTop (cocompact ℂ) := (tendsto_kap ha).comp htne
    have hrec (n : ℕ) : s (n + 1) = G (s n) := by
      change kap a z (p.eval^[n + 1] w) = G (kap a z (p.eval^[n] w))
      rw [Function.iterate_succ_apply']
      exact hconj _ (hne n)
    have hn : ∀ᶠ n in atTop, R₁ ≤ ‖s n‖ :=
      (tendsto_norm_of_cocompact hs).eventually (eventually_ge_atTop R₁)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hn
    have hlow (j : ℕ) : (s N).re + j / 2 ≤ (s (N + j)).re := by
      have hh := real_growth_of_half_step (s := fun j => (s (N + j)).re) (fun j => ?_) j
      · simpa only [Nat.add_zero] using hh
      · rw [← Nat.add_assoc, hrec]
        exact hgrowth _ (hN _ (by omega))
    obtain ⟨j, hj⟩ := exists_nat_gt (2 * (R - (s N).re))
    refine ⟨N + j, hne _, ?_⟩
    have hh := hlow j
    change R < (s (N + j)).re
    linarith


lemma returnMap_eq_eval (c : ℂ) :
    (Tantibar c)^[10] = fun v => (evenPolynomial c 5).eval v :=
  funext fun v => (eval_evenPolynomial c 5 v).symm

/-- **Petals at the cycle points.** -/
theorem cycle_petal {c z : ℂ} (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1) (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (i : ℕ) :
    deriv (deriv ((Tantibar c)^[10])) ((Tantibar c)^[i] z) / 2 ≠ 0 ∧
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R, R₀ ≤ R →
      MapsTo ((Tantibar c)^[10])
        (petal (deriv (deriv ((Tantibar c)^[10])) ((Tantibar c)^[i] z) / 2)
          ((Tantibar c)^[i] z) R)
        (petal (deriv (deriv ((Tantibar c)^[10])) ((Tantibar c)^[i] z) / 2)
          ((Tantibar c)^[i] z) R) ∧
      (∀ v ∈ petal (deriv (deriv ((Tantibar c)^[10])) ((Tantibar c)^[i] z) / 2)
          ((Tantibar c)^[i] z) R,
        Tendsto (fun n => (Tantibar c)^[10 * n] v) atTop (𝓝 ((Tantibar c)^[i] z))) ∧
      ∀ w, Tendsto (fun n => (Tantibar c)^[10 * n] w) atTop (𝓝 ((Tantibar c)^[i] z)) →
        (∀ n, (Tantibar c)^[10 * n] w ≠ (Tantibar c)^[i] z) →
        ∃ N, (Tantibar c)^[10 * N] w ∈
          petal (deriv (deriv ((Tantibar c)^[10])) ((Tantibar c)^[i] z) / 2)
            ((Tantibar c)^[i] z) R := by
  have hc := parabolic_basin_covering_of_jordan.cycle_simple_parabolic (c := c) (z := z) hfix hd
    hd2 i 1 one_pos
  simp only [Function.iterate_one] at hc
  have hR : parabolic_characteristic_component_properties.returnMap c = (Tantibar c)^[10] := rfl
  rw [hR] at hc
  set P := evenPolynomial c 5
  set F := (Tantibar c)^[10] with hF
  set a := (Tantibar c)^[i] z
  have hPF : (fun v => P.eval v) = F := (returnMap_eq_eval c).symm
  have hPd : (fun v => P.derivative.eval v) = deriv F := by
    rw [← hPF]; funext v; exact (Polynomial.deriv P).symm
  have hPd2 : (fun v => P.derivative.derivative.eval v) = deriv (deriv F) := by
    rw [← hPd]; funext v; exact (Polynomial.deriv P.derivative).symm
  have hfx : P.eval a = a := by
    change (fun v => P.eval v) a = a; rw [hPF]; exact hc.1
  have hd1 : P.derivative.eval a = 1 := by
    change (fun v => P.derivative.eval v) a = 1; rw [hPd]; exact hc.2.1
  have hd2' : P.derivative.derivative.eval a ≠ 0 := by
    change (fun v => P.derivative.derivative.eval v) a ≠ 0; rw [hPd2]; exact hc.2.2
  have hval : P.derivative.derivative.eval a = deriv (deriv F) a := by
    change (fun v => P.derivative.derivative.eval v) a = _; rw [hPd2]
  have hPF' : P.eval = F := hPF
  have hit : ∀ n, P.eval^[n] = (Tantibar c)^[10 * n] := fun n => by
    rw [hPF', hF, ← Function.iterate_mul]
  refine ⟨by rw [← hval]; exact div_ne_zero hd2' two_ne_zero, ?_⟩
  obtain ⟨R₀, hR₀, hpet⟩ := polynomial_petal hfx hd1 hd2'
  rw [hval] at hpet
  refine ⟨R₀, hR₀, fun R hR => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hpet R hR
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun w hw hne => ?_⟩
  · have := h1 hv
    rwa [hPF'] at this
  · have := h2 v hv
    simpa only [hit] using this
  · obtain ⟨N, hN⟩ := h3 w (by simpa only [hit] using hw) (fun n => by rw [hit]; exact hne n)
    exact ⟨N, by rw [← hit]; exact hN⟩

/-- Petals lie in the interior of the filled Julia set. -/
lemma petal_subset_interior {c z : ℂ} {a : ℂ} (ha : a ≠ 0) {R : ℝ}
    (hb : ∀ v ∈ petal a z R, Tendsto (fun n => (Tantibar c)^[10 * n] v) atTop (𝓝 z)) :
    petal a z R ⊆ interior (filledJulia c) := by
  apply interior_maximal _ (isOpen_petal ha R)
  intro v hv
  apply mem_filledJulia_of_mem_basin (z := z)
  change Tendsto (fun n => (parabolic_characteristic_component_properties.returnMap c)^[n] v)
    atTop (𝓝 z)
  simp only [parabolic_characteristic_component_properties.returnMap_iterate]
  exact hb v hv

/-- **The petal at `z` lies in the characteristic component.** -/
theorem petal_subset_characteristic {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R, R₀ ≤ R →
      petal (deriv (deriv ((Tantibar c)^[10])) z / 2) z R ⊆
        connectedComponentIn (interior (filledJulia c)) c := by
  obtain ⟨ha, R₀, hR₀, hpet⟩ := cycle_petal hfix hd hd2 0
  simp only [Function.iterate_zero, id_eq] at ha hpet
  refine ⟨R₀, hR₀, fun R hR => ?_⟩
  obtain ⟨-, hb, habs⟩ := hpet R hR
  obtain ⟨U, hU, hcU, -, -, -, -, hmaps⟩ :=
    Submission.parabolic_characteristic_component_properties c z hinj hfix hper hd hd2 ht
  have hU' : U = connectedComponentIn (interior (parabolic_characteristic_component_properties.basin
      (parabolic_characteristic_component_properties.returnMap c) z)) c := by
    rw [hU, parabolic_characteristic_component_properties.basin_returnMap]
  have hUK := basin_component_eq_filledJulia_component hU' hcU
  have hcK : c ∈ interior (filledJulia c) := by
    rw [hUK] at hcU; exact connectedComponentIn_subset _ _ hcU
  -- the critical value enters the petal
  have hct : Tendsto (fun n => (Tantibar c)^[10 * n] c) atTop (𝓝 z) := by
    have := ht.comp (tendsto_id.const_mul_atTop' (by norm_num : (0:ℕ) < 2))
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, id_eq]
    ring_nf
  have hzJ : z ∈ frontier (filledJulia c) := markedCycle_subset_frontier hfix hd hd2 ⟨0, rfl⟩
  have hne : ∀ n, (Tantibar c)^[10 * n] c ≠ z := fun n h =>
    hzJ.2 (h ▸ mapsTo_interior_filledJulia c _ hcK)
  obtain ⟨N, hN⟩ := habs c hct hne
  have hNU : (Tantibar c)^[10 * N] c ∈ U := by
    rw [Function.iterate_mul]; exact hmaps.iterate N hcU
  have hsub := (isPreconnected_petal ha (hR₀.trans hR)).subset_connectedComponentIn hN
    (petal_subset_interior ha hb)
  rw [hUK] at hNU
  rwa [← connectedComponentIn_eq hNU] at hsub

end Submission.Obl.root_characteristic_loop_common_access
