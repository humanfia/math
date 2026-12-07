import Submission.Port.RealIrreducible
import Submission.Obl.continued_equator_contains_critical_tail.Entire

open Complex Filter Topology Set Metric Function
open scoped ComplexConjugate

namespace Submission.Obl.continued_equator_contains_critical_tail

lemma coordinate_iterate {F φ : ℂ → ℂ} {P : Set ℂ}
    (hm : MapsTo F P P) (he : ∀ w ∈ P, φ (F w) = φ w + 1)
    {w : ℂ} (hw : w ∈ P) (n : ℕ) : φ (F^[n] w) = φ w + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', he _ (hm.iterate n hw), ih]
    push_cast
    ring

/-- Continue a translation coordinate backward along orbits that reach its domain. -/
noncomputable def orbitCoordinate (F φ : ℂ → ℂ) (P : Set ℂ) (w : ℂ) : ℂ := by
  classical
  exact if h : ∃ n : ℕ, F^[n] w ∈ P then φ (F^[h.choose] w) - h.choose else 0

lemma orbitCoordinate_eq {F φ : ℂ → ℂ} {P : Set ℂ}
    (hm : MapsTo F P P) (he : ∀ w ∈ P, φ (F w) = φ w + 1)
    {w : ℂ} {n : ℕ} (hn : F^[n] w ∈ P) :
    orbitCoordinate F φ P w = φ (F^[n] w) - n := by
  classical
  let h : ∃ k : ℕ, F^[k] w ∈ P := ⟨n, hn⟩
  rw [orbitCoordinate, dite_eq_left h]
  have h1 := coordinate_iterate hm he h.choose_spec n
  have h2 := coordinate_iterate hm he hn h.choose
  rw [← iterate_add_apply, Nat.add_comm n h.choose] at h1
  rw [← iterate_add_apply, h1] at h2
  linear_combination h2

lemma orbitCoordinate_of_mem {F φ : ℂ → ℂ} {P : Set ℂ}
    (hm : MapsTo F P P) (he : ∀ w ∈ P, φ (F w) = φ w + 1)
    {w : ℂ} (hw : w ∈ P) : orbitCoordinate F φ P w = φ w := by
  simpa using orbitCoordinate_eq hm he (n := 0) hw

lemma orbitCoordinate_analytic {F φ : ℂ → ℂ} {P : Set ℂ}
    (hF : Differentiable ℂ F) (hP : IsOpen P) (hφ : DifferentiableOn ℂ φ P)
    (hm : MapsTo F P P) (he : ∀ w ∈ P, φ (F w) = φ w + 1)
    {w : ℂ} (hw : ∃ n : ℕ, F^[n] w ∈ P) :
    AnalyticAt ℂ (orbitCoordinate F φ P) w := by
  obtain ⟨n, hn⟩ := hw
  have hφa := hφ.analyticAt (hP.mem_nhds hn)
  have ha : AnalyticAt ℂ (fun v => φ (F^[n] v) - (n : ℂ)) w :=
    (hφa.comp ((hF.iterate n).analyticAt w)).sub analyticAt_const
  apply ha.congr
  filter_upwards [((hF.iterate n).continuous.tendsto w).eventually (hP.mem_nhds hn)] with v hv
  exact (orbitCoordinate_eq hm he hv).symm

lemma orbitCoordinate_step {F φ : ℂ → ℂ} {P : Set ℂ}
    (hm : MapsTo F P P) (he : ∀ w ∈ P, φ (F w) = φ w + 1)
    {w : ℂ} (hw : ∃ n : ℕ, F^[n] w ∈ P) :
    orbitCoordinate F φ P (F w) = orbitCoordinate F φ P w + 1 := by
  obtain ⟨n, hn⟩ := hw
  have hnext : F^[n] (F w) ∈ P := by rw [← iterate_succ_apply, iterate_succ_apply']; exact hm hn
  rw [orbitCoordinate_eq hm he hnext, orbitCoordinate_eq hm he hn, ← iterate_succ_apply, iterate_succ_apply', he _ hn]
  ring

lemma orbitCoordinate_half {g φ : ℂ → ℂ} {P : Set ℂ}
    (hm : MapsTo g P P) (he : ∀ w ∈ P, φ (g w) = conj (φ w) + 1 / 2)
    {w : ℂ} (hw : ∃ n : ℕ, (g^[2])^[n] w ∈ P) :
    orbitCoordinate (g^[2]) φ P (g w) = conj (orbitCoordinate (g^[2]) φ P w) + 1 / 2 := by
  have hF : ∀ v ∈ P, φ ((g^[2]) v) = φ v + 1 := by
    intro v hv
    rw [show g^[2] v = g (g v) from rfl, he _ (hm hv), he _ hv]
    simp only [map_add, map_div₀, map_one, map_ofNat, conj_conj]
    ring
  obtain ⟨n, hn⟩ := hw
  have hcomm : (g^[2])^[n] (g w) = g ((g^[2])^[n] w) := by
    simp only [← iterate_mul, ← iterate_succ_apply, iterate_succ_apply']
  have hnext : (g^[2])^[n] (g w) ∈ P := hcomm ▸ hm hn
  rw [orbitCoordinate_eq (hm.iterate 2) hF hnext,
    orbitCoordinate_eq (hm.iterate 2) hF hn, hcomm, he _ hn]
  simp only [map_sub, map_natCast]
  ring

lemma orbitCoordinate_injOn {F φ Φ : ℂ → ℂ} {P U : Set ℂ}
    (hmP : MapsTo F P P) (heP : ∀ w ∈ P, φ (F w) = φ w + 1) (hiP : InjOn φ P)
    (hmU : MapsTo F U U) (heU : ∀ w ∈ U, Φ (F w) = Φ w + 1) (hiU : InjOn Φ U)
    (ha : ∀ w ∈ U, ∃ n : ℕ, F^[n] w ∈ P) : InjOn (orbitCoordinate F φ P) U := by
  intro v hv w hw heq
  obtain ⟨n, hn⟩ := ha v hv
  obtain ⟨m, hm⟩ := ha w hw
  have hnv : F^[n + m] v ∈ P := by
    rw [Nat.add_comm n m, iterate_add_apply]; exact hmP.iterate m hn
  have hnw : F^[n + m] w ∈ P := by
    rw [iterate_add_apply]; exact hmP.iterate n hm
  rw [orbitCoordinate_eq hmP heP hnv, orbitCoordinate_eq hmP heP hnw] at heq
  have hit : F^[n + m] v = F^[n + m] w := hiP hnv hnw (sub_left_inj.mp heq)
  apply hiU hv hw
  have hc := congrArg Φ hit
  rw [coordinate_iterate hmU heU hv, coordinate_iterate hmU heU hw] at hc
  exact add_right_cancel hc

/-- Extend a univalent translation-equivariant map on a right half-plane to the plane. -/
theorem halfplane_translation {t : ℂ → ℂ} {R : ℝ}
    (ht : DifferentiableOn ℂ t {w : ℂ | R < w.re})
    (hi : InjOn t {w : ℂ | R < w.re})
    (hs : ∀ w : ℂ, R < w.re → t (w + 1) = t w + 1) :
    ∃ b : ℂ, ∀ w : ℂ, R < w.re → t w = w + b := by
  let F : ℂ → ℂ := fun w => w + 1
  let P : Set ℂ := {w : ℂ | R < w.re}
  have hit (n : ℕ) (w : ℂ) : F^[n] w = w + n := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih]; simp only [F, Nat.cast_add, Nat.cast_one]; ring
  have hm : MapsTo F P P := by
    intro w hw
    change R < (w + 1).re
    simp only [add_re, one_re]
    exact lt_add_of_lt_of_nonneg hw (by norm_num)
  have ha (w : ℂ) : ∃ n : ℕ, F^[n] w ∈ P := by
    obtain ⟨n, hn⟩ := exists_nat_gt (R - w.re)
    refine ⟨n, ?_⟩
    rw [hit]
    change R < (w + n).re
    simp only [add_re, natCast_re]
    linarith
  let f := orbitCoordinate F t P
  have hf : Differentiable ℂ f := fun w =>
    (orbitCoordinate_analytic (differentiable_id.add_const 1)
      (isOpen_lt continuous_const continuous_re) ht hm hs (ha w)).differentiableAt
  have hfi : Injective f := by
    have hii := orbitCoordinate_injOn (F := F) (Φ := id) (U := univ) hm hs hi
      (fun _ _ => mem_univ _) (fun _ _ => rfl) (injective_id.injOn) (fun w _ => ha w)
    exact fun _ _ heq => hii (mem_univ _) (mem_univ _) heq
  obtain ⟨b, hb⟩ := entire_translation hf hfi (fun w => orbitCoordinate_step hm hs (ha w))
  exact ⟨b, fun w hw => (orbitCoordinate_of_mem hm hs hw).symm.trans (hb w)⟩

end Submission.Obl.continued_equator_contains_critical_tail
