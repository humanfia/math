import Submission.Port.RealIrreducible
import Mathlib

open Set Filter Topology Function

namespace Submission.Obl.parabolic_basin_covering_of_jordan

/-- A continuous real function that is injective near a point has no local extremum there. -/
lemma not_localExtremum_of_local_inj {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ}
    (hi : ∃ s ∈ 𝓝 c, InjOn f s) : ¬ IsLocalExtr f c := by
  obtain ⟨s, hs, hi⟩ := hi
  intro he
  rcases he with he | he
  · obtain ⟨l, u, hc, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hs he)
    have hi' : InjOn f (Ioo l u) := hi.mono fun x hx => (hsub hx).1
    rcases hf.continuousOn.strictMonoOn_of_injOn_Ioo (hc.1.trans hc.2) hi' with hm | hm
    · have hd : (l + c) / 2 ∈ Ioo l u := by constructor <;> linarith [hc.1, hc.2]
      have hlt := hm hd hc (by linarith [hc.1])
      exact (not_lt_of_ge (hsub hd).2) hlt
    · have hd : (c + u) / 2 ∈ Ioo l u := by constructor <;> linarith [hc.1, hc.2]
      have hlt := hm hc hd (by linarith [hc.2])
      exact (not_lt_of_ge (hsub hd).2) hlt
  · obtain ⟨l, u, hc, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hs he)
    have hi' : InjOn f (Ioo l u) := hi.mono fun x hx => (hsub hx).1
    rcases hf.continuousOn.strictMonoOn_of_injOn_Ioo (hc.1.trans hc.2) hi' with hm | hm
    · have hd : (c + u) / 2 ∈ Ioo l u := by constructor <;> linarith [hc.1, hc.2]
      have hlt := hm hc hd (by linarith [hc.2])
      exact (not_lt_of_ge (hsub hd).2) hlt
    · have hd : (l + c) / 2 ∈ Ioo l u := by constructor <;> linarith [hc.1, hc.2]
      have hlt := hm hd hc (by linarith [hc.1])
      exact (not_lt_of_ge (hsub hd).2) hlt

/-- Local injectivity of a continuous real function implies global injectivity. -/
lemma real_injective_of_locally_injective {f : ℝ → ℝ} (hf : Continuous f)
    (hi : ∀ c, ∃ s ∈ 𝓝 c, InjOn f s) : Injective f := by
  intro a b hab
  by_contra hn
  obtain ⟨c, _, hc⟩ := exists_isLocalExtr_uIoo hn hf.continuousOn hab
  exact not_localExtremum_of_local_inj hf (hi c) hc

/-- The square of a continuous locally injective real function is strictly increasing. -/
lemma strictMono_square_of_locally_injective {f : ℝ → ℝ} (hf : Continuous f)
    (hi : ∀ c, ∃ s ∈ 𝓝 c, InjOn f s) : StrictMono (f^[2]) := by
  rcases hf.strictMono_of_inj (real_injective_of_locally_injective hf hi) with hm | hm
  · simpa only [iterate_succ, iterate_zero, comp_id, id_comp] using hm.comp hm
  · simpa only [iterate_succ, iterate_zero, comp_id, id_comp] using hm.comp hm

/-- A convergent lifted orbit whose projection lands is stationary, provided both
maps are locally injective in the required directions. -/
lemma lifted_convergent_orbit_is_fixed {f : ℝ → ℝ} {F : ℂ → ℂ} {P : ℝ → ℂ}
    (hf : Continuous f) (hi : Injective f) (hsemi : Semiconj P f F)
    {w a : ℝ} (ht : Tendsto (fun n : ℕ => f^[n] w) atTop (𝓝 a))
    (hP : ∃ s ∈ 𝓝 a, InjOn P s)
    (hland : ∃ N : ℕ, F^[N] (P w) = P a) : f w = w := by
  have haf : f a = a := isFixedPt_of_tendsto_iterate ht hf.continuousAt
  have hPa : F (P a) = P a := by rw [← hsemi a, haf]
  obtain ⟨N, hN⟩ := hland
  have hproj : ∀ n ≥ N, P (f^[n] w) = P a := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [hsemi.iterate_right (N + k) w, Nat.add_comm N k, iterate_add_apply, hN]
    exact (show IsFixedPt F (P a) from hPa).iterate k
  obtain ⟨s, hs, hsi⟩ := hP
  obtain ⟨n, hns, hnN⟩ := ((ht.eventually hs).and (eventually_ge_atTop N)).exists
  have hna : f^[n] w = a := hsi hns (mem_of_mem_nhds hs) (hproj n hnN)
  apply hi.iterate n
  calc
    f^[n] (f w) = f (f^[n] w) := (iterate_succ_apply f n w).symm.trans
      (iterate_succ_apply' f n w)
    _ = f a := congrArg f hna
    _ = a := haf
    _ = f^[n] w := hna.symm

end Submission.Obl.parabolic_basin_covering_of_jordan
