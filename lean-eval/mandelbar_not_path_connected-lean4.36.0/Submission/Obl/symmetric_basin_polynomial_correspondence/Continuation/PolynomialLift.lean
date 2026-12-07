import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SurfacePackage
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.Uniformize
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CyclicQuotient
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SemiconjugacyJet

/-!
# The polynomial lift of the basin conjugacy graph

The continuation surface of the basin conjugacy (`exists_basin_continuation_surface`) has a
surjective unramified plane covering (`hasPlaneOrDiskCover_of_continuation_surface`). Lifting the
return map through this covering gives an entire map of uniformly finite valence with a simple
parabolic fixed point; it is a polynomial of degree at least two, and the two coordinates of the
surface, read through the covering, are entire semiconjugacies (`polynomial_model_of_plane_cover`).
-/

open Set Filter Topology Function
open LeanEval.ComplexAnalysis
open scoped ContDiff Manifold ComplexConjugate

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- A surjective unramified plane covering of a surface carrying finite-valent dynamics with a
simple parabolic fixed point, seen through an unramified coordinate, yields a polynomial lift of
degree at least two, with both coordinates entire semiconjugacies. -/
theorem polynomial_model_of_plane_cover
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {π : ℂ → S} (hcov : IsCoveringMap π)
    (hπ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω π)
    (hπn : ∀ w : ℂ, mfderiv 𝓘(ℂ) 𝓘(ℂ) π w ≠ 0)
    {P Q : S → ℂ} {h : S → S}
    (hP : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω P) (hQ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω Q)
    (hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω h)
    {F G : ℂ → ℂ} {z a : ℂ}
    (hfix : h (π a) = π a) (hpz : P (π a) = z) (hpn : deriv (P ∘ π) a ≠ 0)
    (hF : AnalyticAt ℂ F z) (hFd : deriv F z = 1) (hFdd : deriv (deriv F) z ≠ 0)
    {N : ℕ} (hN : ∀ (s : Finset S) (y : S), (∀ x ∈ s, h x = y) → s.card ≤ N)
    (hpH : ∀ t : S, P (h t) = F (P t))
    (hqH : ∀ t : S, Q (h t) = G (Q t)) :
    ∃ H : Polynomial ℂ, 2 ≤ H.natDegree ∧
      Differentiable ℂ (P ∘ π) ∧ Differentiable ℂ (Q ∘ π) ∧
      (∃ t : ℂ, (P ∘ π) t ≠ (P ∘ π) 0) ∧
      (∀ t : ℂ, (P ∘ π) (H.eval t) = F ((P ∘ π) t)) ∧
      (∀ t : ℂ, (Q ∘ π) (H.eval t) = G ((Q ∘ π) t)) := by
  classical
  obtain ⟨K, hKhol, hKa, hKπ⟩ := exists_holomorphic_fixed_lift hcov hπ hπn hh hfix
  have hKd : Differentiable ℂ K := hKhol.contDiff.differentiable (by simp)
  have hp : Differentiable ℂ (P ∘ π) := (hP.comp hπ).contDiff.differentiable (by simp)
  have hq : Differentiable ℂ (Q ∘ π) := (hQ.comp hπ).contDiff.differentiable (by simp)
  have hpsemi (w : ℂ) : (P ∘ π) (K w) = F ((P ∘ π) w) := by
    dsimp only [Function.comp_apply]
    rw [hKπ, hpH]
  have hqsemi (w : ℂ) : (Q ∘ π) (K w) = G ((Q ∘ π) w) := by
    dsimp only [Function.comp_apply]
    rw [hKπ, hqH]
  obtain ⟨hKder, hKderder⟩ := semiconjugacy_parabolic_jet
    (p := P ∘ π) (H := K) (F := F)
    (hp.analyticAt a) (hKd.analyticAt a) (by simpa only [Function.comp_apply, hpz] using hF) hKa
    hpn (Eventually.of_forall hpsemi) (by simpa only [Function.comp_apply, hpz] using hFd)
  have hpne : ∃ w, P (π w) ≠ P (π 0) := by
    by_contra hc
    push Not at hc
    have heq : P ∘ π = fun _ => P (π 0) := funext hc
    exact hpn (by rw [heq, deriv_const])
  have hKdd : deriv (deriv K) a ≠ 0 := by
    rw [hKderder]
    exact mul_ne_zero (by simpa only [Function.comp_apply, hpz] using hFdd) hpn
  have hπinj := plane_cover_injective_of_simple_parabolic_lift hcov hπ hπn P hp hpne
    hKd hKπ hKa hKder hKdd hN
  have hKN : ∀ (s : Finset ℂ) (y : ℂ), (∀ x ∈ s, K x = y) → s.card ≤ N := by
    intro s y hs
    rw [← Finset.card_image_of_injective s hπinj]
    apply hN (s.image π) (π y)
    intro t ht
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
    rw [← hKπ, hs w hw]
  have hKnconst : ∃ w, K w ≠ K 0 := by
    by_contra hc
    push Not at hc
    have heq : K = fun _ => K 0 := funext hc
    rw [heq, deriv_const] at hKder
    exact zero_ne_one hKder
  obtain ⟨H, hH, hKH⟩ := entire_finite_valence_parabolic_polynomial hKd hKnconst hKN hKdd
  refine ⟨H, hH, hp, hq, hpne, ?_, ?_⟩
  · intro t
    rw [← hKH t, hpsemi]
  · intro t
    rw [← hKH t, hqsemi]

/-- **The polynomial lift of the basin conjugacy graph.** The graph of `E` over `V` lies on an
entire parametrized curve `t ↦ (p t, q t)` with nonconstant `p`, and a polynomial `H` of degree at
least two lifts the return dynamics of both coordinates. -/
theorem exists_basin_polynomial_lift (c z : ℂ) (U V : Set ℂ) (E : ℂ → ℂ)
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hFd : deriv ((Tantibar c)^[10]) z = 1)
    (hFdd : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hUo : IsOpen U) (hz : z ∈ frontier U)
    (hVo : IsOpen V) (hVc : IsConnected V) (hUV : closure U ⊆ V)
    (hE : AnalyticOnNhd ℂ E V)
    (he : ∀ w ∈ U, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w)) :
    ∃ H : Polynomial ℂ, ∃ p q : ℂ → ℂ, 2 ≤ H.natDegree ∧ Differentiable ℂ p ∧
      Differentiable ℂ q ∧ (∃ t : ℂ, p t ≠ p 0) ∧
      (∀ t : ℂ, p (H.eval t) = (Tantibar c)^[10] (p t)) ∧
      (∀ t : ℂ, q (H.eval t) = (Tantibar (conj c))^[10] (q t)) ∧
      (∀ w : ℂ, w ∈ V → ∃ t : ℂ, p t = w ∧ q t = E w) := by
  obtain ⟨D⟩ := exists_basin_continuation_surface c z U V E hinj hfix hUo hz hVo hVc hUV hE he
  rcases hasPlaneOrDiskCover_of_continuation_surface D hFd hFdd with
    ⟨π, hcov, hsurj, hπ, hπn, hπ0, hpn⟩ | ⟨π, hcov, hπ, hπn, hπ0, hpn⟩
  · obtain ⟨H, hH, hp, hq, hpne, hpH, hqH⟩ := polynomial_model_of_plane_cover hcov hπ hπn
      D.first_holomorphic D.second_holomorphic D.map_holomorphic
      (F := (Tantibar c)^[10]) (G := (Tantibar (conj c))^[10]) (a := 0)
      (by rw [hπ0]; exact D.map_fixed) (by rw [hπ0]; exact D.first_at_point) hpn
      (analyticAt_tantibar_ten c z) hFd hFdd (N := 1024 * 1024)
      (fun s y hs => D.finite_valence y s hs)
      (fun t => congrArg Prod.fst (D.semiconjugacy t))
      (fun t => congrArg Prod.snd (D.semiconjugacy t))
    refine ⟨H, _, _, hH, hp, hq, hpne, hpH, hqH, ?_⟩
    intro w hw
    obtain ⟨t, hpt, hqt⟩ := D.graph w hw
    obtain ⟨u, rfl⟩ := hsurj t
    exact ⟨u, hpt, hqt⟩
  · have hz' : (π continuationDiskCenter).val.val.1.1 = z := by
      rw [hπ0]; exact D.first_at_point
    exact (no_disk_cover_simple_parabolic_model hcov hπ hπn D.first_holomorphic
      D.map_holomorphic (by rw [hπ0]; exact D.map_fixed) hpn
      (by simpa only [hz'] using analyticAt_tantibar_ten c z)
      (by simpa only [hz'] using hFd)
      (by simpa only [hz'] using hFdd)
      (fun t => congrArg Prod.fst (D.semiconjugacy t))).elim

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
