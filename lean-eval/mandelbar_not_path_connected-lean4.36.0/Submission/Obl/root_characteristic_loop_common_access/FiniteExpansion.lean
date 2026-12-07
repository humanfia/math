import Submission.Port.RealIrreducible
import Mathlib

open Set Filter Topology Function Metric

namespace Submission.Obl.root_characteristic_loop_common_access

/-- A continuous injective self-map of a compact metric set cannot expand every
sufficiently close pair by a factor of two unless the set is finite. -/
lemma finite_of_compact_injective_locally_expanding {X : Type*} [MetricSpace X]
    {S : Set X} {f : X → X} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hm : MapsTo f S S) (hi : InjOn f S) {δ : ℝ} (hδ : 0 < δ)
    (hexp : ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → 2 * dist x y ≤ dist (f x) (f y)) :
    S.Finite := by
  classical
  let B : Set (X × X) := (S ×ˢ S) ∩ {p | δ ≤ dist p.1 p.2}
  have hB : IsCompact B := (hS.prod hS).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hfx : ContinuousOn (fun p : X × X => f p.1) (S ×ˢ S) :=
    hf.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hfy : ContinuousOn (fun p : X × X => f p.2) (S ×ˢ S) :=
    hf.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hfc : ContinuousOn (fun p : X × X => dist (f p.1) (f p.2)) (S ×ˢ S) :=
    continuous_dist.comp_continuousOn (hfx.prodMk hfy)
  have hgap : ∃ η > (0 : ℝ), ∀ p ∈ B, η ≤ dist (f p.1) (f p.2) := by
    by_cases hne : B.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hB.exists_isMinOn hne (hfc.mono inter_subset_left)
      have hpos : 0 < dist (f p.1) (f p.2) := by
        apply dist_pos.mpr
        intro he
        have hxy := hi hp.1.1 hp.1.2 he
        have hh : δ ≤ dist p.1 p.2 := hp.2
        rw [hxy, dist_self] at hh
        linarith
      exact ⟨_, hpos, fun q hq => hmin hq⟩
    · exact ⟨1, by norm_num, fun p hp => (hne ⟨p, hp⟩).elim⟩
  obtain ⟨η, hη, hηgap⟩ := hgap
  have hback : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) < η →
      2 * dist x y ≤ dist (f x) (f y) := by
    intro x hx y hy hxy
    apply hexp x hx y hy
    by_contra hn
    exact (not_le.mpr hxy) (hηgap (x, y) ⟨⟨hx, hy⟩, not_lt.mp hn⟩)
  have hiter : ∀ n : ℕ, ∀ x ∈ S, ∀ y ∈ S, dist (f^[n] x) (f^[n] y) < η →
      (2 : ℝ) ^ n * dist x y ≤ dist (f^[n] x) (f^[n] y) := by
    intro n
    induction n with
    | zero => intro x hx y hy hxy; simp
    | succ n ih =>
      intro x hx y hy hxy
      rw [iterate_succ_apply', iterate_succ_apply'] at hxy ⊢
      have hb := hback _ (hm.iterate n hx) _ (hm.iterate n hy) hxy
      have hprev : dist (f^[n] x) (f^[n] y) < η := by
        linarith [dist_nonneg (x := f^[n] x) (y := f^[n] y)]
      have hh := ih x hx y hy hprev
      rw [pow_succ]
      nlinarith
  obtain ⟨T, hTfinite, hcover⟩ := Metric.totallyBounded_iff.mp hS.totallyBounded
    (η / 2) (by positivity)
  letI := hTfinite.fintype
  by_contra hn
  have hInf : S.Infinite := hn
  obtain ⟨s, hsS, hscard⟩ := hInf.exists_subset_card_eq (Fintype.card T + 2)
  have hstr : (s : Set X).Nontrivial := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
    exact ⟨x, hx, y, hy, hxy⟩
  have hd : 0 < (s : Set X).infsep := (s.infsep_pos_iff_nontrivial).mpr hstr
  have hev : ∀ᶠ n : ℕ in atTop, η / (s : Set X).infsep < (2 : ℝ) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_gt_atTop (η / (s : Set X).infsep))
  obtain ⟨n, hn⟩ := hev.exists
  have hnd : η < (2 : ℝ) ^ n * (s : Set X).infsep :=
    (div_lt_iff₀ hd).mp hn
  have hcovers : ∀ x : s, ∃ y ∈ T, dist (f^[n] (x : X)) y < η / 2 := by
    intro x
    obtain ⟨y, hyT, hy⟩ := mem_iUnion₂.mp (hcover (hm.iterate n (hsS x.property)))
    exact ⟨y, hyT, hy⟩
  choose center hcenter hdist using hcovers
  let g : s → T := fun x => ⟨center x, hcenter x⟩
  have hni : ¬ Injective g := by
    intro hgi
    have hc := Fintype.card_le_of_injective g hgi
    rw [Fintype.card_coe] at hc
    omega
  obtain ⟨x, y, hxyg, hxy⟩ := not_injective_iff.mp hni
  have hcenters : center x = center y := congrArg Subtype.val hxyg
  have hclose : dist (f^[n] (x : X)) (f^[n] (y : X)) < η := by
    have hx := hdist x
    have hy := hdist y
    rw [← hcenters, dist_comm] at hy
    calc dist (f^[n] (x : X)) (f^[n] (y : X)) ≤
        dist (f^[n] (x : X)) (center x) + dist (center x) (f^[n] (y : X)) := dist_triangle _ _ _
      _ < η := by linarith
  have hbound := hiter n x (hsS x.property) y (hsS y.property) hclose
  have hxy' : (x : X) ≠ (y : X) := Subtype.coe_ne_coe.mpr hxy
  have hsep := infsep_le_dist_of_mem x.property y.property hxy'
  have hsep' := mul_le_mul_of_nonneg_left hsep (by positivity : (0 : ℝ) ≤ 2 ^ n)
  linarith

end Submission.Obl.root_characteristic_loop_common_access
